import Poly.SuppressMean

/-! # Parities and cycle counts at the recovered terminal positions -/
namespace Poly.Suppress
open GraphicTSP Coupling Coupling.Stack Coupling.Stack.Bits Coupling.Source Coupling.Physical
attribute [local instance] Realization.e Realization.w Realization.d Realization.eqw

variable {G H J : MGraph} {r : List ℕ} {z : List Bool} {σ : Type} {T : σ → ℕ → ℕ}

theorem no_subdivisions {d : σ → ℕ} {x : Flags σ} {n c : ℕ}
    (h : Counts H n d (fun _ => c) (subdivisionBits (s:=0) Fin.elim0) x) :
    components H x.2 = c := by
  simpa [components,live_empty] using h.components

theorem project {k : ℕ} (h : Trace G (H,r)) (st : σ)
    (ht : Pattern H T (st,Bits.read (positions H k) z))
    (hv : ∀ i, i ∉ H.verts → T st i = 0) :
    Pattern G T (st,Bits.read (shifted r k) z) := by
  intro i _
  change degree G _ i % 2 = T st i % 2
  rw [shifted_eq h,h.parity _ (trunc_length H k z) i]
  by_cases hi : i ∈ H.verts
  · exact ht i hi
  rw [degree_external h.wf _ hi,hv i hi]

theorem bare_two {V : Type} [Fintype V] [DecidableEq V] {x : Flags Bool} {c : ℕ}
    {T : Bool → ℕ → ℕ} (u : Realization V H x.2 0 0) (hw : H.WF)
    (hf : u.dummyFactor x.1 c (T x.1)) :
    components H x.2 = c ∧ Pattern H T x := by
  have ht := from_dummy (x:=x) (b:=subdivisionBits (s:=0) Fin.elim0) (cycles:=fun _ => c)
    (T:=T) (M:=u.M) (f:=u.f) (p:=u.p) (q:=u.q) u.record hw
    (by rw [live_empty];exact u.trace) hf.1 hf.2.1 hf.2.2
  exact ⟨no_subdivisions ht.2.1,ht.2.2⟩

theorem bare_three {V : Type} [Fintype V] [DecidableEq V] {x : Flags (Fin 3)} {c : ℕ}
    {T : Fin 3 → ℕ → ℕ} (u : Realization V H x.2 0 0) (hw : H.WF)
    (hf : u.hubFactor c (T x.1)) :
    components H x.2 = c ∧ Pattern H T x := by
  have ht := from_hub (x:=x) (b:=subdivisionBits (s:=0) Fin.elim0) (cycles:=fun _ => c)
    (T:=T) (M:=u.M) (f:=u.f) (p:=u.p) (q:=u.q) u.record hw
    (by rw [live_empty];exact u.trace) hf.1 hf.2.1 hf.2.2
  exact ⟨no_subdivisions ht.2.1,ht.2.2⟩

theorem two_flags {p q : ℕ} (h : Trace G (H,r)) (hw : (addEdge H p q).WF)
    (hz : Regular (addEdge H p q) z) :
    components H (Bits.read (positions H 1) z) = cycles (addEdge H p q) z ∧
    Pattern G (fun b => terminals b p q) (bit 0 z,Bits.read (shifted r 1) z) := by
  have hpq := hw.2 (p,q) List.mem_cons_self
  have hp : p ∈ H.verts := hpq.1
  have hq : q ∈ H.verts := hpq.2.1
  let a : Points H := ⟨p,List.mem_toFinset.mpr hp⟩
  let b : Points H := ⟨q,List.mem_toFinset.mpr hq⟩
  let x := pack bit (positions H 1) 0 z
  let c := cycles (addEdge H p q) z
  let u := bare h.wf x.2 a b
  have hf : u.dummyFactor x.1 c (terminals x.1 p q) :=
    ((show_duo h.wf a b z).realize hw hz).2
  have ht := bare_two (x:=x) (T:=fun b => terminals b p q) u h.wf hf
  refine ⟨ht.1,project (k:=1) (z:=z) h _ ht.2 ?_⟩
  intro i hi
  simp [terminals,Multi.deficit,ne_of_mem_of_not_mem hp hi,ne_of_mem_of_not_mem hq hi]

theorem three_flags {p q t v : ℕ} (h : Trace G (H,r)) (hw : (Source.star H v p q t).WF)
    (hz : Regular (Source.star H v p q t) z) :
    components H (Bits.read (positions H 3) z) = cycles (Source.star H v p q t) z ∧
    Pattern G (trioT p q t) (omission (0,1) z,Bits.read (shifted r 3) z) := by
  have he := star_ends hw
  let a : Points H := ⟨p,List.mem_toFinset.mpr he.first⟩
  let b : Points H := ⟨q,List.mem_toFinset.mpr he.second⟩
  let l : Points H := ⟨t,List.mem_toFinset.mpr he.third⟩
  let x := pack omission (positions H 3) (0,1) z
  let c := cycles (Source.star H v p q t) z
  let m := pairT a b l x.1
  let u := bare h.wf x.2 m.1 m.2
  have hf : u.hubFactor c (trioT p q t x.1) :=
    ((show_trio h.wf a b l he.fresh (star_state h.wf hw hz)).realize hw hz).2
  have ht := bare_three (x:=x) (T:=trioT p q t) u h.wf hf
  refine ⟨ht.1,project (k:=3) (z:=z) h _ ht.2 ?_⟩
  intro i hi
  unfold trioT pairT
  split_ifs <;>
    simp [terminals,Multi.deficit,ne_of_mem_of_not_mem he.first hi,
      ne_of_mem_of_not_mem he.second hi,ne_of_mem_of_not_mem he.third hi]

end Poly.Suppress
