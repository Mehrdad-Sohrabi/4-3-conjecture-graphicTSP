import Poly.MarkForest

/-! # Exactly the ancestors of the used pin set are retained. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}
    {a : Rows} {d : T.KeptV D}
variable {h : Carved I vs A G w T D} {H : (T.pieces D G site).Centers h.trunk.regrade}
    {C : Coupon h H d} {l : Slate}

open Finset
noncomputable section

variable {exit : T.Group D G → T.KeptV D} {root : T.Group D G → T.PiecePoint D G site}
    {F : Woods root}

theorem remote_names (h : Carved I vs A G w T D) (i : ℕ) :
    i ∈ remote vs w ↔ ∃ z : T.PiecePoint D G site, codeAt I z = i := by
  rw [h.deleted.names]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨T.embed D G site x,rfl⟩
  rintro ⟨z,rfl⟩
  obtain ⟨x,rfl⟩ := T.represent D G site z
  exact ⟨x,rfl⟩

theorem upward (hf : Shows I (A,vs,w,l) F) (bound : ∀ v, I v < A.length)
    (z : T.PiecePoint D G site) :
    row (routes (A,vs,w,l)) (codeAt I z) = [codeAt I (F.parent z)] := by
  rw [(hf z).1]
  exact row_range (fun i => [parent (A,vs,w,l) i]) (⟨_,bound z.snd.val⟩ : Fin A.length)

theorem upward_closed (hf : Shows I (A,vs,w,l) F)
    {z} (hz : F.Used (pin C) z) : F.Used (pin C) (F.parent z) := by
  by_cases he : z = root z.fst
  · rw [(hf z).2 he]
    exact hz
  exact .above hz he

theorem Elected.retains (he : Elected h H C l) (hc : CentersOK h H)
    (hf : Shows I (A,vs,w,l) F) (bound : ∀ v, I v < A.length)
    (z : T.PiecePoint D G site) :
    used (A,vs,w,l) (codeAt I z) ↔ F.Used (pin C) z := by
  let p : Batch := (A,vs,w,l)
  have ha (y : T.PiecePoint D G site) : codeAt I y ∈ away p :=
    (remote_names h _).mpr ⟨y,rfl⟩
  simp only [used,List.any_eq_true,List.contains_iff_mem,he.inward hc]
  constructor
  · rintro ⟨_,⟨f,rfl⟩,hh⟩
    let query : Query := ((routes p, codeAt I (pin C f)),away p)
    have hs := Layout.sound (p:=query) (fun i => ∃ u : T.PiecePoint D G site,
      codeAt I u = i ∧ F.Used (pin C) u)
      (fun _ _ h => ⟨_,h.symm,.pin f⟩)
      (by
        rintro i _ _ ⟨u,rfl,hu⟩ hm
        change i ∈ row (routes (A,vs,w,l)) (codeAt I u) at hm
        rw [upward hf bound u,List.mem_singleton] at hm
        exact ⟨_,hm.symm,upward_closed hf hu⟩) (codeAt I z) hh
    obtain ⟨u,hu,hz⟩ := hs
    exact codeAt_inj h.graph.inj hu ▸ hz
  intro hz
  induction hz with
  | pin f => exact ⟨_,⟨f,rfl⟩,comp_self (ha _)⟩
  | @above u hu hne ih =>
    obtain ⟨e,he',hh⟩ := ih
    exact ⟨e,he',closed (ha _) (.inr ⟨_,hh,by rw [upward hf bound u]; exact List.mem_singleton_self _⟩)⟩

end
end Poly.Layout.Mark
