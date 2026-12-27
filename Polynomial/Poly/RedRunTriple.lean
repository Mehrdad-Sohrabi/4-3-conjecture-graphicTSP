import Poly.RedRunState

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Poly.Outer.Direct

variable {T : Fin n → Finset X.Wire}

open Gap.Ear.Wiring Gap.Cover Gap.Slots

theorem red_triple_pair (hm : Normal X r) (ht : X.ProtectedTriple k)
    (hs : (activeVertices X k).card ≤ 2) :
    ∃ (a b : ↥(fiber k)), ActivePair X k a b ∧
      (neigh (Contraction.inside k) a).card = 2 ∧
      (C.allowance k = 0 → Unlock.Bud.Supplied (Contraction.inside k) a b) := by
  have hl := hm.2.2.2.1 k
  obtain ⟨hd,hr,e,d,f,ho,_,he,hne,hsite⟩ := ht
  have hie : e ∈ X.outs k := by simp [ho]
  have hif : f ∈ X.outs k := by simp [ho]
  let a : ↥(fiber k) := ⟨X.a e,(mem_filter.mp hie).2.1⟩
  let b : ↥(fiber k) := ⟨X.a f,(mem_filter.mp hif).2.1⟩
  have hn : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have ha : X.Active k a.val :=
    X.linked_active C.subcubic hie hif rfl rfl hn (hl _ hie _ hif)
  have hb : X.Active k b.val :=
    X.linked_active C.subcubic hif hie rfl rfl hn.symm (hl _ hif _ hie)
  have ht : activeVertices X k = {a.val,b.val} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨a.property,ha⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨b.property,hb⟩))) (by rw [card_pair hne]; exact hs)
  have hp : ActivePair X k a b := by
    refine ⟨hn,ha,hb,?_⟩
    intro y hy h₁ h₂ hh
    have : y ∈ activeVertices X k := mem_filter.mpr ⟨hy,hh⟩
    rw [ht,mem_insert,mem_singleton] at this
    exact this.elim h₁ h₂
  have hi : (X.outs k).image X.a = {a.val,b.val} := by
    simp [a,b,ho,← he]
  have ht' : (neigh (Contraction.inside k) a).card = 2 := by
    rw [X.vertex_measure k Subset.rfl a]
    exact Mandate.fixed_degree X hsite
  refine ⟨a,b,hp,ht',?_⟩
  intro hz
  have hx : ¬ C.Exceptional k := fun h => by have := C.exceptional_allowance h; omega
  have hh : ¬ TwinBarrier (C:=C) k a b := fun h => by have := h.1; omega
  intro m f W hW
  exact ring_run_supply hr hx (hp.corners hm hi hz) hp hh f hW

theorem red_triple_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (ho : ¬ C.Ordinary k) (hh : ThreeCalls X k) (ht : GateAt X T k)
    (hp : ∀ i ∈ fiber k, P i = redReq (X:=X) T (X.requestAt k) i) :
    RedEarns d X w v l k (limit r k) := by
  have he := hh.1
  have hk : k ≠ r := by rintro rfl; simp [hm.1] at he
  have htri : X.ProtectedTriple k :=
    (hm.2.2.2.2 k hk ho).resolve_left (fun hx => by have := hx.1.2.2.1; omega)
  have hg := red_held ht (Mandate.hold_triple (hm.2.2.2.1 k) htri).1 hp
  have hi : toll X P v k = 6 := by norm_num [toll,hg,he]
  obtain ⟨a,b,ha,hd,hs⟩ := red_triple_pair hm htri hh.2.le
  have ho' := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k := fun _ => hm.2.1 k hk
  have hstate := red_state (v:=v) h hw hm hz ht hp he.le ha
  by_cases h₀ : C.allowance k = 0
  · have h₁ := leaf_pair h hw ho' hx hz ha.1 hstate (hs h₀)
    apply RedEarns.mono (redStation_include h₁)
    rw [hi,limit,base,ite_eq_right hk,h₀]
    push_cast
    linarith
  have hb := Poly.Layout.Physical.ThinPair.bridgeless (C:=C) (k:=k) (a:=a) (b:=b) (.inl hd)
  have hc := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have h₁ := weak_pair h hw ho' hx hz ha.1 hstate hb hc hd
  apply RedEarns.mono (redStation_include h₁)
  have hf : (1:ℝ) ≤ C.allowance k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀
  rw [hi,limit,base,ite_eq_right hk]
  linarith

end Poly.Layout.Physical
