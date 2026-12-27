import Gap.EarSproutControl

/-! # Every added arm starts at a marked pair -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Contraction Accounts Sprout
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G}
  {K T U D : Finset C.Piece} {side : Edge C.packing G → Bool} {B J : Finset (Edge C.packing G)}
  {old new : Requests C.Piece (Edge C.packing G)}
  {W E : Type} [Fintype W] [Fintype E] {r o k : C.Piece}
  {P : Layer.Plan C.exterior K D side (rooted C o) (prescribed C.packing) r}
  {Y : Layer.Frame P W E}

open Slots

lemma marked_fixed {e : ↥X.labels} (he : Sum.inr e ∈ X.outs k) (hm : canExtend C k e.val) :
    C.RingMember k ∧ X.a (.inr e) ∈ C.fixedSites k := by
  have hp := hm.1
  have hv : X.a (.inr e) ∈ fiber k := (mem_filter.mp he).2.1
  have hn : C.owner (X.a (.inr e)) ≠ C.owner (X.b (.inr e)) := X.unequal e
  have h₁ : C.packing.Adj (X.a (.inr e)) (X.b (.inr e)) := by
    simp only [a,b,Sum.elim_inr,start,stop]
    split
    · exact hm.2.symm
    exact hm.2
  obtain ⟨hc,hk,hd⟩ := C.bridge_corner h₁ hn (by rw [show C.owner _ = _ from mem_fiber.mp hv];exact hp)
  refine ⟨⟨_,mem_fiber.mp hv,hc⟩,mem_filter.mpr ⟨hv,hc,?_,?_⟩⟩
  · rw [hd,C.two_corner hc]
  rw [hk]
  simp

lemma mixed_equal (hr : C.RingMember k) {e d : ↥X.labels} (he : Sum.inr e ∈ X.outs k)
    (hd : Sum.inr d ∈ X.outs k) :
    (C.mixed k).port e.val = (C.mixed k).port d.val ↔ X.a (.inr e) = X.a (.inr d) := by
  have ho : ¬C.Ordinary k := fun h => Cover.no_ring_ordinary h hr
  have hp : ¬Contraction.Plain k := by
    obtain ⟨v,hv,hc⟩ := hr
    exact fun h => C.plain_off_ring (hv.symm ▸ h) hc
  rw [Cover.mixed,ite_eq_right ho,ite_eq_right hp]
  change Cover.code (C.contact k e.val) = Cover.code (C.contact k d.val) ↔ _
  rw [X.contact_eq _ _ he,X.contact_eq _ _ hd]
  exact ⟨code_eq,congrArg Cover.code⟩

namespace Branching
variable (M : X.Branching Y U B)
include M

lemma triple (hk : k ∈ Y.used) {d : Edge C.packing G}
    (hd : d ∈ B) (hn : d ∉ Y.labels) (hh : Leads C.exterior X.rank d k) :
    X.ProtectedTriple k := by
  obtain ⟨u,v,huv,hu,hv,hq,h₁,h₂⟩ := M.extra.valid k hk d hd hn hh
  let u' : ↥X.labels := ⟨Y.edge u,M.control.1 (M.extra.keeps (Y.edge_mem u))⟩
  let v' : ↥X.labels := ⟨Y.edge v,M.control.1 (M.extra.keeps (Y.edge_mem v))⟩
  let f : ↥X.labels := ⟨d,M.control.1 hd⟩
  have he : Sum.inr u' ∈ X.outs k := M.out hu
  have hv' : Sum.inr v' ∈ X.outs k := M.out hv
  have hf : Sum.inr f ∈ X.outs k := M.goes hd hh
  obtain ⟨hr,hfixed⟩ := marked_fixed he hq
  refine ⟨M.down (M.extra.grows hk),hr,M.wire u,M.wire v,.inr f,?_,M.inj.ne huv,
    (mixed_equal hr he hv').mp h₁,mt (mixed_equal hr he hf).mpr h₂,hfixed⟩
  apply Subset.antisymm
  · intro e he
    obtain ⟨a,rfl,ha,ha'⟩ := M.all_out (M.extra.grows hk) he
    by_cases hx : a.val ∈ Y.labels
    · obtain ⟨z,hz,hz'⟩ := M.base_wire hx ha'
      rw [← hz]
      by_cases h : u = z
      · rw [h];simp
      have he := Y.two u v z ⟨k,Y.used_sub hk⟩ hu hv hz' huv h
      rw [he];simp
    have he : a = f := Subtype.ext (M.extra.unique k _ ha hx ha' d hd hn hh)
    rw [he];simp
  exact insert_subset he (insert_subset hv' (singleton_subset_iff.mpr hf))

end Branching
end Gap.Ear.Wiring
