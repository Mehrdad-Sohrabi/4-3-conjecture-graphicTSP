import Gap.SourceThreeGate
import Gap.EarLedger
import Gap.QuotientLocal

/-! The universal three-site gate rule on a selected ear wiring.
The host supplies the two direct corner neighbours and the triangle
condition from its packing. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Source.Triple
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}

def corners (C : Cover G) (k : C.Piece) := univ.filter fun i : ↥(fiber k) => C.Corner i.val

theorem ring_pair (hn : ¬ Contraction.Plain k) (i : ↥(fiber k))
    (hd : (neigh (inside k) i).card = 3) :
    ∃ j ∈ corners C k, ∃ l ∈ corners C k, j ≠ l ∧ (inside k).Adj i j ∧ (inside k).Adj i l := by
  have hi : C.owner i.val = k := mem_fiber.mp i.property
  have hc : C.Corner i.val := by
    by_contra hh
    have h := C.noncorner (fun he => hn (hi ▸ he)) hh
    rw [member_degree,h.2,h.1] at hd
    contradiction
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (neigh C.F i.val).card by
    rw [C.two_corner hc]; decide)
  have extend (j) (hj : j ∈ neigh C.F i.val) :
      ∃ l ∈ corners C k, l.val = j ∧ (inside k).Adj i l := by
    have he := mem_neigh.mp hj
    have hmem := mem_fiber.mpr ((C.ring_together he.reachable).symm.trans hi)
    exact ⟨⟨j,hmem⟩,mem_filter.mpr ⟨mem_univ _,_,mem_neigh.mpr he.symm⟩,rfl,
      inside_edge.mpr (C.red he)⟩
  obtain ⟨u',hu',rfl,he⟩ := extend _ hu
  obtain ⟨v',hv',rfl,hf⟩ := extend _ hv
  exact ⟨_,hu',_,hv',Subtype.val_injective.ne_iff.mp huv,he,hf⟩

theorem ring_triangle (hk : C.RingMember k) (hn : ¬ C.Exceptional k) :
    Triangles (inside k) (corners C k) := by
  intro i j l hi hj hl
  have hm : C.owner i.val = k := mem_fiber.mp i.property
  exact mem_filter.mpr ⟨mem_univ _,C.triangle_corner (i:=i.val) (j:=j.val) (k:=l.val)
    (by rw [hm];exact hk) (by rw [hm];exact hn) hi hj hl⟩

theorem pay_three_sites (hk : C.RingMember k) (hn : ¬ C.Exceptional k)
    (T : Fin 3 → ↥(fiber k)) (ht : Function.Injective T)
    (ha : ∀ v : ↥(fiber k), Accounts.Active X.a X.b (fiber k) v.val ↔ ∃ z, T z = v)
    (hd : ∀ i, C.Corner i.val → (neigh (inside k) i).card = 2 →
       Accounts.Active X.a X.b (fiber k) i.val)
    (haway : ∀ S : Finset ↥(fiber k), T 0 ∉ S → T 1 ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2)
    (ho : Descends X.a X.b (fiber k) X.level)
    {i j : X.Wire} (hout : X.outs k = {i,j}) (hi : X.a i = (T 0).val)
    (hj : X.a j = (T 1).val)
    (hp : (X.insideAt k (X.a i)).card = 3 → Pure X.a X.b (fiber k) i)
    (hq : Pure X.a X.b (fiber k) j) :
    X.pay k (base k) := by
  have h₃ : 3 ≤ Fintype.card ↥(fiber k) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective T ht
  have hnp : ¬ Contraction.Plain k := fun h =>
    ht.ne (by decide : (0 : Fin 3) ≠ 1) (Subtype.ext (h _ _
      (mem_fiber.mp (T 0).property) (mem_fiber.mp (T 1).property)))
  have h₂ := member_twoConnected C.subcubic k
  have hg := h₂.connected h₃
  have hb := h₂.bridgeless h₃
  have hs : Subcubic C.packing := C.subcubic
  have hr := obtain_states hg hb (hs.part _) ht (ring_pair (C:=C) hnp)
    (fun v hv hu => (ha v).mp (hd v (mem_filter.mp hv).2 hu))
    (ring_triangle hk hn) haway
  apply Triple.gate X.physical ho (fun _ _ he => X.host he) (Source.base hg hb)
    ht ha hout hi hj _ hq hr
  intro hi'
  apply hp
  change (Missing.inner X.a X.b (fiber k) (X.a i)).card = 3
  rw [hi,X.inner_card k _ (T 0).property,← member_degree k (T 0)]
  exact hi'

end Gap.Ear.Wiring
