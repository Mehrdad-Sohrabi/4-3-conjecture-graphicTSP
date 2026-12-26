import Gap.AccountsReduction
import Gap.AccountsGrouped

/-! # Direct use of the shore reduction in the contracted cover -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

open Circle.Stem

structure ShoreInput where
  Z : Finset V
  x : ↥Z
  y : ↥Z
  e : Plan.Label H.links
  d : Plan.Label H.links
  subset : Z ⊆ fiber k
  inside : Separation.Nonseparable (induced (a H.links) (b H.links) Z)
  lower : H.plan.lower k ∉ Z
  boundary : crosses (a H.links) (b H.links) (fiber k) Z = {e,d}
  off : ∀ g, a H.links g ∈ Z → b H.links g ∈ fiber k
  first : OuterSite (a H.links) (b H.links) Z e x.val
  second : OuterSite (a H.links) (b H.links) Z d y.val
  different : x ≠ y
  dx : (Missing.inner (a H.links) (b H.links) Z x.val).card = 2
  dy : (Missing.inner (a H.links) (b H.links) Z y.val).card = 2
  available : ∀ v ∈ Z, v ≠ x.val → v ≠ y.val → Active (a H.links) (b H.links) Z v →
    (Missing.inner (a H.links) (b H.links) Z v).card = 2
  pair : (∀ v ∈ Z, v ≠ x.val → v ≠ y.val → ¬ Active (a H.links) (b H.links) Z v) →
    StrictPair G Z x y

lemma shore_rule (hs : H.ThinSites k) (z : H.ShoreInput k) :
    H.fitsGate k (H.allowanceCost k 0) := by
  have hk : ¬Contraction.Plain k :=
    fun h => z.different (Subtype.ext (h _ _ (mem_fiber.mp (z.subset z.x.property))
      (mem_fiber.mp (z.subset z.y.property))))
  have hlev : ∀ v ∈ fiber k, ∀ w ∈ fiber k, H.level v = H.level w :=
    fun _ hv _ hw => congrArg H.rank ((mem_fiber.mp hv).trans (mem_fiber.mp hw).symm)
  have he : H.roots k = if H.port k (H.plan.lower k) = ∅ then {H.plan.lower k} else ∅ := by
    simp [roots,H.at_lower]
  have hd (v : V) (hv : v ∈ z.Z) :
      (Missing.inner (a H.links) (b H.links) z.Z v).card ≤ 3 := by
    apply le_trans _ (H.small k v (z.subset hv))
    apply card_le_card
    intro e hh
    obtain ⟨he,ha,hb⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨he,z.subset ha,z.subset hb⟩
  have h := shore_price (Plan.host H.links C.packing_host) (H.descend k) hlev
    (H.member k hk) z.subset z.inside (mem_fiber.mpr (H.plan.lo k)) z.lower z.boundary
    z.off (fun v hv hn => hs.2 v (mem_sdiff.mp hv).1 hn) hs.1 he hd z.first z.second
    z.different z.dx z.dy z.available z.pair
  apply h.mono
  unfold allowanceCost roots
  split <;> simp

end
end Gap.Cover.Augmentation
