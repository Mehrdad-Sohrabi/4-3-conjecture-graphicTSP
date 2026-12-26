import Gap.SourceMixedShore
import Gap.AdaptiveMobile

/-! Sharp ring prices at roots, at single outlets, and at distinct
outlets with one noncubic site. Includes the two-edge-cut reductions,
the cubic-source deletion, and the inactive-source rule. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {t : V} {R : Finset V}

lemma active_corners (ha : X.EffectiveCorners k) (i : ↥(fiber k)) (hi : C.Corner i.val)
    (h₂ : (neigh (inside k) i).card = 2) : X.Active k i.val :=
  ha i.val i.property hi ((X.vertex_measure k Subset.rfl i).symm.trans h₂)

theorem single_ring (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (hd : X.Down k) (ht : t ∈ fiber k) (ha : X.EffectiveCorners k)
    (h₀ : ∀ e ∈ X.outs k, X.a e = t) (hu : (X.outs k).card ≤ 1)
    (he : R = if X.outs k = ∅ then {t} else ∅) :
    X.Accountable k R (base k - 4 * R.card) := by
  let p : ↥(fiber k) := ⟨t,ht⟩
  rcases X.select_away (p:=p) (q:=p) (nonplain_ring _ hr) (fun e he => .inl (h₀ e he))
    with h|⟨Z,h,hn,_,ho⟩
  · by_cases hs : ∃ i : ↥(fiber k), i ≠ p ∧ X.Active k i.val
    · right
      have hm : X.Internal k := X.active_single (p:=p) (X.active_corners ha)
        (fun S hp => h S hp hp) hs
      rcases Classical.em (X.outs k = ∅) with hh|hh
      · simp only [he,hh,ite_true,card_singleton,Nat.cast_one,mul_one]
        exact @fare_root V _ _ G C.packing X k t hm hh ht
      simp only [he,ite_eq_right hh,card_empty,Nat.cast_zero,mul_zero,sub_zero]
      exact @fare_one V _ _ G C.packing X k hm hd (le_antisymm hu (Nat.one_le_iff_ne_zero.mpr (mt card_eq_zero.mp hh)))
    left
    exact X.inactive_rate k hr hex hd ht h₀ hu ha
      (fun v hv h₁ h₂ => hs ⟨⟨v,hv⟩,fun h => h₁ (congrArg Subtype.val h),h₂⟩) he
  exact X.narrow_charge hr hex hd ht ha h hn ho (by omega)
    (fun _ hi _ hj _ => card_le_one.mp hu _ hi _ hj) (fun e he ht => (ht (h₀ e he)).elim)
    (fun hn => by obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp hn; exact ⟨e,he,h₀ _ he⟩) he

theorem root_ring (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (ht : t ∈ fiber k) (ha : X.EffectiveCorners k) (ho : X.outs k = ∅) :
    X.Accountable k {t} (base k - 4) := by
  have hd : X.Down k := by
    intro e ha hb
    have he : e ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,ha,hb⟩
    simp [ho] at he
  simpa using X.single_ring (R:={t}) hr hex hd ht ha (by simp [ho]) (by simp [ho])
    (by simp [ho])

theorem sole_ring (hr : C.RingMember k) (hex : ¬C.Exceptional k) (hd : X.Down k)
    (ha : X.EffectiveCorners k) (ho : (X.outs k).card = 1) :
    X.Accountable k ∅ (base k) := by
  obtain ⟨e,he⟩ := card_eq_one.mp ho
  have ht : X.a e ∈ fiber k :=
    (mem_filter.mp (show e ∈ X.outs k by simp [he])).2.1
  simpa using X.single_ring (R:=∅) hr hex hd ht ha (by simp [he]) ho.le (by simp [he])

def LinkedExits (k : C.Piece) :=
  ∀ e ∈ X.outs k, ∀ d ∈ X.outs k, X.Away k (C.owner (X.b e)) (C.owner (X.b d))

theorem thin_ring (hr : C.RingMember k) (hex : ¬C.Exceptional k) (hd : X.Down k)
    (ha : X.EffectiveCorners k) (ho : (X.outs k).card = 2)
    (hs : X.Separate k) (ht : X.ThinPair k) (hl : X.LinkedExits k) :
    X.Accountable k ∅ (base k) := by
  obtain ⟨i,hi,ht⟩ := ht
  obtain ⟨j,hj⟩ := card_eq_one.mp (show ((X.outs k).erase i).card = 1 by
    rw [card_erase_of_mem hi,ho])
  have hout : X.outs k = {i,j} := by rw [← hj,insert_erase hi]
  have hj' : j ∈ X.outs k := by simp [hout]
  have hij : i ≠ j := by intro hij; simp [hout,hij] at ho
  let p : ↥(fiber k) := ⟨X.a i,(mem_filter.mp hi).2.1⟩
  let q : ↥(fiber k) := ⟨X.a j,(mem_filter.mp hj').2.1⟩
  have hne : p ≠ q := fun h => hij (hs hi hj' (congrArg Subtype.val h))
  have hh (e) (he : e ∈ X.outs k) : X.a e = p.val ∨ X.a e = q.val := by
    rw [hout,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rcases X.select_away (nonplain_ring _ hr) hh with h|⟨Z,h,hn,_,ho'⟩
  · exact .inr (X.fare_two_complete hr hex (X.active_corners ha) h hd hout rfl rfl hne
      (hl i hi j hj'))
  simpa using X.narrow_charge (R:=∅) hr hex hd p.property ha h hn ho' ho.le hs
    (fun e he hn => ht e he (fun h => hn (congrArg X.a h)))
    (fun _ => ⟨i,hi,rfl⟩) (by simp [hout])

end Gap.Ear.Wiring
