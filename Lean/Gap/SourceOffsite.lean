import Gap.SourceGroupedFare
import Gap.RingOffsite

/-! The outgoing site needs no effectiveness hypothesis. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {t : V} {R : Finset V}

lemma prepared_one (hk : ¬Contraction.Plain k) (ht : t ∈ fiber k)
    (h₀ : ∀ e ∈ X.outs k, X.a e = t)
    (ha : ∀ i ∈ fiber k, i ≠ t → C.Corner i → (X.insideAt k i).card = 2 → X.Active k i)
    (haway : ∀ S : Finset ↥(fiber k), (⟨t,ht⟩ : ↥(fiber k)) ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2)
    (he : ∃ i ∈ fiber k, i ≠ t ∧ X.Active k i) : X.Prepared k := by
  let p : ↥(fiber k) := ⟨t,ht⟩
  have hs : Subcubic C.packing := C.subcubic
  have hh : Source.Input (inside k) p (corners C k)
      (fun i => (X.face k).Effective i ∨ i = p) := by
    refine ⟨X.internal_connected _ hk,hs.part _,ring_pair (C:=C) hk,?_,haway,?_⟩
    · intro v hv h₂
      by_cases he : v = p
      · exact .inr he
      exact .inl (X.face_active v.property (ha _ v.property (fun h => he (Subtype.ext h))
        (mem_filter.mp hv).2 ((X.vertex_measure k Subset.rfl v).symm.trans h₂)))
    obtain ⟨i,hi,hne,he⟩ := he
    exact ⟨⟨i,hi⟩,fun h => hne (congrArg Subtype.val h),.inl (X.face_active hi he)⟩
  obtain ⟨c,H,hc,he,hg,hb,h₂⟩ := hh.prepare
  refine ⟨H,hg,Shore.nonseparable hb (Shore.down (hs.part _) hg),c,?_,h₂,he.resolve_right hc⟩
  intro ho
  obtain ⟨e,he,heq⟩ := mem_image.mp ho
  exact hc (Subtype.ext (heq.symm.trans (h₀ _ he)))

theorem single_offsite (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (hd : X.Down k) (ht : t ∈ fiber k)
    (ha : ∀ i ∈ fiber k, i ≠ t → C.Corner i → (X.insideAt k i).card = 2 → X.Active k i)
    (h₀ : ∀ e ∈ X.outs k, X.a e = t) (hu : (X.outs k).card ≤ 1)
    (he : R = if X.outs k = ∅ then {t} else ∅) :
    X.Accountable k R (base k - 4 * R.card) := by
  let p : ↥(fiber k) := ⟨t,ht⟩
  rcases X.select_away (p:=p) (q:=p) (nonplain_ring _ hr) (fun e he => .inl (h₀ e he))
    with h|⟨Z,h,hn,_,ho⟩
  · by_cases hs : ∃ i ∈ fiber k, i ≠ t ∧ X.Active k i
    · right
      have hm := X.prepared_one (nonplain_ring _ hr) ht h₀ ha (fun S hp => h S hp hp) hs
      rcases Classical.em (X.outs k = ∅) with hh|hh
      · simp only [he,hh,ite_true,card_singleton,Nat.cast_one,mul_one]
        exact @fare_root V _ _ G C.packing X k t hm.closed hh ht
      simp only [he,ite_eq_right hh,card_empty,Nat.cast_zero,mul_zero,sub_zero]
      exact @fare_one V _ _ G C.packing X k hm.closed hd
        (le_antisymm hu (Nat.one_le_iff_ne_zero.mpr (mt card_eq_zero.mp hh)))
    push Not at hs
    exact .inl (X.inactive_offsite k hr hex hd ht h₀ hu ha hs he)
  exact X.narrow_off hr hex hd ht ha h hn ho (by omega)
    (fun _ hi _ hj _ => card_le_one.mp hu _ hi _ hj) (fun e he ht => (ht (h₀ e he)).elim)
    (fun hn => by obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp hn; exact ⟨e,he,h₀ _ he⟩) he

theorem sole_offsite (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (hd : X.Down k) (ht : t ∈ fiber k)
    (ha : ∀ i ∈ fiber k, i ≠ t → C.Corner i → (X.insideAt k i).card = 2 → X.Active k i)
    (h₀ : ∀ e ∈ X.outs k, X.a e = t) (hu : (X.outs k).card = 1) :
    X.Accountable k ∅ (base k) := by
  have hn : X.outs k ≠ ∅ := mt card_eq_zero.mpr (by omega)
  simpa using X.single_offsite (R:=∅) hr hex hd ht ha h₀ hu.le (by simp [hn])

end Gap.Ear.Wiring
