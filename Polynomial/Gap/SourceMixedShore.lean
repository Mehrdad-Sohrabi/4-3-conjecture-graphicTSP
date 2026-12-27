import Gap.SourceMobileNarrow
import Gap.RingQuiet

/-! Minimal two-edge shores, including active cubic vertices.
A standard gate rule suffices when the shore has no active vertices.
All other cases can be programmed on the quotient before sampling. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z : Finset V}
    {p q : ↥(fiber k)} {t : V} {R : Finset V}

def Accountable (k : C.Piece) (R : Finset V) (b : ℝ) :=
  GateCan G X.a X.b (fiber k) R X.level b ∨ X.ReadyFare k R b

lemma Accountable.mono {X : Wiring C.packing G} {b c : ℝ}
    (h : X.Accountable k R b) (hc : b ≤ c) : X.Accountable k R c :=
  h.imp (fun hh => GateCan.mono hh hc) fun hh => ReadyFare.mono hh hc

lemma select_away (hk : ¬Contraction.Plain k)
    (hs : ∀ e ∈ X.outs k, X.a e = p.val ∨ X.a e = q.val) :
    (∀ S : Finset ↥(fiber k), p ∉ S → q ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2) ∨
    ∃ Z, Narrow X.a X.b (fiber k) Z ∧ p.val ∉ Z ∧ q.val ∉ Z ∧
      ∀ e, X.a e ∈ Z → X.b e ∈ fiber k := by
  by_cases h : ∀ S : Finset ↥(fiber k), p ∉ S → q ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2
  · exact .inl h
  right
  push Not at h
  obtain ⟨S,hp,hq,i,hi,hc,hh⟩ := h
  rw [X.vertex_measure k Subset.rfl] at hc
  rw [X.cut_measure k Subset.rfl] at hh
  have hst := sturdy_of_member (X.member k C.subcubic (three k hk)) (three k hk)
  have h₁ : S.image Subtype.val ⊂ fiber k :=
    ⟨by intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact i.property,
      fun he => hp (by simpa using he p.property)⟩
  obtain ⟨Z,hz,hm⟩ := select_narrow hst h₁ ⟨i.val,mem_image_of_mem _ hi,hc⟩ hh.le
  have hn : p.val ∉ Z := fun h => hp (by simpa using hz h)
  have hn' : q.val ∉ Z := fun h => hq (by simpa using hz h)
  refine ⟨Z,hm,hn,hn',?_⟩
  intro e he
  by_contra hf
  rcases hs e (mem_filter.mpr ⟨mem_univ _,hm.sub.1 he,hf⟩) with h|h
  · exact hn (h ▸ he)
  exact hn' (h ▸ he)

lemma narrow_off (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (hd : X.Down k) (ht : t ∈ fiber k) (ha : ∀ i ∈ fiber k, i ≠ t → C.Corner i → (X.insideAt k i).card = 2 → X.Active k i)
    (h : Narrow X.a X.b (fiber k) Z) (ht' : t ∉ Z) (ho : ∀ e, X.a e ∈ Z → X.b e ∈ fiber k)
    (hu : (X.outs k).card ≤ 2) (hi : X.Separate k)
    (hx : ∀ e ∈ X.outs k, X.a e ≠ t → (X.insideAt k (X.a e)).card ≤ 2)
    (hp : X.outs k ≠ ∅ → ∃ e ∈ X.outs k, X.a e = t)
    (he : R = if X.outs k = ∅ then {t} else ∅) :
    X.Accountable k R (base k - 4 * R.card) := by
  by_cases hn : ∃ v ∈ Z, X.Active k v
  · right
    have hf : X.Prepared k := @prepared_of_narrow V _ _ G C X k Z h ho (fun v hv => ha v (h.sub.1 hv) (ne_of_mem_of_not_mem hv ht')) hn
    have hh₀ : X.outs k = ∅ ∨ X.outs k ≠ ∅ := Classical.em _
    rcases hh₀ with hh|hh
    · simp only [he,hh,ite_true,card_singleton,Nat.cast_one,mul_one]
      exact @fare_root V _ _ G C.packing X k t (@Prepared.closed V _ _ G C X k hf) hh ht
    simp only [he,ite_eq_right hh,card_empty,Nat.cast_zero,mul_zero,sub_zero]
    obtain ⟨e,he,het⟩ := hp hh
    have hl := card_pos.mpr (show (X.outs k).Nonempty from ⟨e,he⟩)
    rcases Classical.em ((X.outs k).card = 1) with h₁|h₁
    · exact @fare_one V _ _ G C.packing X k (@Prepared.closed V _ _ G C X k hf) hd h₁
    exact @Prepared.two V _ _ G C X k hf hd (by omega) hi ⟨_,he,fun d hd heq =>
      hx _ hd (fun h => heq (hi hd he (h.trans het.symm)))⟩
  left
  push Not at hn
  have hlim (v) (hv : v ∈ fiber k) : (Missing.ports X.a X.b (fiber k) v).card ≤ 1 := by
    have hh (e) (he : e ∈ Missing.ports X.a X.b (fiber k) v) : e ∈ X.outs k :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1.symm ▸ hv,(mem_filter.mp he).2.2⟩
    exact card_le_one.mpr fun i hi' j hj =>
      hi (hh _ hi') (hh _ hj) ((mem_filter.mp hi').2.1.trans (mem_filter.mp hj).2.1.symm)
  apply X.ring_shore k hr hex hd ht _ (T:=Z)
    ⟨h.sub.1,ht',h.branch,h.size.le,ho,fun v hv => ha v (h.sub.1 hv) (ne_of_mem_of_not_mem hv ht'),fun v hv _ => hn v hv⟩
  · have hh : Missing.ports X.a X.b (fiber k) t = ∅ ↔ X.outs k = ∅ := by
      constructor
      · intro hz
        by_contra he
        obtain ⟨e,he,h₁⟩ := hp he
        have h₂ : e ∈ Missing.ports X.a X.b (fiber k) t :=
          mem_filter.mpr ⟨mem_univ _,h₁,(mem_filter.mp he).2.2⟩
        simp [hz] at h₂
      intro hz
      exact eq_empty_iff_forall_notMem.mpr fun e he =>
        have h₁ : e ∈ X.outs k :=
          mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1.symm ▸ ht,(mem_filter.mp he).2.2⟩
        by simp [hz] at h₁
    simp only [hh]
    exact he
  refine ⟨hlim t ht,?_⟩
  intro v hv hvt
  by_cases hz : Missing.ports X.a X.b (fiber k) v = ∅
  · rw [hz,card_empty,add_zero]
    exact X.small k C.subcubic v hv
  obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp hz
  obtain ⟨_,he,hb⟩ := mem_filter.mp he
  have h₁ := hx e (mem_filter.mpr ⟨mem_univ _,he.symm ▸ hv,hb⟩) (he.trans_ne hvt)
  rw [he] at h₁
  exact Nat.add_le_add h₁ (hlim v hv)

lemma narrow_charge (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (hd : X.Down k) (ht : t ∈ fiber k) (ha : X.EffectiveCorners k)
    (h : Narrow X.a X.b (fiber k) Z) (ht' : t ∉ Z) (ho : ∀ e, X.a e ∈ Z → X.b e ∈ fiber k)
    (hu : (X.outs k).card ≤ 2) (hi : X.Separate k)
    (hx : ∀ e ∈ X.outs k, X.a e ≠ t → (X.insideAt k (X.a e)).card ≤ 2)
    (hp : X.outs k ≠ ∅ → ∃ e ∈ X.outs k, X.a e = t)
    (he : R = if X.outs k = ∅ then {t} else ∅) :
    X.Accountable k R (base k - 4 * R.card) :=
  X.narrow_off hr hex hd ht (fun i hi _ => ha i hi) h ht' ho hu hi hx hp he

end Gap.Ear.Wiring
