import Gap.SourceQuietStart
import Gap.AdaptiveThinStrict

/-! Split a linked pair into an ordinary Section 11 problem or one
inactive minimal shore. The exterior need not be the original wiring. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}

def Estimate (G : SimpleGraph V) (L : Exterior X V D) (p q : V) (d e : D) :=
  Mobile L.a L.b L.z (Assessed L.a L.b (Quote G L p q d e))

omit [Fintype X] [Fintype V] [Fintype D] [DecidableEq V] in
lemma Exterior.Linked.active (h : L.Linked p a) (hne : p ≠ a) : L.Effective p := by
  obtain ⟨e,d,u,v,he,hd,h₁,h₂,hh⟩ := h
  exact ⟨e,d,u,v,he,hd.trans_ne hne.symm,h₁,h₂,hh⟩

theorem Estimate.strict (hne : p ≠ a) (hl : L.Linked p a) (hs : Strict G p a)
    (ha : ∀ i, Inner p a i → ¬ L.Effective i) (d e : D) : Estimate G L p a d e := by
  unfold Estimate
  apply Mobile.map (Exterior.mobile_strict hne ha (hl.active hne) hs)
  rintro I _ w C hw hm ⟨M,hM,hp,hc⟩
  refine ⟨true,false,M,by simp,.inl rfl,?_,?_⟩
  · intro i
    refine ⟨(hM i).symm,(hM i).supp,?_,hp i,hm.even i,fun x _ => hm.saturated i (hw i) x⟩
    intro S hn h _
    exact (hM i).conn S hn (fun he => by have := (h (he.symm ▸ mem_univ p)).1;contradiction)
  have he := mean_reserved hm.prob (hm.marginal e)
  have hd : (∑ i, w i * ((C i d).toNat : ℝ)) = 2/3 := by
    refine Eq.trans ?_ (hm.marginal d)
    exact sum_congr rfl fun i _ => by cases C i d <;> simp
  simp_rw [mul_left_comm (w _) (3:ℝ),← mul_sum] at hc he
  simp only [charge,ite_true,Bool.false_eq_true,ite_false,mul_add,sum_add_distrib]
  linarith

theorem Estimate.patch (hz : Quiet G L.Effective Z) (hd : Subcubic G)
    (hp : p ∉ Z) (ha : a ∉ Z) (hne : p ≠ a) (he : Exit L a d)
    (h : Start G L.Effective Z p a) (e : D) : Estimate G L p a d e :=
  @Quiet.mobile X V D _ _ _ _ _ G p a L d Z hz hd hp ha hne he h e

end Gap.Source

noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}
variable {Y D : Type} [DecidableEq Y] [Fintype D]
    {L : Exterior Y ↥(fiber k) D} {d e : D}

omit [Fintype D] in
theorem export_active (ha : X.EffectiveCorners k) (hne : p ≠ q) (hl : L.Linked p q)
    (he : ∀ v, Inner p q v → (L.Effective v ↔ X.Active k v.val)) :
    ∀ v ∈ corners C k, (neigh (inside k) v).card = 2 → L.Effective v := by
  intro i hi h₂
  by_cases hp : i = p
  · exact hp.symm ▸ hl.active hne
  by_cases hq : i = q
  · exact hq.symm ▸ hl.rev.active hne.symm
  exact (he i ⟨hp,hq⟩).mpr (X.active_corners ha i (mem_filter.mp hi).2 h₂)

omit [Fintype D] in
theorem exported_quiet (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (ha : X.EffectiveCorners k) (hz : Narrow X.a X.b (fiber k) Z)
    (hp : p.val ∉ Z) (hq : q.val ∉ Z)
    (he : ∀ v, Inner p q v → (L.Effective v ↔ X.Active k v.val))
    (hquiet : ∀ v ∈ Z, ¬ X.Active k v) :
    Quiet (inside k) L.Effective (Blocks.shore (fiber k) Z) := by
  refine ⟨X.minimal_shore hz,?_,X.quiet_ends hr hex ha hz hquiet⟩
  intro i hi h
  have hv := Blocks.mem_shore.mp hi
  exact hquiet _ hv ((he i ⟨fun eq => hp (congrArg Subtype.val eq ▸ hv),
    fun eq => hq (congrArg Subtype.val eq ▸ hv)⟩).mp h)


theorem cold_or_estimate (hr : C.RingMember k) (hex : ¬C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : p ≠ q) (dq : (neigh (inside k) q).card = 3)
    (hl : L.Linked p q) (hp : Exit L p e) (hq : Exit L q d)
    (he : ∀ v, Inner p q v → (L.Effective v ↔ X.Active k v.val))
    (hoff : ∃ v, Inner p q v ∧ L.Effective v) :
    Estimate (inside k) L p q d e ∨
    ∃ S, p ∉ S ∧ q ∉ S ∧ Quiet (inside k) L.Effective S := by
  have hk := nonplain_ring k hr
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by rw [Fintype.card_coe];exact three k hk
  have h₂ := member_twoConnected C.subcubic k
  have hs := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hc := X.export_active ha hne hl he
  by_cases h₀ : ∃ S, p ∉ S ∧ q ∉ S ∧ Rich (inside k) S
  · by_cases hhot : ∀ S, p ∉ S → q ∉ S → Rich (inside k) S → ∃ v ∈ S, L.Effective v
    · left
      unfold Estimate
      exact Source.mobile_hot (V:=↥(fiber k)) (D:=D) (X:=Y) (G:=inside k) (L:=L)
        (h₂.connected hn) (h₂.bridgeless hn) hs (ring_pair (C:=C) hk) hc
        (ring_triangle hr hex) dq hhot h₀ hne hl hq hp
    push Not at hhot
    obtain ⟨T,hp',hq',hT,hcold⟩ := hhot
    obtain ⟨U,hu,hm⟩ := X.shrink_rich hk hT hp'
    right
    have hh (v : ↥(fiber k)) (hv : v.val ∈ U) : v ∈ T := by simpa using hu hv
    have hpu : p.val ∉ U := fun h => hp' (hh _ h)
    have hqu : q.val ∉ U := fun h => hq' (hh _ h)
    refine ⟨Blocks.shore (fiber k) U,mt Blocks.mem_shore.mp hpu,mt Blocks.mem_shore.mp hqu,
      X.exported_quiet hr hex ha hm hpu hqu he ?_⟩
    intro v hv h
    let i : ↥(fiber k) := ⟨v,hm.sub.1 hv⟩
    have hi := hh i hv
    exact hcold i hi ((he i ⟨ne_of_mem_of_not_mem hi hp',ne_of_mem_of_not_mem hi hq'⟩).mpr h)
  left
  unfold Estimate
  refine Source.mobile_two (V:=↥(fiber k)) (D:=D) (X:=Y) (G:=inside k) (L:=L)
    (h₂.connected hn) (h₂.bridgeless hn) hs (ring_pair (C:=C) hk) hc
    (ring_triangle hr hex) ?_ hne hl hq hp hoff
  exact fun S h₁ h₂ i hi hc ht => h₀ ⟨S,h₁,h₂,ht,i,hi,hc⟩

end Gap.Ear.Wiring
