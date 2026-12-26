import Gap.AdaptiveThinStrict
import Gap.SourceGroupedFare

/-! Saturate two exits at one site and preserve the exact gate
marginal at a second effective site. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts Circle.Stem Slots
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] {G : SimpleGraph V} {p q : V}
    {L : Exterior X V D} {T : Finset D}

omit [Fintype V] [DecidableEq D] in
lemma Exterior.program_signal (h : L.Effective q) : Program L.a L.b L.z (L.Signal q) := by
  let P := fun e => decide (e ∈ L.port q)
  apply Program.before (P:=P) (S:=fun _ _ _ _ => True)
    (Program.free (split_loopless _ _ L.loopless)
      (split_bridgeless L.loopless L.safe (Exterior.port_safe h)) (by intros; trivial))
  intro I _ w C _ he hm _
  exact (sum_congr rfl (fun i _ => if_congr
    (by rw [split_flag (C i) (he i none) (filter_subset _ _)]) rfl rfl)).trans (hm none)

omit [Fintype X] [Fintype V] in
theorem held_signal (ht : ∀ d ∈ T, Exit L p d) (h₂ : T.card = 2)
    (hs : Safe L.a L.b L.z (picked T)) (hq : L.Effective q) (hne : q ≠ p) :
    Mobile L.a L.b L.z (Assessed L.a L.b (fun I _ w C =>
      (∀ i, ∃ d ∈ T, C i d = true) ∧ L.Signal q I w C)) := by
  intro Y F fy dy ff l r y j hl hb hh
  let hr : Relay L l r y j := ⟨hh,hl,hb⟩
  let K := hr.network p
  let U := T.image j
  have ht' (e) (he : e ∈ U) : Exit K p e := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    exact hr.exit (ht _ hd)
  have hp (d) (hd : d ∈ U) := (ht' d hd).site
  have he : (inc K.a K.b K.z).filter (fun e => picked U e) = U := by
    ext e
    simp only [mem_filter,picked,decide_eq_true_eq]
    exact and_iff_right_of_imp fun hh => (ht' _ hh).incident
  have hs' : Safe K.a K.b K.z (picked U) := hh.safe hs
  have hc : K.Effective q := hr.effective hq
  have heff := collected_effective hc hne hp hs'
  apply Program.before (P:=picked U) (Exterior.program_signal heff)
  intro I _ w C hw hg hm hf hw' _
  constructor
  · intro i
    obtain ⟨e,_,h₁,hc⟩ := split_hit (P:=picked U)
      (by rw [he]; unfold U; rw [card_image_of_injective _ j.injective,h₂]) hw hg hm hw' i
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (of_decide_eq_true h₁)
    exact ⟨d,hd,hc⟩
  apply Eq.trans _ hf
  apply sum_congr rfl
  intro i _
  apply if_congr _ rfl rfl
  rw [Exterior.port_flag,Exterior.port_flag,← Nat.not_even_iff_odd,← Nat.not_even_iff_odd]
  change ¬ Even (L.load ((fun d => C i (some d)) ∘ j) q) ↔ _
  rw [hr.load _ p]
  exact not_congr (collected_load hp hs' (hg i none) q)

theorem strict_held (ht : ∀ d ∈ T, Exit L p d) (h₂ : T.card = 2)
    (hs : Safe L.a L.b L.z (picked T)) (hq : L.Effective q) (hne : p ≠ q)
    (hquiet : ∀ i, Inner p q i → ¬ L.Effective i) (hr : Strict G p q) :
    Mobile L.a L.b L.z (Assessed L.a L.b (fun I _ w C =>
      Body G L (4 * (Fintype.card V : ℝ) - 6) I w C ∧ (∀ i, ∃ d ∈ T, C i d = true))) := by
  apply Mobile.map (held_signal ht h₂ hs hq hne.symm)
  rintro I inst w C _ hl ⟨hit,hflag⟩
  obtain ⟨m,n,hm,hn,hprice⟩ := Adaptive.Marked.switch hr
  refine ⟨Exterior.two_body hne.symm (fun i hi => hquiet i ⟨hi.2,hi.1⟩) hl hm hn ?_,hit⟩
  unfold Exterior.Signal at hflag
  rw [hflag]
  linarith

end Gap.Source
