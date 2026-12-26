import Gap.EarBudget

/-! # Distinct physical exits at a nonsingleton mixed ear center -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K A U : Finset C.Piece} {side : Edge C.packing G → Bool} {B : Finset (Edge C.packing G)}
  {prev : Requests C.Piece (Edge C.packing G)}

def Separate (k : C.Piece) := Set.InjOn X.a (X.outs k)

lemma contact_eq (k : C.Piece) (e : ↥X.labels) (he : Sum.inr e ∈ X.outs k) :
    C.contact k e.val = X.a (.inr e) := by
  have hm : part C.packing (X.start e) = k := mem_fiber.mp (mem_filter.mp he).2.1
  have hh : part C.packing (X.stop e) ≠ k := mt mem_fiber.mpr (mem_filter.mp he).2.2
  change C.contact k e.val = X.start e
  unfold Cover.contact
  unfold start stop at *
  split_ifs at * <;> grind

lemma separate_center (k : C.Piece) (ho : ¬C.Ordinary k) (hp : ¬Contraction.Plain k)
    (e d : ↥X.labels) (he : X.outs k = {.inr e,.inr d})
    (hm : (C.mixed k).port e.val ≠ (C.mixed k).port d.val) : X.Separate k := by
  have hn : X.a (.inr e) ≠ X.a (.inr d) := by
    rw [Cover.mixed,ite_eq_right ho,ite_eq_right hp] at hm
    change Cover.code (C.contact k e.val) ≠ Cover.code (C.contact k d.val) at hm
    rw [X.contact_eq k e (by rw [he];simp),X.contact_eq k d (by rw [he];simp)] at hm
    exact mt (congrArg Cover.code) hm
  intro i hi j hj hij
  simp only [Finset.mem_coe,he,mem_insert,mem_singleton] at hi hj
  grind

lemma single_separate (k : C.Piece) (hh : (X.outs k).card = 1) : X.Separate k :=
  fun _ hi _ hj _ => card_le_one.mp hh.le _ hi _ hj

lemma separate_ranked (hr : Ranked C.mixed X.labels K side X.rank U B)
    (hc : X.Control U B) :
    ∀ k ∈ U, ¬C.Ordinary k → ¬Contraction.Plain k → X.Separate k := by
  cases hr with
  | @one D q L hs hd =>
    obtain ⟨_,h₁,_,e,d,he,hd,hout⟩ := X.classify L hc hd
    intro k hk ho hp
    by_cases hx : k = q.val
    · subst k
      exact X.separate_center _ ho hp e d hout (by rw [he,hd];exact hs.1)
    exact X.single_separate _ (h₁ _ hk hx)
  | @two D q L i hq hi hu hn hh hd =>
    obtain ⟨_,h₁,_⟩ := X.classify L hc hd
    intro k hk ho _
    exact X.single_separate _ (h₁ _ hk (fun he => ho (he.symm ▸ C.mixed_three hq)))
  | @three k B he hh hf ha =>
    subst K
    intro x hx hn _
    exact (hn ((mem_singleton.mp hx).symm ▸ C.mixed_three hh)).elim

theorem separate_timed (ht : Timed C.mixed X.labels X.rank A prev B)
    (hc : X.Control A B) :
    ∀ k ∈ A, ¬C.Ordinary k → ¬Contraction.Plain k → X.Separate k := by
  induction ht with
  | done => simp
  | @next T K U B J old new hk hs hr he _ ht ih =>
    change X.Control T (freshUnion B J) at hc
    rw [freshUnion_eq] at hc
    obtain ⟨h₁,h₂⟩ := X.control_step hc hk hs ht
    intro k hkt
    by_cases hu : k ∈ U
    · exact X.separate_ranked hr h₁ k hu
    exact ih h₂ k (mem_sdiff.mpr ⟨hkt,hu⟩)

end Gap.Ear.Wiring
