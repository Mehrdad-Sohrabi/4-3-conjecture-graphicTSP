import Gap.AdaptivePhysical

/-! # A chain has one variable reservation and a fixed interior charge -/
noncomputable section
namespace Gap.Adaptive.Network
open Finset GraphicTSP GraphicTSP.Matching Labelled Peripheral
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {J : MGraph} {φ : E → J.Edge} {active : J.Edge → Prop} {z c : ℕ} {b : J.Edge}
    {S T : Finset ℕ} {v t : V} {i : ℕ} {N : Network G J active φ}

omit [Fintype V] in
lemma unique_start (N : Network G J active φ) (r : ℕ → ℕ) (h : J.WF)
    (f : J.Edge) (hf : active f) :
    ∃ e, φ e = f ∧ N.base (N.tail r e) = some (rear r f) ∧
      ∀ g, φ g = f → g ≠ e → N.base (N.tail r g) = none := by
  obtain ⟨v,hv⟩ := N.full _ hf _ ((incident r f _).mpr (.inl rfl))
  obtain ⟨_,_,inj,sur⟩ := N.nodes v _ hv
  obtain ⟨e,he,heq⟩ := sur (show f ∈ {f | active f ∧ J.Incident f (rear r f)}
    from ⟨hf,(incident r f _).mpr (.inl rfl)⟩)
  have hs : N.tail r e = v := exit_of h hv he (congrArg (rear r) heq)
  refine ⟨e,heq,by rw [hs,hv],?_⟩
  intro g hg hne
  cases hn : N.base (N.tail r g) with
  | none => rfl
  | some i =>
    have hh := N.from_node r g hn
    rw [hg] at hh
    have ht : N.tail r g = v := N.unique _ _ i hn (hh ▸ hv)
    have hi : g ∈ inc N.a N.d v := by
      rw [← N.incident_set r]
      exact mem_filter.mpr ⟨mem_univ _,Or.inl ht⟩
    exact (hne (inj hi he (hg.trans heq.symm))).elim

def fixedCharge (active : J.Edge → Prop) (φ : E → J.Edge) (f : J.Edge) : ℝ :=
  (univ.filter (fun e => φ e = f)).card - if active f then 1 else 0

variable (B : Ends N t z c) (A : Zones J b z c S T) (P : Plan J z c S T)
    (x : Meet S z) (y : Fork T c)

lemma count (f : J.Edge) : (order B A P x y).count φ f =
    fixedCharge active φ f + reserved (P.rank x y) f := by
  let r := P.rank x y
  let F := univ.filter (fun e => φ e = f)
  unfold Order.count fixedCharge
  by_cases hf : active f
  · obtain ⟨e,he,hv,hi⟩ := N.unique_start r A.kernel.wf f hf
    have he' : e ∈ F := mem_filter.mpr ⟨mem_univ _,he⟩
    have hh (g) (hg : g ∈ F.erase e) :
        (if (order B A P x y).reserve g then (1 : ℝ) else 0) = 1 := by
      obtain ⟨hne,hm⟩ := mem_erase.mp hg
      have hn := N.inner_exits r (hi g (mem_filter.mp hm).2 hne)
      change (if decide ((exits (N.tail r) (N.tail r g)).card = 1) then (1 : ℝ) else 0) = _
      rw [hn]
      simp
    have hu : (if (order B A P x y).reserve e then (1 : ℝ) else 0) = reserved r f := by
      change (if decide ((exits (N.tail r) (N.tail r e)).card = 1) then (1 : ℝ) else 0) = _
      have h := reserve_eq B A P x y hv
      simp only [decide_eq_true_eq,r,h,reserved]
    rw [ite_eq_left hf,← add_sum_erase _ _ he',sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem he',Nat.cast_sub (card_pos.mpr ⟨e,he'⟩),Nat.cast_one,hu]
    exact add_comm _ _
  · have hz := (P.first_iff x y A f).mpr (B.omitted f hf)
    have he : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      exact hf ((mem_filter.mp he).2 ▸ N.runs e)
    unfold F at he
    rw [he,sum_empty,card_empty,ite_eq_right hf,reserved,hz,P.first_exits x y A]
    norm_num

def variations (K : Choices J z c S T) :
    Variations G t J φ (Meet S z) (Fork T c) where
  C x := (K.C x).toTurn
  D y := (K.D y).toTurn
  orient := order B A P
  common f := fixedCharge active φ f + (coefficient P f + bonus K f)
  rule x y f := by
    rw [count]
    have h := P.balance K x y A f
    linarith

end Gap.Adaptive.Network
