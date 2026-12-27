import Gap.JoinRelaySplit

/-! # Performing a mobile replacement after splitting two of the exits -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts Circle.Stem
open scoped Classical
variable {X D Y F : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {a b : D → X} {x : X} {l r : F → Y} {y : Y} {j : D ↪ F} {T : Finset D}

omit [Fintype X] in
lemma lift_parity {B : Option D → Bool} (ht : T ⊆ inc a b x)
    (hf : Missing.flag T (fun d => B (some d)) = B none)
    (he : ∀ i, Even (((inc a b i).filter fun e => B (some e)).card)) :
    ∀ i, Even (chosen (start x (picked T) a) (stop x (picked T) b) B i) := by
  have hh : (inc a b x).filter (fun e => picked T e) = T := by
    ext e
    simp only [mem_filter,picked,decide_eq_true_eq]
    exact and_iff_right_of_imp fun hm => ht hm
  have h₁ : Even (chosen (start x (picked T) a) (stop x (picked T) b) B none) := by
    rw [chosen,child_count,← filter_filter,hh,Nat.even_add]
    cases hc : B none <;> simp [Missing.flag,hc,← Nat.not_even_iff_odd] at hf ⊢ <;> tauto
  rintro (_|v)
  · exact h₁
  by_cases h : v = x
  · subst v
    rw [chosen,child_count,Nat.even_iff] at h₁
    rw [chosen,parent_count,Nat.even_iff]
    have hm := card_filter_add_card_filter_not (s:=(inc a b x).filter fun e => B (some e))
      (fun e => picked T e = true)
    rw [filter_filter,filter_filter] at hm
    have hh' : ((inc a b x).filter fun e => picked T e ∧ B (some e)).card +
        ((inc a b x).filter fun e => ¬ picked T e ∧ B (some e)).card =
        ((inc a b x).filter fun e => B (some e)).card := by
      simpa only [and_comm] using hm
    have := Nat.even_iff.mp (he x)
    omega
  rw [chosen,elsewhere B h]
  exact he v

def Grouped (a b : D → X) (x : X) (T : Finset D) (Q : Demand (Option D)) : Demand D :=
  fun I _ w B => ∃ C : I → Option D → Bool,
    (∀ i d, C i (some d) = B i d) ∧ (∀ i, ∃ d ∈ T, B i d = true) ∧
    Law (start x (picked T) a) (stop x (picked T) b) w C ∧ Q I w C

theorem Mobile.group_pair {Q : Demand (Option D)}
    (ha : ∀ e, a e ≠ b e) (ht : T ⊆ inc a b x) (h₂ : T.card = 2)
    (hs : Safe a b x (picked T))
    (hm : Mobile (start x (picked T) a) (stop x (picked T) b) (some x)
      (Assessed (start x (picked T) a) (stop x (picked T) b) Q)) :
    Mobile a b x (Assessed a b (Grouped a b x T Q)) := by
  intro Y F fy dy ff l r y j hl hb h
  let P := picked (T.image j)
  have h₁ : Safe l r y P := h.safe hs
  have he : (inc l r y).filter (fun e => P e) = T.image j := by
    ext e
    simp only [P,picked,mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp fun he => h.subset ht he
  apply Program.before (hm _ _ _ (keepStem j) (split_loopless y P hl)
    (split_bridgeless hl hb h₁) (h.lift_split ha hl T))
  intro I inst w C hw hv hh hQ hp hL
  let D' := fun i => C i ∘ keepStem j
  have hD : Law (start x (picked T) a) (stop x (picked T) b) w D' := by
    refine ⟨hL.pos,hw,?_,fun d => hh (keepStem j d)⟩
    intro i
    have h' := split_flag (C i) (hv i none) (h.subset ht)
    rw [image_flag] at h'
    exact lift_parity (B:=D' i) ht h' (hL.even i)
  refine ⟨D',fun _ _ => rfl,?_,hD,hQ hp hD⟩
  intro i
  obtain ⟨e,_,he',hc⟩ := split_hit (P:=P) (by rw [he,card_image_of_injective _ j.injective,h₂])
    hw hv hh hp i
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (of_decide_eq_true he')
  exact ⟨_,hd,hc⟩

end Gap.Source
