import Gap.SourceMobilePrice

/-! Install a safe split before processing its parent. With positive
support, saturation at the child of a binary split supplies an exit.
A second split can prescribe the marginal of a disjoint set. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts Circle.Stem
open scoped Classical
variable {X D Y F I : Type} [Fintype X] [DecidableEq X] [Fintype D] [Fintype I]
    {a b : D → X} {x : X} {Q : Demand D} {P : D → Bool} {T : Finset D}

theorem Program.free (hl : ∀ e, a e ≠ b e) (hb : noBridge a b)
    (f : ∀ (I : Type) [Fintype I] (w : I → ℝ) (C : I → D → Bool),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, Valid a b (C i)) →
      (∀ e, (∑ i, if C i e then w i else 0) = 2/3) → Q I w C) :
    Program a b x Q :=
  ⟨X,D,inferInstance,inferInstance,inferInstance,a,b,Function.Embedding.refl D,
    Function.Embedding.refl X,hl,hb,fun v _ => Station.refl _ _ v,
    fun _ h u => (h u).1,f⟩

theorem Program.before {S : Demand (Option D)}
    (h : Program (start x P a) (stop x P b) (some x) S)
    (f : ∀ (I : Type) [Fintype I] (w : I → ℝ) (C : I → Option D → Bool),
      (∑ i, w i) = 1 → (∀ i u, Even (chosen (start x P a) (stop x P b) (C i) u)) →
      (∀ e, (∑ i, if C i e then w i else 0) = 2/3) →
      S I w C → Q I w (fun i d => C i (some d))) : Program a b x Q := by
  obtain ⟨Y,F,fy,dy,ff,l,r,j,g,hl,hb,hs,he,hh⟩ := h
  let k : D ↪ Option D := ⟨some,Option.some_injective _⟩
  let m : X ↪ Option X := ⟨some,Option.some_injective _⟩
  refine ⟨Y,F,fy,dy,ff,l,r,k.trans j,m.trans g,hl,hb,?_,?_,?_⟩
  · intro v hv
    exact (Station.split a b P hv).trans (hs _ (by simpa using hv))
  · intro C hC
    exact project (C ∘ j) (he _ hC)
  intro I _ w C h₁ h₂ h₃ h₄
  exact f I w (fun i => C i ∘ j) h₂ (fun i => he _ (h₃ i)) (fun e => h₄ (j e)) (hh I w C h₁ h₂ h₃ h₄)

omit [Fintype X] in
lemma split_flag [DecidableEq D] (C : Option D → Bool)
    (h : Even (chosen (start x (fun e => decide (e ∈ T)) a)
      (stop x (fun e => decide (e ∈ T)) b) C none))
    (ht : T ⊆ inc a b x) : Missing.flag T (fun d => C (some d)) = C none := by
  have he : (inc a b x).filter (fun e => decide (e ∈ T)) = T := by
    ext e
    simp only [mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp fun hm => ht hm
  rw [chosen,child_count,← filter_filter,he,Nat.even_add] at h
  cases hc : C none <;> simp [Missing.flag,hc,← Nat.not_even_iff_odd] at h ⊢ <;> tauto

theorem Program.flag [DecidableEq D] (hl : ∀ e, a e ≠ b e) (hb : noBridge a b) (ht : T ⊆ inc a b x)
    :
    Program a b x (fun _ _ w C =>
      (∑ i, if Missing.flag T (C i) then w i else 0) = 2/3 ∨
      ∀ i, Missing.flag T (C i) = false) := by
  by_cases hs : Safe a b x (fun e => decide (e ∈ T))
  · let P (e : D) := decide (e ∈ T)
    apply Program.before (P:=P) (S:=fun _ _ _ _ => True)
      (Program.free (split_loopless x P hl) (split_bridgeless hl hb hs) (by intros; trivial))
    intro I _ w C _ he hm _
    left
    exact (sum_congr rfl (fun i _ => if_congr (by rw [split_flag (C i) (he i none) ht]) rfl rfl)).trans (hm none)
  apply Program.free hl hb
  intro I _ w C _ _ he _
  right
  intro i
  rw [Missing.flag,decide_eq_false_iff_not,Nat.not_odd_iff_even]
  exact no_split_even hl (fun v => (he i v).1) ht hs

omit [Fintype X] in
lemma split_hit {w : I → ℝ} {C : I → Option D → Bool}
    (h : ((inc a b x).filter fun e => P e).card = 2)
    (ht : ∑ i, w i = 1) (he : ∀ i u, Even (chosen (start x P a) (stop x P b) (C i) u))
    (hm : ∀ e, (∑ i, if C i e then w i else 0) = 2/3)
    (hw : ∀ i, 0 < w i) (i : I) :
    ∃ e ∈ inc a b x, P e = true ∧ C i (some e) = true := by
  have hl : Law (start x P a) (stop x P b) w C := ⟨fun i => (hw i).le,ht,he,hm⟩
  have hsat := hl.saturated i (hw i) none (by rw [child_deg,h])
  rw [child_count] at hsat
  have hpos : 0 < ((inc a b x).filter fun e => P e ∧ C i (some e)).card := by
    cases hb : C i none <;> simp [hb] at hsat <;> omega
  obtain ⟨e,he⟩ := card_pos.mp hpos
  exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩

variable [Fintype F] [DecidableEq Y] [DecidableEq D] {U : Finset D}
    {l r : F → Y} {y : Y} {j : D ↪ F}

omit [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq X] [DecidableEq Y] [Fintype X] in
theorem image_flag [DecidableEq F] (T : Finset D) (j : D ↪ F) (B : F → Bool) :
    Missing.flag (T.image j) B = Missing.flag T (B ∘ j) := by
  rw [Missing.flag,Missing.flag,filter_image,card_image_of_injective _ j.injective]
  rfl

omit [Fintype D] [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype F] in
theorem Station.safe [DecidableEq F] (h : Station a b x l r y j)
    (hs : Safe a b x (fun d => decide (d ∈ T))) :
    Safe l r y (fun f => decide (f ∈ T.image j)) := by
  obtain ⟨d,e,u,v,hd,he,hd',he',hr⟩ := hs
  obtain ⟨u,v,hd',he',hr⟩ := h.route _ _ _ _ hd' he' hr
  refine ⟨_,_,_,_,?_,?_,hd',he',hr⟩
  · exact decide_eq_true (mem_image_of_mem j (of_decide_eq_true hd))
  apply decide_eq_false
  intro hh
  obtain ⟨u,hu,he'⟩ := mem_image.mp hh
  exact of_decide_eq_false he (j.injective he' ▸ hu)

omit [Fintype X] [DecidableEq D] in
theorem Station.subset [DecidableEq F] (h : Station a b x l r y j)
    (ht : T ⊆ inc a b x) : T.image j ⊆ inc l r y := by
  intro f hf
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
  rw [inc,mem_filter,h.left,h.right]
  exact ⟨mem_univ _,(mem_filter.mp (ht hd)).2⟩

def Selection (T U : Finset D) : Demand D :=
  fun _ _ w C => (∀ i, ∃ d ∈ T, C i d = true) ∧
    ((∑ i, if Missing.flag U (C i) then w i else 0) = 2/3 ∨ ∀ i, Missing.flag U (C i) = false)

omit [Fintype X] in
theorem select_pair (ht : T ⊆ inc a b x) (h₂ : T.card = 2)
    (hs : Safe a b x (fun e => decide (e ∈ T))) (hu : U ⊆ inc a b x) (hd : Disjoint U T) :
    Mobile a b x (Assessed a b (Selection T U)) := by
  intro Y F fy dy ff l r y j hl hb h
  let P := fun e => decide (e ∈ T.image j)
  have h₁ : Safe l r y P := h.safe hs
  let k : D ↪ Option F := j.trans ⟨some,Option.some_injective _⟩
  have hh : U.image k ⊆ inc (start y P l) (stop y P r) (some y) := by
    intro e he
    obtain ⟨d,hd',rfl⟩ := mem_image.mp he
    have hm := (mem_filter.mp (hu hd')).2
    have hn : P (j d) = false := by
      apply decide_eq_false
      intro ht'
      obtain ⟨u,hu',he'⟩ := mem_image.mp ht'
      exact disjoint_left.mp hd hd' (j.injective he' ▸ hu')
    change some (j d) ∈ _
    rw [inc,mem_filter]
    simp [start,stop,move,hn,h.left,h.right,hm]
  have he : (inc l r y).filter (fun e => P e) = T.image j := by
    ext e
    simp only [P,mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp fun he => h.subset ht he
  apply Program.before (Program.flag (split_loopless _ _ hl)
    (split_bridgeless hl hb h₁) hh)
  intro I _ w C hw hv hm hf hp _
  refine ⟨?_,?_⟩
  · intro i
    obtain ⟨e,hi,he',hc⟩ := split_hit (P:=P) (by rw [he,card_image_of_injective _ j.injective,h₂])
      hw hv hm hp i
    obtain ⟨d,hd',rfl⟩ := mem_image.mp (of_decide_eq_true he')
    exact ⟨_,hd',hc⟩
  simp only [image_flag] at hf
  exact hf

end Gap.Source
