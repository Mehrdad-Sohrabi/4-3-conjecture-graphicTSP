import Gap.JoinCollapse

/-! # Stem rules only need parity and saturation at the two local copies -/
namespace Gap.Missing
open Finset Labelled Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (P : V → Finset E) (a b : E → V)

def AtSite (C : Label P → Bool) (v : V) : Prop :=
  ∀ i, Even (Source.chosen (tail P a) (head P b) C (v,i)) ∧
    ((inc (tail P a) (head P b) (v,i)).card = 3 →
      Source.chosen (tail P a) (head P b) C (v,i) = 2)

theorem project_at (hl : ∀ e, a e ≠ b e) (C : Label P → Bool) (v : V) (hc : AtSite P a b C v) :
    Even ((inc a b v).filter fun e => C (.inl e)).card := by
  let N (u : V × Bool) (e : Label P) := if tail P a e = u ∨ head P b e = u then
    (if C e then 1 else 0 : ℕ) else 0
  have he (i : Bool) : Even (∑ e, N (v,i) e) := by
    simpa only [N,inc,card_filter,sum_filter,Source.chosen] using (hc i).1
  have h := (he false).add (he true)
  rw [← sum_add_distrib,Fintype.sum_sum_type] at h
  have hs : Even (∑ w : Site P, (N (v,false) (.inr w) + N (v,true) (.inr w))) := by
    apply even_sum
    intro w _
    simp [N,tail,head]
  have ht := (Nat.even_add.mp h).mpr hs
  rw [inc,card_filter,sum_filter]
  convert ht using 1
  apply sum_congr rfl
  intro e _
  specialize hl e
  simp only [N,tail,head,Sum.elim_inl,pin,Prod.mk.injEq]
  split_ifs <;> grind

theorem selected_at (h : Bundle P a b) (C : Label P → Bool) 
    (v : V) (hc : AtSite P a b C v) (hv : (P v).Nonempty) (hsize : (P v).card = 2) :
    ∃ e ∈ P v, C (.inl e) = true := by
  let w : Site P := ⟨v,hv⟩
  have hcub : inc (tail P a) (head P b) (v,true) =
      insert (.inr w) ((P v).image Sum.inl) := by
    ext d
    cases d with
    | inl e =>
      have hin : e ∈ P v → a e = v ∨ b e = v := fun he => (mem_filter.mp ((h v hv).1 he)).2
      simp [inc,tail,head,pin]
      grind
    | inr u =>
      rw [inc,mem_filter]
      simp [tail,head,w,Subtype.ext_iff]
  have h3 : (inc (tail P a) (head P b) (v,true)).card = 3 := by
    rw [hcub,card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inl_injective,
      hsize]
  have h2 := (hc true).2 h3
  unfold Source.chosen at h2
  by_contra! hno
  have hsub : (inc (tail P a) (head P b) (v,true)).filter (fun e => C e) ⊆
      {Sum.inr w} := by
    intro d hd
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    rw [hcub] at hd
    rcases mem_insert.mp hd with rfl|hd
    · exact mem_singleton_self _
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    simp [hno e he] at hd'
  have := card_le_card hsub
  rw [h2,card_singleton] at this
  omega

lemma flag_at (h : Bundle P a b) (C : Label P → Bool) 
    (v : V) (hc : AtSite P a b C v) (hv : (P v).Nonempty) :
    flag (P v) (fun e => C (.inl e)) = C (.inr ⟨v,hv⟩) := by
  let w : Site P := ⟨v,hv⟩
  have hcub : inc (tail P a) (head P b) (v,true) =
      insert (.inr w) ((P v).image Sum.inl) := by
    ext d
    cases d with
    | inl e =>
      have hin : e ∈ P v → a e = v ∨ b e = v := fun he => (mem_filter.mp ((h v hv).1 he)).2
      simp [inc,tail,head,pin]
      grind
    | inr u =>
      rw [inc,mem_filter]
      simp [tail,head,w,Subtype.ext_iff]
  have he := (hc true).1
  unfold Source.chosen at he
  rw [hcub,card_filter,sum_insert (by simp),sum_image Sum.inl_injective.injOn,
    ← card_filter,Nat.even_add] at he
  unfold flag
  apply Bool.eq_iff_iff.mpr
  change _ ↔ C (.inr w) = true
  rw [decide_eq_true_eq,← Nat.not_even_iff_odd,← he]
  cases C (.inr w) <;> decide

end
end Gap.Missing
