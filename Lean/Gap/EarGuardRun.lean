import Gap.EarGuardStage

/-! # Simultaneous order, bypasses and forest records on the final graph -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {M : SimpleGraph V} {f : V → V} {Z : Rail L M}

def Logged (Z : Rail L M) (R : Rims L) (F : Finset E) (g : V → ℕ) (T : Finset V) :=
  ∀ x ∈ T, ∀ y, M.Adj x y → Recorded Z R F g x y

structure Protected (Z : Rail L M) (A : V → Prop) (R : Rims L) (T : Finset V)
    (old : Requests V E) (J : Finset E) : Prop where
  run : Run M A R T old J
  order : ∀ F, Prior L T F → J ⊆ F → ∀ init : V → ℕ,
    ∃ g : V → ℕ, (∀ i ∉ T, g i = init i) ∧ Ordered M A R F g T old J ∧ Logged Z R F g T

lemma Protected.next (hk : Private (graph L) Tᶜ K)
    (hs : Stage M A R K U B old new) (hP : Protects Z A R K T U B old new)
    (h : Protected Z A R (T \ U) new J) : Protected Z A R T old (B ∪ J) := by
  refine ⟨.next hk hs h.run,?_⟩
  intro F hp hsub init
  have hb := subset_union_left.trans hsub
  have hj := subset_union_right.trans hsub
  obtain ⟨g,hg⟩ := hP F J hp h.run hb hj
  let m := univ.sup init + 1
  let f (i) := if i ∈ U then m + g i else init i
  obtain ⟨r,hr,ht,hlog⟩ := h.order F (advance hp hk hs hb) hj f
  have hi (i) (h : i ∉ T) : r i = init i := by
    rw [hr _ (by simp [h])]
    exact ite_eq_right (mt (fun hm => hk.sub_compl (hs.sub hm)) h)
  have hu (i) (h : i ∈ U) : r i = m + g i := by
    rw [hr _ (by simp [h])]
    exact ite_eq_left h
  have prior (i) (h : i ∈ U) (j) (hj : j ∉ T) : r j < r i := by
    rw [hu _ h,hi _ hj]
    have hj' : init j ≤ univ.sup init := le_sup (s:=univ) (f:=init) (mem_univ j)
    unfold m
    omega
  obtain ⟨hs',hrec⟩ := hg r (fun i h j hj => by simp [hu i h,hu j hj]) prior
  refine ⟨r,hi,.next hk hs hs' prior (Run.disjoint hk hs h.run) ht,?_⟩
  intro x hx y he
  by_cases h₁ : x ∈ U
  · by_cases h₂ : y ∈ T \ U
    · exact (hlog y h₂ x he.symm).symm
    exact hrec x h₁ y (by simp only [mem_sdiff] at h₂;tauto) he
  exact hlog _ (mem_sdiff.mpr ⟨hx,h₁⟩) _ he

theorem guard_run (Z : Rail L M) (hm : M ≤ graph L) (ha : Forest.Acyclic M)
    (hA : ∀ i j, M.Adj i j → A i)
    (ht : Parents L M T) (hl : ∀ e, L.a e ≠ L.b e) (hr : Valid L T old)
    (hR : ∀ x ∈ T, Adequate (R x)) (hy : ∃ y, y ∉ T) (ho : Compatible R old) :
    ∃ F, Protected Z A R T old F := by
  induction T using Finset.strongInductionOn generalizing old with
  | _ T ih =>
    rcases eq_empty_or_nonempty T with h|⟨i,hi⟩
    · subst T
      exact ⟨_,.done _,fun _ _ _ init => ⟨init,fun _ _ => rfl,.done _,by simp [Logged]⟩⟩
    obtain ⟨K,hi',hk⟩ := component (A:=Tᶜ) (x:=i) (by simp [hi]) (graph L)
    obtain ⟨U,F,new,hs,ht',ho',hP⟩ := guard_stage Z hl hm ha hA hk (hr _ hk.sub_compl ⟨i,hi'⟩)
      (fun _ h => hR _ (hk.sub_compl h)) ht hy ho
    have hlt : T \ U ⊂ T := by
      obtain ⟨u,hu⟩ := hs.progress
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hk.sub_compl (hs.sub hu)))).2 hu⟩
    have hv : Valid L (T \ U) new := by
      intro H hh hn
      rcases hs.updates H with he|hh'
      · rw [← he]
        exact hr _ (hh.trans sdiff_subset) hn
      exact hh'.2
    obtain ⟨y,hy⟩ := hy
    obtain ⟨J,hJ⟩ := ih _ hlt ht' hv (fun _ h => hR _ (mem_sdiff.mp h).1) ⟨y,by simp [hy]⟩ ho'
    exact ⟨_,.next hk hs hP hJ⟩

end Gap.Ear.Layer
