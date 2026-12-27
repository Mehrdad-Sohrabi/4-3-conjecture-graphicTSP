import Gap.Uncross

/-! # A laminar family of active equations

Take any maximal compatible set of useful oriented shores. If there
were a violated tight equation, choose a violated shore meeting as few
family members transversally as possible. Uncrossing reduces that count.
-/
noncomputable section
namespace Gap.Tight
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {x d : V → V → ℝ} {A B C : Finset V} {L : Finset (Finset V)} {r : V}

def Useful (x : V → V → ℝ) (r : V) (A : Finset V) : Prop :=
  r ∉ A ∧ cut x A = 2 ∧ ∃ d, Direction x d ∧ (∀ i, deg x i = 2 → deg d i = 0) ∧ cut d A ≠ 0

def Family (x : V → V → ℝ) (r : V) (L : Finset (Finset V)) : Prop :=
  (∀ A ∈ L, Useful x r A) ∧ ∀ A ∈ L, ∀ B ∈ L, ¬ Cross A B

def conflicts (L : Finset (Finset V)) (A : Finset V) := L.filter (Cross A)

omit [Fintype V] in
lemma cross_symm (h : Cross A B) : Cross B A := ⟨inter_comm A B ▸ h.1,h.2.2,h.2.1⟩

omit [Fintype V] in
lemma compatible (h : Cross A B) (ha : ¬ Cross A C) (hb : ¬ Cross B C) :
    ¬ Cross (A ∩ B) C ∧ ¬ Cross (A ∪ B) C := by
  simp only [Cross,Finset.Nonempty,Finset.subset_iff,mem_inter,mem_union] at *
  grind

theorem fewer (h : Family x r L) (hb : B ∈ L) (hc : Cross A B) :
    (conflicts L (A ∩ B)).card < (conflicts L A).card ∧
    (conflicts L (A ∪ B)).card < (conflicts L A).card := by
  have step (T : Finset V) (ht : ¬ Cross T B)
      (hf : ∀ D ∈ L, ¬ Cross A D → ¬ Cross T D) :
      (conflicts L T).card < (conflicts L A).card := by
    apply card_lt_card
    refine ⟨fun D hD => ?_,fun hs => ht (mem_filter.mp (hs (mem_filter.mpr ⟨hb,hc⟩))).2⟩
    obtain ⟨hd,he⟩ := mem_filter.mp hD
    exact mem_filter.mpr ⟨hd,by_contra fun ha => hf _ hd ha he⟩
  exact ⟨step _ (fun h' => h'.2.1 inter_subset_right) fun D hd ha =>
    (compatible hc ha (h.2 B hb D hd)).1,step _ (fun h' => h'.2.2 subset_union_right)
    fun D hd ha => (compatible hc ha (h.2 B hb D hd)).2⟩

theorem basis (hx : Feasible G x) (hc : Capped x) (he : Essential G x) (r : V) :
    ∃ L, Family x r L ∧ Determines x L := by
  obtain ⟨L,hL,hmax⟩ := Numbering.maximal_set (Family x r) ⟨∅,by simp [Family]⟩
  refine ⟨L,hL,?_⟩
  intro d hd hdeg hrow
  apply rigid hx hc he hd
  intro U hu
  by_contra hbad
  let Bad (A : Finset V) := r ∉ A ∧ cut x A = 2 ∧ cut d A ≠ 0
  have hN : (univ.filter Bad).Nonempty := by
    by_cases hr : r ∈ U
    · exact ⟨Uᶜ,mem_filter.mpr ⟨mem_univ _,by
        simp only [Bad,mem_compl,not_not,complement hx.symm,complement hd.1]
        exact ⟨hr,hu,hbad⟩⟩⟩
    exact ⟨U,mem_filter.mpr ⟨mem_univ _,hr,hu,hbad⟩⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image _ (fun T => (conflicts L T).card) hN
  obtain ⟨hr,ha,hda⟩ := (mem_filter.mp hA).2
  have good (B) (hb : B ∈ L) : ¬ Cross A B := by
    intro hcross
    obtain ⟨hb',he',_⟩ := hL.1 _ hb
    obtain ⟨hi,hun,hid⟩ := uncross hx hd hr hb' ha he' hcross
    obtain ⟨h₁,h₂⟩ := fewer hL hb hcross
    have hz : cut d (A ∩ B) = 0 := by
      by_contra hn
      exact h₁.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,by simp [hr],hi,hn⟩))
    have hz' : cut d (A ∪ B) = 0 := by
      by_contra hn
      exact h₂.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,by simp [hr,hb'],hun,hn⟩))
    rw [hrow _ hb,hz,hz',add_zero,zero_add] at hid
    exact hda hid
  have hnew : Family x r (insert A L) := by
    constructor
    · intro T ht
      rcases mem_insert.mp ht with rfl|hm
      · exact ⟨hr,ha,d,hd,hdeg,hda⟩
      · exact hL.1 _ hm
    · intro T ht W hw
      rcases mem_insert.mp ht with rfl|hm <;> rcases mem_insert.mp hw with rfl|hw'
      · exact fun h => h.2.1 Subset.rfl
      · exact good _ hw'
      · exact fun h => good _ hm (cross_symm h)
      · exact hL.2 _ hm _ hw'
  have hnot : A ∉ L := fun ha => hda (hrow _ ha)
  have hlt := hmax _ hnew
  rw [card_insert_of_notMem hnot] at hlt
  omega

end Gap.Tight
