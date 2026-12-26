import Gap.Circle

/-!
# Replacing one auxiliary vertex by an ordinary circle

Old edge labels are preserved. Each former incidence at v is assigned
to its own specified position. We leave the old v isolated, which has
no effect on the parity distribution. A cut which separates positions
has two circle edges. All other cuts project to old cuts.
-/

namespace Gap.Circle
open Labelled Finset
variable {q : ℕ} [NeZero q] {V E : Type} [DecidableEq V]

lemma crossing_pair (T : Finset (Fin q)) (ht : T.Nonempty) (hu : T ≠ univ) :
    ∃ i j, i ≠ j ∧ (i ∈ T ↔ finRotate q i ∉ T) ∧ (j ∈ T ↔ finRotate q j ∉ T) := by
  by_cases h0 : 0 ∈ T
  · obtain ⟨i,j,hij,hi,hi',hj,hj'⟩ := two_steps Tᶜ
      (by rw [← ne_empty_iff_nonempty]; simpa using hu) (by simpa using h0)
    simp only [mem_compl] at hi hi' hj hj'
    exact ⟨i,j,hij.ne,by tauto,by tauto⟩
  · obtain ⟨i,j,hij,hi,hi',hj,hj'⟩ := two_steps T ht h0
    exact ⟨i,j,hij.ne,by tauto,by tauto⟩

def attach (v : V) (port : E → Fin q) (a : E → V) (e : E) : V ⊕ Fin q :=
  if a e = v then .inr (port e) else .inl (a e)

def start (v : V) (port : E → Fin q) (a : E → V) : E ⊕ Fin q → V ⊕ Fin q :=
  Sum.elim (attach v port a) Sum.inr

def stop (v : V) (port : E → Fin q) (b : E → V) : E ⊕ Fin q → V ⊕ Fin q :=
  Sum.elim (attach v port b) (fun j => Sum.inr (finRotate q j))

variable {a b : E → V} (v : V) (port : E → Fin q)

omit [NeZero q] in
theorem replace_loopless (hq : 2 ≤ q) (h : ∀ e, a e ≠ b e) :
    ∀ e, start v port a e ≠ stop v port b e := by
  rintro (e|j)
  · have hh := h e
    simp only [start,stop,Sum.elim_inl,attach]
    split_ifs <;> grind
  · exact fun he => loopless hq j (Sum.inr.inj he)

theorem replace_bridgeless [Fintype V] (h : noBridge a b) :
    noBridge (start v port a) (stop v port b) := by
  intro S e he he'
  let T := univ.filter fun i : Fin q => (Sum.inr i : V ⊕ Fin q) ∈ S
  have hT (i : Fin q) : i ∈ T ↔ (Sum.inr i : V ⊕ Fin q) ∈ S := by simp [T]
  by_cases split : T.Nonempty ∧ T ≠ univ
  · obtain ⟨i,j,hij,hi,hj⟩ := crossing_pair T split.1 split.2
    simp only [hT] at hi hj
    by_cases hne : Sum.inr i ≠ e
    · exact ⟨.inr i,hne,hi⟩
    · exact ⟨.inr j,fun hje => hij (Sum.inr.inj ((not_not.mp hne).trans hje.symm)),hj⟩
  have same (i j : Fin q) :
      (Sum.inr i : V ⊕ Fin q) ∈ S ↔ (Sum.inr j : V ⊕ Fin q) ∈ S := by
    rw [← hT, ← hT]
    by_cases hu : T = univ
    · simp [hu]
    have ht : ¬ T.Nonempty := fun h => split ⟨h,hu⟩
    simp [not_nonempty_iff_eq_empty.mp ht]
  let R := univ.filter fun i : V =>
    (if i = v then Sum.inr (0:Fin q) else Sum.inl i) ∈ S
  have old (f : E → V) (d : E) : attach v port f d ∈ S ↔ f d ∈ R := by
    simp only [R,mem_filter,mem_univ,true_and,attach]
    split
    · exact same _ _
    · rfl
  rcases e with e|j
  · obtain ⟨d,hne,hd⟩ := h R e ((old a e).mp he)
      (fun h => he' ((old b e).mpr h))
    refine ⟨.inl d,fun h => hne (Sum.inl.inj h),?_⟩
    change attach v port a d ∈ S ↔ attach v port b d ∉ S
    rwa [old,old]
  · exact (he' ((same j (finRotate q j)).mp he)).elim

variable [Fintype E]

/-- Selected incidences of the old edges ending at a physical site. -/
def external (a b : E → V) (B : E ⊕ Fin q → Bool) (i : Fin q) : ℕ :=
  ((inc a b v).filter fun e => port e = i ∧ B (.inl e)).card

omit [NeZero q] in
theorem parity_from_aux (B : E ⊕ Fin q → Bool) (m : Fin q → ℕ)
    (heven : ∀ u, Even (((inc (start v port a) (stop v port b) u).filter fun e => B e).card))
    (hm : Matches (fun i => B (.inr i)) m) (i : Fin q) :
    Even (deg (physical m) i + external v port a b B i) := by
  have he : ((inc (start v port a) (stop v port b) (.inr i)).filter fun e => B e).card =
      external v port a b B i + ((inc id (finRotate q) i).filter fun j => B (.inr j)).card := by
    simp only [external,inc,card_filter,sum_filter,Fintype.sum_sum_type]
    congr 1
    · refine sum_congr rfl fun e _ => ?_
      simp only [start,stop,attach,Sum.elim_inl]
      split_ifs <;> grind
    · refine sum_congr rfl fun e _ => ?_
      simp only [start,stop,id_eq,Sum.elim_inr,Sum.inr.injEq]
  have ho := heven (.inr i)
  rw [he,add_comm,Nat.even_iff,Nat.add_mod] at ho
  rw [Nat.even_iff,Nat.add_mod,hm i]
  exact ho


omit [NeZero q] in
theorem other_vertex (B : E ⊕ Fin q → Bool) {u : V} (hu : u ≠ v) :
    ((inc (start v port a) (stop v port b) (.inl u)).filter fun e => B e).card =
      ((inc a b u).filter fun e => B (.inl e)).card := by
  simp only [inc,card_filter,sum_filter,Fintype.sum_sum_type]
  have hzero (j : Fin q) : (if start v port a (.inr j) = Sum.inl u ∨
      stop v port b (.inr j) = Sum.inl u then
      if B (.inr j) then 1 else (0:ℕ) else 0) = 0 := by simp [start,stop]
  simp only [hzero,sum_const_zero,add_zero]
  refine sum_congr rfl fun e _ => ?_
  simp only [start,stop,attach,Sum.elim_inl]
  split_ifs <;> grind

omit [NeZero q] in
theorem parity_projection [Fintype V] (hloop : ∀ e, a e ≠ b e)
    (B : E ⊕ Fin q → Bool)
    (heven : ∀ u, Even (((inc (start v port a) (stop v port b) u).filter fun e => B e).card)) :
    ∀ u, Even (((inc a b u).filter fun e => B (.inl e)).card) := by
  let d := fun u => ((inc a b u).filter fun e => B (.inl e)).card
  have hout (u : V) (hu : u ≠ v) : Even (d u) := by
    unfold d
    rw [← other_vertex v port B hu]
    exact heven _
  have hsum : Even (∑ u, d u) := by
    simp only [d,inc,card_filter,sum_filter]
    rw [sum_comm]
    apply even_sum
    intro e _
    let t : ℕ := if B (.inl e) then 1 else 0
    refine ⟨t,?_⟩
    rw [← sum_filter]
    have hf : univ.filter (fun u => a e = u ∨ b e = u) = {a e,b e} := by
      ext i
      simp [eq_comm]
    rw [hf,sum_insert (by simpa using hloop e),sum_singleton]
  rw [← sum_erase_add _ _ (mem_univ v)] at hsum
  intro u
  by_cases h : u = v
  · subst u
    exact (Nat.even_add.mp hsum).mp (even_sum _ (fun j hj => hout j (mem_erase.mp hj).1))
  exact hout u h

/-- Applying the BSS parity theorem to the expanded graph gives a joint
law on all old edge bits and the new circle bits. The original incidence
parities are preserved and the realization has the required mean price. -/
theorem network [Fintype V] (hq : 4 ≤ q) (hloop : ∀ e, a e ≠ b e) (h : noBridge a b) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → E ⊕ Fin q → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ e, (∑ i, if B i e then p i else 0) = 2 / 3) ∧
      (∀ i u, Even (((inc a b u).filter fun e => B i (.inl e)).card)) ∧
      (∀ i, Connected (ordinary (fun j => B i (.inr j))) ∧
        ∀ j, Even (deg (physical (ordinary (fun k => B i (.inr k)))) j +
          external v port a b (B i) j)) ∧
      (∑ i, p i * length (physical (ordinary (fun j => B i (.inr j))))) ≤ 4*((q:ℝ)-1)/3 := by
  obtain ⟨I,inst,p,B,hp,hs,hc,hm⟩ := parity (start v port a) (stop v port b)
    (replace_loopless v port (by omega) hloop) (replace_bridgeless v port h)
  obtain ⟨ho,hprice⟩ := ordinary_law (B:=fun i j => B i (.inr j)) hq hp hs (fun j => hm (.inr j))
  exact ⟨I,inst,p,B,hp,hs,hm,
    fun i => parity_projection v port hloop _ (fun u => (hc i u).1),
    fun i => ⟨(ho i).1,parity_from_aux v port _ _ (fun u => (hc i u).1) (ho i).2⟩,hprice⟩

end Gap.Circle
