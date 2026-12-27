import Gap.Lines

/-! # From a path and cycle packing to a tour

Every path pays at most two leaf charges. A cycle pays at most one, even
when the host only allows entering the cycle at an interior site. In
particular all paid cycles are covered without a loss in the bound.
-/
noncomputable section
open Finset
open scoped Classical
namespace Gap
open Slots
variable {V : Type} [Fintype V] [DecidableEq V] {F G : SimpleGraph V}

theorem TwoConnected.connected (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) :
    G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_⟩
  intro i j
  by_contra h
  have hne : i ≠ j := by rintro rfl; exact h (.refl _)
  obtain ⟨k,hki,hkj⟩ := third_vertex hn hne
  have step (u v : V) (hkv : k ≠ v)
      (huv : ¬ G.Reachable u v) (huk : ¬ G.Reachable u k) : False := by
    let S := univ.filter (G.Reachable u)
    obtain ⟨a,ha,b,hb,_,hab⟩ := hg k S (by simp [S,huk])
      ⟨u,mem_filter.mpr ⟨mem_univ _,.refl _⟩⟩ ⟨v,by simp [S,huv],hkv.symm⟩
    exact hb (mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ha).2).trans hab.reachable⟩)
  by_cases hik : G.Reachable i k
  · exact step j i hki (fun h' => h h'.symm) fun hjk => h (hik.trans hjk.symm)
  exact step i j hkj h hik

theorem lines_bound (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G)
    (hf : F ≤ G) (hd : DegreeTwo F) {w : V → ℕ} (hw : Lines.Charge F w) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ v, w v : ℕ) := by
  obtain ⟨r⟩ := (hg.connected hn).nonempty
  obtain ⟨T,_,hT⟩ := Lines.tree (hg.connected hn) hf hd hw r
  obtain ⟨t,ht,hcost⟩ := tree_bound hn hg T
  exact ⟨t,ht,by linarith [Nat.cast_le (α:=ℝ) |>.mpr hT]⟩

/-- Select at least one vertex per cycle component. Any union of components
is allowed in this condition. -/
def CycleHit (F : SimpleGraph V) (P : Finset V) : Prop :=
  ∀ S, S.Nonempty → ClosedUnits F S → ¬ Disjoint S P

theorem packing_bound (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G)
    (hf : F ≤ G) (hd : DegreeTwo F) {P : Finset V} (hp : CycleHit F P) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) +
      2 * ((P.card + ∑ v, (2 - (neigh F v).card) : ℕ) : ℝ) := by
  let w := fun v => (if v ∈ P then 1 else 0) + (2 - (neigh F v).card)
  have hw : Lines.Charge F w := by
    refine ⟨fun i => Nat.le_add_left _ _,?_⟩
    intro A hA hcl hdeg
    obtain ⟨v,hv,hp⟩ := not_disjoint_iff.mp (hp A hA fun i hi =>
      ⟨hdeg i hi,fun j hj => hcl _ hi _ (mem_neigh.mp hj)⟩)
    exact le_trans (show 1 ≤ w v by simp [w,hp])
      (single_le_sum (fun _ _ => Nat.zero_le _) hv)
  have he : ∑ v, w v = P.card + ∑ v, (2 - (neigh F v).card) := by
    simp [w,sum_add_distrib]
  rw [← he]
  exact lines_bound hn hg hf hd hw

namespace Cover
variable (C : Cover G)

def units : SimpleGraph V where
  Adj i j := j ∈ kept C.m i
  symm := ⟨fun _ _ => kept_symm.mp⟩
  loopless := ⟨fun i h => (mem_neigh.mp (C.full.subset i (mem_kept.mp h).1)).ne rfl⟩

theorem units_host : C.units ≤ G :=
  fun i _ h => C.host (mem_neigh.mp (C.full.subset i (mem_kept.mp h).1))

@[simp] theorem neighbors (i : V) : neigh C.units i = kept C.m i := by
  ext j
  exact mem_neigh

theorem units_small : DegreeTwo C.units := by
  intro i
  rw [C.neighbors]
  exact (C.full.kept_le i).trans (by unfold capacity; split <;> decide)

def Ringless : Prop := ∀ i, neigh C.F i = ∅

theorem no_removed (h : C.Ringless) : removed C.U C.F = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨u,⟨h₁,h₂⟩,_⟩ := (mem_filter.mp hi).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (neigh C.U u).card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((neigh C.U u).erase a).card by
    rw [card_erase_of_mem ha];omega)
  have hf := mem_neigh.mpr (h₂ _ ha _ (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm)
  rw [h a] at hf
  contradiction

theorem vacancies (h : C.Ringless) :
    C.P.card + ∑ v, (2 - (neigh C.units v).card) ≤ C.defect := by
  have hc (i : V) : capacity C.F i = 2 := by simp [capacity,h i]
  simp only [defect,C.no_removed h,compl_empty,hc,C.neighbors]
  omega

/-- A set with one representative on every unpaid full cycle suffices. -/
def HitsUnpaid (B : Finset V) : Prop :=
  ∀ S, S.Nonempty → Slots.Closed C.m S → Disjoint S C.P → ¬ Disjoint S B

theorem ringless_bound (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G)
    (h : C.Ringless) {B : Finset V} (hb : C.HitsUnpaid B) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (C.defect + (B.card : ℝ)) := by
  have hc : CycleHit C.units (C.P ∪ B) := by
    intro S hne hs hdis
    have hsub : Slots.Closed C.m S := fun i hi => by simpa using hs i hi
    exact hb _ hne hsub (hdis.mono_right subset_union_left) (hdis.mono_right subset_union_right)
  obtain ⟨t,ht,htc⟩ := packing_bound hn hg C.units_host C.units_small hc
  have hl : (C.P ∪ B).card + ∑ i, (2 - (neigh C.units i).card) ≤ C.defect + B.card := by
    have := C.vacancies h
    have := card_union_le C.P B
    omega
  refine ⟨t,ht,htc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))⟩
  exact_mod_cast hl

theorem paid_rounding (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G)
    (h : C.Ringless) (hp : ∀ S, S.Nonempty → Slots.Closed C.m S → ¬ Disjoint S C.P) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect := by
  have hh : C.HitsUnpaid ∅ := fun S hs hc h => (hp S hs hc h).elim
  simpa using C.ringless_bound hn hg h hh

def FewCycles := C.Ringless ∧ ∃ B : Finset V, B.card ≤ 2 ∧ C.HitsUnpaid B

theorem few_rounding (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G) (h : C.FewCycles) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) + 2 * C.defect := by
  obtain ⟨ho,B,hb,hh⟩ := h
  obtain ⟨t,ht,htc⟩ := C.ringless_bound hn hg ho hh
  exact ⟨t,ht,by linarith [show (B.card : ℝ) ≤ 2 by exact_mod_cast hb]⟩

end Cover
end Gap
