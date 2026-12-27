import Gap.Circle
import Poly.PruneTime

/-! # Linear order as a deterministic tie breaker on ordinary cycles -/
namespace Poly.Circle
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap.Circle Finset

def holes (x : List Bool) : List ℕ :=
  (List.range x.length).filter fun i => !getDB x i

def ids (x : List Bool) : List ℕ :=
  if (holes x).length + (holes x).length ≤ x.length then holes x else
    (List.range x.length).filter fun i => getDB x i

def realize (x : List Bool) :=
  (List.range x.length).map fun i =>
    if (ids x).contains i then if i == (ids x).headD 0 then (0 : ℕ) else 2 else 1

@[fun_prop] theorem holes_time {α : Type} {e : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f e encBoolList) :
    ComputableInPolyTime (fun a => holes (f a)) e (encList encUnary) := by
  unfold holes
  polytime

@[fun_prop] theorem ids_time {α : Type} {e : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f e encBoolList) :
    ComputableInPolyTime (fun a => ids (f a)) e (encList encUnary) := by
  unfold ids
  polytime

theorem realize_time : ComputableInPolyTime realize encBoolList (encList encUnary) := by
  unfold realize
  polytime

theorem realize_machine : RunsInPolyTime encBoolList (encList encUnary) realize :=
  runsInPolyTime_of_computableInPolyTime realize_time

variable {q : ℕ} (B : Fin q → Bool)

theorem holes_eq : (holes (List.ofFn B)).toFinset = (zeros B).image Fin.val := by
  ext i
  simp only [holes,List.mem_toFinset,List.mem_filter,List.mem_range,List.length_ofFn,mem_image]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨⟨i,hi⟩,?_,rfl⟩
    simpa [zeros,getDB,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show i < (List.ofFn B).length by simpa)] using h
  · rintro ⟨j,h,rfl⟩
    refine ⟨j.isLt,?_⟩
    simpa [zeros,getDB,List.getD_eq_getElem?_getD] using h

theorem holes_length : (holes (List.ofFn B)).length = (zeros B).card := by
  have hn : (holes (List.ofFn B)).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hn,holes_eq,Finset.card_image_of_injective _ Fin.val_injective]


theorem in_ids (e : Fin q) :
    e.val ∈ ids (List.ofFn B) ↔ e ∈ select B := by
  unfold ids select
  rw [holes_length,List.length_ofFn,← two_mul]
  split
  · rw [← List.mem_toFinset,holes_eq]; simp [Fin.val_injective.eq_iff]
  · simp [getDB,List.getD_eq_getElem?_getD,zeros]

def excluded (x : List Bool) {k : ℕ} (A : Finset (Fin k)) :=
  A.filter (fun e => e.val = (ids x).headD 0)

noncomputable def omitSet (B : Fin q → Bool) := excluded (List.ofFn B) (select B)

theorem omit_sub : omitSet B ⊆ select B := filter_subset _ _

theorem omit_le : (omitSet B).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  exact Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem omit_card : (omitSet B).card = (takeOne (select B)).card := by
  rw [takeOne_card]
  split
  · rename_i h
    apply le_antisymm (omit_le B)
    obtain ⟨i,hi⟩ := h
    have hids := (in_ids B i).mpr hi
    have hh : (ids (List.ofFn B)).headD 0 ∈ ids (List.ofFn B) := by
      cases he : ids (List.ofFn B) with
      | nil => simp [he] at hids
      | cons j js => simp
    have ht (j : ℕ) (hj : j ∈ ids (List.ofFn B)) : j < q := by
      unfold ids holes at hj
      split at hj <;> simpa using List.mem_range.mp (List.mem_filter.mp hj).1
    let f : Fin q := ⟨_,ht _ hh⟩
    exact card_pos.mpr ⟨f,mem_filter.mpr ⟨(in_ids B f).mp hh,rfl⟩⟩
  · rename_i h
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp fun hn => h (hn.mono (omit_sub B)))

def mult (x : List Bool) (e : Fin q) : ℕ := (realize x).getD e.val 0

theorem mult_eq : mult (q:=q) (List.ofFn B) = use (select B) (omitSet B) := by
  funext i
  have hi : i.val < (realize (List.ofFn B)).length := by simp [realize]
  unfold mult
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp [realize,in_ids,use,omitSet,excluded]
  split_ifs <;> grind

theorem correct (hq : 4 ≤ q) :
    let m := mult (q:=q) (List.ofFn B)
    Connected m ∧ Matches B m ∧
      Gap.length (physical m) ≤ q + (1 - 4 / (q:ℝ)) * (zeros B).card := by
  rw [mult_eq]
  let _ : NeZero q := ⟨by omega⟩
  refine ⟨?_,?_,?_⟩
  · apply connected_one
    intro i j
    simp only [use_zero (omit_sub B)]
    exact fun hi hj => card_le_one.mp (omit_le B) i hi j hj
  · apply use_matches (by omega)
    unfold select
    split <;> tauto
  have h := Gap.Circle.affine hq B
  rw [ordinary,use_length (takeOne_sub _)] at h
  rwa [use_length (omit_sub B),omit_card]

end Poly.Circle
