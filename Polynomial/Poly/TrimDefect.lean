import Poly.TrimInspect
import Poly.TrimSolve

/-! Compute the exact defect from the printed lists. The output includes
the exceptional centers, removed vertices, and retained unit incidences. -/
namespace Poly.Trim
open Gap Gap.Slots Finset GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Info := Rows × List ℕ × List ℕ
abbrev Record := Output × ℕ × Info
abbrev ERecord := encPair EO (encPair encUnary EInfo)

def count (n : ℕ) (p : List ℕ) := ((List.range n).filter fun i => p.contains i).length

def vacancy (n : ℕ) (F : Rows) (q : Info) (i : ℕ) :=
  if q.2.2.contains i then 0 else
    (if (neighbors (List.range n) F i).isEmpty then 2 else 1) -
      (neighbors (List.range n) q.1 i).length

def charge (p : Output) (q : Info) : ℕ :=
  let n := p.1.1.1.length
  count n p.1.2 + (count n q.2.1 + ((List.range n).flatMap
    (fun i => List.range (vacancy n p.1.1.2 q i))).length)

def annotate (p : Output) : Record := (p,charge p (inspect p),inspect p)
def coverData (g : GraphInput) := annotate (solve g)

theorem charge_time : ComputableInPolyTime (fun x : Output × Info => charge x.1 x.2)
    (encPair EO EInfo) encUnary := by
  unfold charge count vacancy EO EI EP EInfo ER EL
  dsimp only
  fun_prop

theorem annotate_time : ComputableInPolyTime annotate EO ERecord :=
  id'.prod ((charge_time.comp (id'.prod inspect_time)).prod inspect_time)

theorem data_time : ComputableInPolyTime coverData encGraphInput ERecord :=
  annotate_time.comp solve_time

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {p : Output}

theorem count_eq (n : ℕ) (l : List ℕ) : count n l = (elems n l).card := by
  let t := (List.range n).filter fun i => l.contains i
  have ht : Valid n t := (valid_range n).sub List.filter_sublist
  have he : elems n t = elems n l := by ext i; simp [t]
  exact ht.card.symm.trans (congrArg Finset.card he)

def Recorded (d : Record) (C : Cover G) : Prop :=
  Encodes d.1 C ∧ d.2.1 = C.defect ∧ marks n d.2.2.1 = kept C.m ∧
    elems n d.2.2.2.1 = centers C.U C.F ∧ elems n d.2.2.2.2 = removed C.U C.F

theorem vacancies (h : Encodes p C) (i : Fin n) :
    vacancy n p.1.1.2 (inspect p) i.val =
    if i ∈ (removed C.U C.F)ᶜ then capacity C.F i - (kept C.m i).card else 0 := by
  obtain ⟨hu,hf,hp,hm⟩ := h
  have h1 : (neighbors (List.range n) p.1.1.2 i.val).isEmpty = true ↔
      ¬(neigh C.F i).Nonempty := by
    rw [List.isEmpty_iff_length_eq_zero,neighbors_card,hf.eq,card_eq_zero,not_nonempty_iff_eq_empty]
  have hr : (inspect p).2.2.contains i.val = true ↔ i ∈ removed C.U C.F := by
    rw [← lost_eq hu hf,mem_elems,List.contains_iff_mem]; rfl
  have hk : (neighbors (List.range n) (inspect p).1 i.val).length = (kept C.m i).card := by
    simp only [neighbors_card,inspect,hu.1,retained_eq,hm]
  simp only [vacancy,hr,hk,h1,mem_compl,capacity]
  split_ifs <;> simp_all

theorem charge_eq (h : Encodes p C) : charge p (inspect p) = C.defect := by
  let f := vacancy n p.1.1.2 (inspect p)
  have hs : ((List.range n).flatMap fun i => List.range (f i)).length =
      ∑ i : Fin n, f i.val := by
    simp only [List.length_flatMap,List.length_range]
    change (Face.Raw.each n f).sum = _
    rw [Face.Raw.fin_each,Face.Raw.enum,List.sum_ofFn]
    rfl
  have he : elems n (inspect p).2.1 = centers C.U C.F := exc_eq h.1 h.2.1
  unfold charge
  dsimp only
  rw [h.1.1,count_eq,count_eq,he,← h.2.2.1,hs]
  simp only [f,vacancies h,← sum_filter,filter_mem_eq_inter,univ_inter,Cover.defect]

theorem annotate_spec (h : Encodes p C) : Recorded (annotate p) C := by
  refine ⟨h,charge_eq h,?_,exc_eq h.1 h.2.1,lost_eq h.1 h.2.1⟩
  simp only [annotate,inspect,h.1.1,retained_eq,h.2.2.2]

theorem data_machine :
    RunsInPolyTime encGraphInput ERecord coverData ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
      ∃ C : Cover G, Recorded (coverData (graphInput G)) C ∧
        (C.defect : ℝ) ≤ 2 * (LP G - n) := by
  refine ⟨runsInPolyTime_of_computableInPolyTime data_time,?_⟩
  intro n G hg hn
  obtain ⟨C,hc,he⟩ := solve_spec hg hn
  exact ⟨C,annotate_spec hc,he⟩

end Poly.Trim
