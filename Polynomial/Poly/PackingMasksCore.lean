import Poly.LayoutMembers
import Poly.ParityCriterion

/-! # All fractional circuits and all closed components of retained unit edges

The retained unit graph has maximum degree two. Its non-bridge edges
therefore form precisely its cycle components. They are vertex-disjoint
from the fractional circuits, whose vertices have only one unit slot.
-/

namespace Poly.PackingMasks
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Gap Gap.Slots Gap.Contraction Finset
open Poly.Trim Poly.Layout Poly.Block.Matrix Poly.Repair
open Turing.MultiTapeTM ComputableInPolyTime

def retained (d : Record) : Rows :=
  (List.range (order d)).map fun i => row d.2.2.1 i

def selected (d : Record) : Rows :=
  let A := unbridged (retained d)
  (List.range (order d)).map fun i => row d.1.1.1.2 i ++ row A i

def mask (H : MGraph) (d : Record) : List Bool :=
  H.edges.map fun e => (row (selected d) e.1).contains e.2

def generator : Generator := fun p => [mask (mgraphOfInput p.1) p.2]

def candidate (p : Instance) :=
  let H := mgraphOfInput p.1
  H.tourOfCover (mask H p.2)

theorem retained_time : ComputableInPolyTime retained ERecord ER := by
  unfold retained order ERecord EO EI EP EInfo ER EL
  polytime

theorem selected_time : ComputableInPolyTime selected ERecord ER := by
  have hh : ComputableInPolyTime (fun p : Record × Rows =>
      (List.range (order p.1)).map fun i => row p.1.1.1.1.2 i ++ row p.2 i)
      (encPair ERecord ER) ER := by
    unfold order ERecord EO EI EP EInfo ER EL
    polytime
  exact hh.comp (id'.prod (unbridged_time.comp retained_time))

theorem mask_time : ComputableInPolyTime (fun p : MGraph × Record => mask p.1 p.2)
    (encPair encMGraph ERecord) (encList encBool) := by
  have hh : ComputableInPolyTime (fun p : MGraph × Rows =>
      p.1.edges.map fun e => (row p.2 e.1).contains e.2)
      (encPair encMGraph ER) (encList encBool) := by
    unfold ER EL
    polytime
  exact hh.comp ((fst _ _).prod (selected_time.comp (snd _ _)))

theorem generator_time : ComputableInPolyTime generator encInstance encMasks :=
  cons' (mask_time.comp ((mgraphOfInput_polytime.comp (fst _ _)).prod (snd _ _))) (const [])

theorem candidate_time : ComputableInPolyTime candidate encInstance (encList encUnary) := by
  have hg := mgraphOfInput_polytime.comp (fst encGraphInput ERecord)
  exact tourOfCover_polytime.comp (hg.prod (mask_time.comp (hg.prod (snd _ _))))

theorem machine : RunsInPolyTime encInstance encMasks generator :=
  runsInPolyTime_of_computableInPolyTime generator_time

theorem candidate_machine : RunsInPolyTime encInstance (encList encUnary) candidate :=
  runsInPolyTime_of_computableInPolyTime candidate_time

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

noncomputable def rings (C : Cover G) := C.F ⊔ Contraction.core C.units

theorem retained_codes (h : Recorded d C) : Codes (retained d) C.units := by
  rw [retained,order_eq h]
  refine ⟨by simp,?_⟩
  intro i j
  rw [row_range]
  change j.val ∈ row d.2.2.1 i.val ↔ j ∈ kept C.m i
  rw [← h.2.2.1,mem_marks]

theorem unit_codes (h : Recorded d C) :
    Codes (unbridged (retained d)) (Contraction.core C.units) := by
  have ha := retained_codes h
  unfold unbridged
  dsimp only
  rw [ha.1]
  refine ⟨by simp,?_⟩
  intro i j
  simp only [row_range,List.mem_filter,List.mem_range,Fin.isLt,true_and,Bool.and_eq_true,
    List.contains_iff_mem,ha.2,reach_iff (omit_codes ha i j),Contraction.internal]
  exact and_congr_right fun he => nonbridge i j he

theorem selected_codes (h : Recorded d C) : Codes (selected d) (rings C) := by
  simp only [selected,order_eq h]
  refine ⟨by simp,?_⟩
  intro i j
  rw [row_range,List.mem_append,(unit_codes h).2,h.1.2.1.2]
  rfl

theorem rings_host (C : Cover G) : rings C ≤ G :=
  sup_le C.rings.host (fun _ _ he => C.units_host he.1)

theorem degrees (C : Cover G) (i : Fin n) :
    (neigh (rings C) i).card = 0 ∨ (neigh (rings C) i).card = 2 := by
  have hu : neigh (Contraction.core C.units) i ⊆ neigh C.units i :=
    fun _ he => mem_neigh.mpr (mem_neigh.mp he).1
  by_cases h : (neigh (Contraction.core C.units) i).Nonempty
  · have hn : ¬ Plain (part C.units i) := by
      obtain ⟨j,hj⟩ := h
      exact fun hp => (plain_iff _ _).mp hp j (mem_neigh.mp hj)
    have hd := Contraction.degree hn
    have hi : ¬ C.Corner i := by
      intro hc
      have hh := C.full.kept_le i
      rw [C.cap_corner hc] at hh
      have ht := hd.trans (card_le_card hu)
      rw [C.neighbors] at ht
      omega
    have he : neigh (rings C) i = neigh (Contraction.core C.units) i := by
      ext j
      rw [mem_neigh,mem_neigh]
      exact or_iff_right (fun hj : C.F.Adj i j => hi ⟨j,mem_neigh.mpr hj⟩)
    rw [he]
    exact .inr (le_antisymm ((card_le_card hu).trans (C.units_small i)) hd)
  have he : neigh (rings C) i = neigh C.F i := by
    ext j
    rw [mem_neigh,mem_neigh]
    exact or_iff_left (fun hj : (Contraction.core C.units).Adj i j => h ⟨j,mem_neigh.mpr hj⟩)
  rw [he]
  exact C.rings.degrees i

end Poly.PackingMasks
