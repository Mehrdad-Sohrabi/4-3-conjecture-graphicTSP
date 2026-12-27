import Poly.LoansDefs
namespace Poly.Layout.Physical.Loans
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open Poly.Weave Poly.Weave.Hybrid Poly.Kernel Poly.Coupling.Machine
open scoped Classical

theorem context_time : ComputableInPolyTime (fun z : Probe => context z.1 z.2) EPb EC := by
  have hj := (fst EQ EB).fst'.fst'
  exact (hostRows_time.comp hj.fst'.fst'.fst').prod (shared_time.comp (hj.prod (snd _ _)))

theorem menu_time : ComputableInPolyTime (fun z : Probe => menu z.1 z.2) EPb EOffer := by
  have hj := (fst EQ EB).fst'.fst'
  have hd := hj.fst'.fst'.snd'
  have hu := station_time.comp ((hj.fst'.fst'.prod hj.snd').prod (fst EQ EB).snd')
  exact offer_time.comp (((order' hd).prod context_time.snd').prod hu)

theorem usable_time : ComputableInPolyTime (fun z : Probe => usable z.1 z.2) EPb encBool := by
  have ht := context_time.prod menu_time.fst'
  exact anyWithInput (test:=fun z : Probe => valid (context z.1 z.2,(menu z.1 z.2).1))
    menu_time.snd' (valid_time.comp ((ht.comp (fst _ _)).prod (snd _ _)))

theorem amount_time : ComputableInPolyTime (fun z : Probe => amount z.1 z.2) EPb encNat := by
  have hd := (fst EQ EB).fst'.fst'.fst'.fst'.snd'
  have hb := best_time.comp (context_time.prod menu_time)
  have hh := unary_to_binary.comp (score_time (order' hd) hb)
  simp only [Function.comp_def] at hh
  unfold amount
  exact hh

theorem size_time : ComputableInPolyTime size EQ encNat := by
  have hd := (fst EA encUnary).fst'.fst'.fst'.snd'
  exact unary_to_binary.comp ((length_list encUnary).comp
    (row_time (fibers_time.comp hd) (snd _ _)))

theorem cells_eq (f : List Bool → ℕ) (l : Coupling.Rows (List Bool)) :
    Coupling.score f l = (l.map fun z => z.mass * f z.value).sum := by
  induction l <;> simp_all [Coupling.score]

theorem cheap_time : ComputableInPolyTime cheap EQ encBool := by
  have hl := law_parts.comp (fst EA encUnary).snd'
  have hk := (fst EQ (encCell EB)).prod (value_time (snd _ _))
  have hus := usable_time.comp hk
  have ham := amount_time.comp hk
  simp only [Function.comp_def] at hus ham
  have hv := allWithInput (test:=fun x : Question => fun z : Coupling.Cell (List Bool) =>
    usable x z.value) hl.snd' hus
  have hb := binary_sum.comp (mapWithInput
    (f:=fun x : Question => fun z : Coupling.Cell (List Bool) => z.mass * amount x z.value)
    hl.snd' (binary_mul' (mass_time (snd _ _)) ham))
  unfold cheap
  simp only [cells_eq]
  have hx := bool_and' hv (binary_le' (binary_add' (binary_mul' (const 3) hb)
    (binary_mul' (const 2) hl.fst')) (binary_mul' (binary_mul' (const 8) size_time) hl.fst'))
  simp only [Function.comp_def] at hx
  exact hx

end Poly.Layout.Physical.Loans
