import Poly.ProgramPrice

/-! # Nonaffine local decisions under one common law

Run the entire gate program on each row of the polynomial simultaneous
law, with auxiliary labels as input. This avoids any Cartesian product of
piece choices. An upper bound on the mean of parity-completion costs
suffices, including for prices obtained only after internal switches.
-/
namespace Poly.Program.Lists
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime GraphicTSP.MGraph
open Poly.Repair Poly.Block.Matrix Turing.MultiTapeTM ComputableInPolyTime
open Poly.Coupling Poly.Kernel Finset

abbrev Task := Outer.Input × Code
abbrev ET := encPair Outer.encInput ECode
abbrev Make := Instance → List Task
def rows (z : Task) := (Outer.joint z.1).cells.map fun a => applyCode (a.value,z.2)
def outputs (f : Make) : Generator := fun p => (f p).flatMap rows

theorem rows_time : ComputableInPolyTime rows ET encMasks := by
  have h := Machine.law_parts.comp (Outer.joint_time.comp (fst Outer.encInput ECode))
  have hp := fst ET (Machine.encCell EB)
  exact mapWithInput (f:=fun (z : Task) (i : Cell (List Bool)) =>
    applyCode (i.value,z.2)) h.snd' (code_time.comp ((Machine.value_time (snd _ _)).prod hp.snd'))

theorem rows_machine : RunsInPolyTime ET encMasks rows :=
  runsInPolyTime_of_computableInPolyTime rows_time

theorem output_time {f : Make} (hf : ComputableInPolyTime f encInstance (encList ET)) :
    ComputableInPolyTime (outputs f) encInstance encMasks :=
  flatMapWithInput hf (rows_time.comp (snd _ _))

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {C : Gap.Cover G} {z : Task}

def Rated (C : Gap.Cover G) (z : Task) : Prop :=
  let p := Outer.joint z.1
  (∀ i, 0 ≤ weight p i) ∧ (∑ i, weight p i) = 1 ∧
    ∃ q : Idx p → ℝ,
      (∀ i, Price G (applyCode ((p.cells.get i).value,z.2)) (q i)) ∧
      ∑ i, weight p i * (3*q i) ≤ 4 * ((n:ℝ)-1) + 2 * C.defect

theorem Rated.bounds (h : Rated C z) (hc : G.Connected) (hn : 2 ≤ n) :
    Bounds C (rows z) := by
  obtain ⟨hw,hs,q,hp,hb⟩ := h
  let p := Outer.joint z.1
  let U := 4 * ((n:ℝ)-1) + 2 * C.defect
  have ha : ∃ i, 3 * q i ≤ U := by
    by_contra! hbad
    have hh : ∃ i, 0 < weight p i := by
      by_contra! hneg
      have he : ∑ i, weight p i ≤ 0 := sum_nonpos (fun i _ => hneg i)
      exact (not_le_of_gt zero_lt_one) (hs ▸ he)
    obtain ⟨i,hi⟩ := hh
    have hlt : (∑ j, weight p j * U) < ∑ j, weight p j * (3*q j) :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hbad j).le (hw j))
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hbad i) hi⟩
    rw [← sum_mul,show ∑ i, weight p i = 1 from hs,one_mul] at hlt
    exact (not_lt_of_ge hb) hlt
  obtain ⟨i,hi⟩ := ha
  apply (hp i).bounds hc hn
  · exact List.mem_map.mpr ⟨_,p.cells.get_mem i,rfl⟩
  dsimp [U] at hi
  linarith

def Provides (k : ℕ) (f : Make) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ¬ Residual.Covered k G → PackingMasks.test (graphInput G) = false →
    let d := Trim.coverData (graphInput G)
    ∀ C : Gap.Cover G, Trim.Recorded d C → ∃ z ∈ f (graphInput G,d), Rated C z

theorem reduction {f : Make} (hf : ComputableInPolyTime f encInstance (encList ET))
    (h : Provides k f) : Solves (Residual.solve k (Residual.addRings (outputs f))) := by
  apply Result.complete (output_time hf)
  intro n G hg hn hu ht d C hd
  obtain ⟨z,hz,hr⟩ := h hg hn hu ht C hd
  exact Outer.Direct.more (hr.bounds (hg.connected (by simp;omega)) (by omega))
    fun _ hy => List.mem_flatMap.mpr ⟨_,hz,hy⟩

end Poly.Program.Lists
