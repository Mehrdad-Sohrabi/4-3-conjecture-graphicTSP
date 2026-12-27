import Poly.Program

/-! # Evaluate a priced plan without computing any connectivity witnesses

One auxiliary optimization and one circuit evaluation per offered plan.
Only one of the plans needs to be sound. No checks on the other plans
are required in the proof. -/
namespace Poly.Program
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime GraphicTSP.MGraph
open Poly.Repair Poly.Block.Matrix Turing.MultiTapeTM ComputableInPolyTime

abbrev Plan := Charges.Input × Code
abbrev EP := encPair Charges.encIn ECode
abbrev Builder := Instance → List Plan
def execute (p : Plan) := applyCode (Charges.select p.1,p.2)
def generate (b : Builder) : Generator := fun x => (b x).map execute

theorem execute_time : ComputableInPolyTime execute EP EB :=
  code_time.comp ((Charges.select_time.comp (fst _ _)).prod (snd _ _))

theorem generate_time {b : Builder} (ht : ComputableInPolyTime b encInstance (encList EP)) :
    ComputableInPolyTime (generate b) encInstance encMasks :=
  mapWithInput ht (execute_time.comp (snd _ _))

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {C : Gap.Cover G}
    {p : Plan} {ys : Masks} {F : List Bool}

/-- The predicted cost is checked using only odd edges and component counts. -/
def Price (G : SimpleGraph (Fin n)) (F : List Bool) (q : ℝ) : Prop :=
  let H := ofSimpleGraph G
  let Y := H.bits F
  H.IsEvenSet Y ∧ (H.size (H.ind Y) : ℝ) + 2 * H.numClasses Y ≤ q + 2

def Valid (C : Gap.Cover G) (p : Plan) : Prop :=
  let H := p.1.1
  let D := p.1.2.1
  let t := p.1.2.2
  H.WF ∧ H.NoBridge ∧ (∀ v ∈ D, H.deg v = 3) ∧ Charges.fits H t ∧
    (Charges.budget t : ℝ) + 4 ≤ 4 * (n:ℝ) + 2 * C.defect ∧
    ∀ x : List Bool, H.EvenOn D (H.bits x) →
      Price G (applyCode (x,p.2)) (Charges.actual t x)

theorem Valid.chosen (h : Valid C p) :
    ∃ q, Price G (execute p) q ∧ 3 * q + 4 ≤ 4 * (n:ℝ) + 2 * C.defect := by
  obtain ⟨hw,hb,hd,hf,hm,hp⟩ := h
  obtain ⟨he,hl⟩ := Charges.select_spec hw hb hd hf
  refine ⟨_,hp (Charges.select p.1) he,?_⟩
  have h₁ : 3 * (Charges.actual p.1.2.2 (Charges.select p.1) : ℝ) ≤
      (Charges.budget p.1.2.2 : ℝ) := by exact_mod_cast hl
  linarith

theorem Price.bounds {q : ℝ} (h : Price G F q) (hc : G.Connected) (hn : 2 ≤ n)
    (hm : F ∈ ys) (hq : 3 * q + 4 ≤ 4 * (n:ℝ) + 2 * C.defect) : Bounds C ys := by
  let H := ofSimpleGraph G
  let m := H.mult (H.tourOfCover F)
  have hw := wf_ofSimpleGraph G
  have hj := (isSimpleConn_ofSimpleGraph hn hc).2.1
  have ht : H.IsTour m := isTour_tourOfCover_of_even hw hj h.1
  have hs : Supports G ys (unpack G m) := by
    refine ⟨F,hm,?_⟩
    rw [PackingMasks.unpack_mult]
    exact (Coupling.Physical.keeps_bits H (true,F)).symm
  have hp : (H.size m : ℝ) ≤ q := by
    have ho : 1 ≤ H.card := by rw [card_ofSimpleGraph];omega
    have ha : H.size m + 2 = H.size (H.ind (H.bits F)) + 2 * H.numClasses (H.bits F) :=
      size_tourOfCover_add_two hw hj ho _
    have hb : (H.size m : ℝ) + 2 = (H.size (H.ind (H.bits F)) : ℝ) + 2 * H.numClasses (H.bits F) :=
      by exact_mod_cast ha
    exact le_of_add_le_add_right (hb.trans_le h.2)
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => unpack G m,by simp,by simp,
    fun _ => unpack_tour ht,fun _ => hs,?_⟩
  simp [unpack_cost]
  linarith

def Good (k : ℕ) (b : Builder) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ¬ Residual.Covered k G → PackingMasks.test (graphInput G) = false →
    let d := Trim.coverData (graphInput G)
    ∀ C : Gap.Cover G, Trim.Recorded d C → ∃ p ∈ b (graphInput G,d), Valid C p

theorem reduction {b : Builder} (ht : ComputableInPolyTime b encInstance (encList EP))
    (h : Good k b) : Solves (Residual.solve k (Residual.addRings (generate b))) := by
  apply Result.complete (generate_time ht)
  intro n G hg hn hu ht d C hd
  obtain ⟨p,hp,hv⟩ := h hg hn hu ht C hd
  obtain ⟨q,hq,hc⟩ := hv.chosen
  exact hq.bounds (hg.connected (by simp;omega)) (by omega)
    (List.mem_map.mpr ⟨_,hp,rfl⟩) hc

end Poly.Program
