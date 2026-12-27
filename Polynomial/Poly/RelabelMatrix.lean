import Poly.AfterCover
import Poly.RelabelLift

/-! The remaining local pricing and expansion routines can take ordinary
binary graph input and the four cover fields. They need no global block
labels or edge numbers. Expansion may return a matrix on local labels. -/
namespace Poly.Block.Matrix
open GraphicTSP GraphicTSP.Input Turing.MultiTapeTM ComputableInPolyTime

abbrev Instance := GraphInput × Trim.Record
abbrev encInstance := encPair encGraphInput Trim.ERecord
abbrev Price := Instance → Charges.Input
abbrev Expand := Instance × List Bool → Trim.Rows

def pack (p : Data) : Instance := (relabel p.1,p.2)
def design (f : Price) : Design := fun p => f (pack p)
def draw (g : Expand) : Draw := fun p => globalWrite (p.1.1,g (pack p.1,p.2))

theorem pack_time : ComputableInPolyTime pack encData encInstance :=
  (relabel_time.comp (fst _ _)).prod (snd _ _)

theorem design_time {f : Price} (hf : ComputableInPolyTime f encInstance Charges.encIn) :
    ComputableInPolyTime (design f) encData Charges.encIn := hf.comp pack_time

theorem draw_time {g : Expand}
    (hg : ComputableInPolyTime g (encPair encInstance encBoolList) Trim.ER) :
    ComputableInPolyTime (draw g) (encPair encData encBoolList) (encList encUnary) :=
  globalWrite_time.comp ((fst encData encBoolList).fst'.prod
    (hg.comp ((pack_time.comp (fst _ _)).prod (snd _ _))))

def Valid (f : Price) (g : Expand) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, Gap.TwoConnected G → 4 ≤ n →
    ∀ C : Gap.Cover G, ∀ d, Trim.Recorded d C →
      let data := (graphInput G,d)
      let p := f data
      p.1.WF ∧ p.1.NoBridge ∧ (∀ v ∈ p.2.1, p.1.deg v = 3) ∧
      Charges.fits p.1 p.2.2 ∧
      (Charges.budget p.2.2 : ℝ) + 4 ≤ 4 * (n : ℝ) + 2 * C.defect ∧
      ∀ u : List Bool, p.1.EvenOn p.2.1 (p.1.bits u) →
        let t := tourMatrix n (g (data,u))
        Gap.Tour G t ∧ Gap.length t ≤ (Charges.actual p.2.2 u : ℝ)

theorem works {f : Price} {g : Expand} (h : Valid f g) :
    Works (design f) (draw g) := by
  intro n G b L H hs hn C d hd
  have he : pack ((H,b),d) = (graphInput L.labelled,d) :=
    Prod.ext L.relabel_eq rfl
  have hspec := h (L.two hs hn) hn C d hd
  rw [← he] at hspec
  obtain ⟨hw,hb,h3,hfits,hc,hg⟩ := hspec
  simp only [design,draw]
  refine ⟨hw,hb,h3,hfits,hc,?_⟩
  intro u hu
  obtain ⟨ht,hl⟩ := hg u hu
  obtain ⟨hr,heq⟩ := L.write_spec ht
  refine ⟨hr,?_⟩
  have hle := heq.le.trans hl
  exact_mod_cast hle

theorem reduce {f : Price} {g : Expand}
    (hf : ComputableInPolyTime f encInstance Charges.encIn)
    (hg : ComputableInPolyTime g (encPair encInstance encBoolList) Trim.ER)
    (hs : Valid f g) :
    Solves (tour (procedure (prepare (design f)) (recover (draw g)))) :=
  after_cover (design_time hf) (draw_time hg) (works hs)

end Poly.Block.Matrix
