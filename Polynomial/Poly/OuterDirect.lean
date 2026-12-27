import Poly.OuterDirectTotal
import Poly.OuterDirectMask

/-! # From a computed list of wiring descriptions to a Turing tour solver

Only one of the proposed descriptions needs a valid certificate. The
solver inspects the masks from all proposals and finds the cheapest
connected completion. Probabilities and local witnesses are used only
in the proof.
-/

namespace Poly.Outer.Direct
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Block Poly.Block.Matrix Poly.Kernel Poly.Repair
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {z : Outer.Input}

theorem Certificate.bounds (h : Certificate C z) : Bounds C (build (ofSimpleGraph G) z) := by
  obtain ⟨X,d,P,v,roots,price,hd,hq,hb,hr,hlocal,hcost⟩ := h
  have hu := hq.bundle (fun e => (X.physical e).ne) hb X.expanded
  have ho (k : C.Piece) (i : Fin n) (hi : i ∈ fiber k) (j : Fin n) (hj : j ∈ fiber k) :
      X.level i = X.level j := by
    unfold Wiring.level
    rw [mem_fiber.mp hi,mem_fiber.mp hj]
  obtain ⟨t,ht,hp,hs⟩ := simultaneous (owner:=part C.packing) (fun _ _ => mem_fiber)
    hr ho hu.accounts (fun k => hu.equipped (fiber k)) hlocal
  exact ⟨_,inferInstance,_,t,hu.accounts.pos,hu.accounts.prob,ht,
    fun i => supports d hd i (hp i),hs.trans hcost⟩

theorem more {ys zs : Masks} (h : Bounds C ys) (hs : ∀ y ∈ ys, y ∈ zs) : Bounds C zs := by
  obtain ⟨I,inst,w,m,hw,ht,hm,hp,hc⟩ := h
  refine ⟨I,inst,w,m,hw,ht,hm,?_,hc⟩
  intro i
  obtain ⟨F,hF,he⟩ := hp i
  exact ⟨F,hs _ hF,he⟩

def Describes (f : Instance → Outer.Input) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
    ∀ C : Cover G, ∀ d, Trim.Recorded d C → Certificate C (f (graphInput G,d))

def Offers (f : Instance → List Outer.Input) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
    ∀ C : Cover G, ∀ d, Trim.Recorded d C → ∃ z ∈ f (graphInput G,d), Certificate C z

theorem supplies {f : Instance → Outer.Input} (h : Describes f) : Supplies (generate f) := by
  intro n G hg hn C d hd
  simp only [generate,mgraphOfInput_graphInput]
  exact (h hg hn C d hd).bounds

theorem batch_supplies {f : Instance → List Outer.Input} (h : Offers f) :
    Supplies (batch f) := by
  intro n G hg hn C d hd
  obtain ⟨z,hz,hc⟩ := h hg hn C d hd
  simp only [batch,mgraphOfInput_graphInput]
  exact more hc.bounds fun _ hy => List.mem_flatMap.mpr ⟨z,hz,hy⟩

theorem solve {f : Instance → Outer.Input} (hf : ComputableInPolyTime f encInstance Outer.encInput)
    (h : Describes f) : Solves (tour (Matrix.select (solver (generate f)))) :=
  Repair.reduction (generate_time hf) (supplies h)

theorem batch_solve {f : Instance → List Outer.Input}
    (hf : ComputableInPolyTime f encInstance (encList Outer.encInput)) (h : Offers f) :
    Solves (tour (Matrix.select (solver (batch f)))) :=
  Repair.reduction (batch_time hf) (batch_supplies h)

end Poly.Outer.Direct
