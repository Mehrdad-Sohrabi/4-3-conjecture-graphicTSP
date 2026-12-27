import Poly.WeaveComplete

/-! # Instantiation with the implemented common law and a physical dictionary -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Gap.Ear Gap.Contraction Gap.Labelled
variable {M : SimpleGraph (Fin n)} {X : Wiring M G} {k : Member M}
  {D : ↥X.labels → Bool} {B : X.Wire → Bool}
open Poly.Kernel Gap.Missing
variable {a : Plan} {C : Cover G}

theorem Tracks.read {l : Dictionary} {key : ↥X.labels → ℕ} (hd : Addressed X l key)
    (x : List Bool) (root : ℕ) (levels : List ℕ) :
    Tracks X (fun e => x.getD (key e) false) (Weave.read (root,levels,l) x).2.2 :=
  hd.tracks x

theorem dictionary (X : Wiring M G) (a : Plan) (j : Outer.Encoding X.a X.b a.1.1.1)
    (hd : Addressed X a.1.2.2.2 (fun e => (j.idx (.inr e)).val))
    (i : Idx (Outer.joint a.1.1)) :
    Tracks X (fun e => j.row (Outer.joint a.1.1) i (.inr e)) (common a i).2.2 :=
  hd.tracks ((Outer.joint a.1.1).cells.get i).value

theorem Certified.of_outer (X : Wiring C.packing G) (j : Outer.Encoding X.a X.b a.1.1.1)
    {P : Fin n → Finset X.Wire}
    (hR : Outer.Requests j a.1.1.2 P) (hb : Bundle P X.a X.b)
    (hd : Addressed X a.1.2.2.2 (fun e => (j.idx (.inr e)).val))
    (hn : a.2.1 = n) (hv : a.1.2.1 = base.val)
    (hl : ∀ i : Fin n, a.1.2.2.1.getD i.val 0 = X.level i)
    (index : C.Piece ≃ Fin a.2.2.length)
    (hi : ∀ k, Inside G (fiber k) (a.2.2.get (index k)).1.1)
    (price : C.Piece → ℝ)
    (he : Outer.Bundled j P (Outer.joint a.1.1) →
      ∀ k, Earns G (fiber k) base X.level (common a) (weight (Outer.joint a.1.1))
        (a.2.2.get (index k)) (price k))
    (ht : ∑ k, price k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect) :
    Certified C a := by
  have law : Outer.Bundled j P (Outer.joint a.1.1) :=
    hR.bundle (fun e => (X.physical e).ne) hb X.expanded
  exact ⟨hn,X,base,index,fun i e => j.row (Outer.joint a.1.1) i (.inr e),
    price,law.accounts.pos,law.accounts.prob,dictionary X a j hd,
    fun _ => hv,fun _ => hl,hi,he law,ht⟩

end Poly.Weave
