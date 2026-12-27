import Poly.RingRunGlobal
import Poly.Frontier

/-! # A necessary condition on the same recorded cover at all roots -/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Finset
open Poly.Layout Poly.Layout.Dispatch Poly.Trim
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {X : Wiring C.packing G} {k r : C.Piece}

def ForcedMember (X : Wiring C.packing G) (r k : C.Piece) :=
  Outstanding X r k ∧ Trouble C k ∧
  (k = r → IsolatedRing C r ∧ (∀ v ∈ activeVertices X r, C.Corner v)) ∧
  (k ≠ r → X.ProtectedTriple k → C.allowance k = 0 →
     (activeVertices X k).card = 2 → ∀ v ∈ activeVertices X k, Entrance X k v)

theorem forced_member (hm : Normal X r) (h : Outstanding X r k) :
    ForcedMember X r k := by
  refine ⟨h,?_,?_,?_⟩
  · exact or_iff_not_imp_left.mpr fun ho => (ring_shape h.1 ho).1
  · rintro rfl
    exact root_shape hm h.1
  intro hk ht hz hs
  exact by_contra fun hf => h.2.2.1 (triple_due hm hk ht hz hs hf)

def ForcedRoot (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ ∧ ¬ PairBudget d X w r ∧
    ∃ k, Leaves d C w r k ∧ ForcedMember X r k

theorem forced_root (h : Unpaid d C r) : ForcedRoot d C r := by
  obtain ⟨X,hw,hm,hb,hp,k,hl,ho⟩ := h
  exact ⟨X,hw,hm,hb,hp,k,hl,forced_member hm ho⟩

theorem obstruction_of_forced (hn : 4 ≤ n) (ha : ∀ r, ForcedRoot d C r) :
    RingObstruction C := by
  let r := C.owner ⟨0,by omega⟩
  obtain ⟨_,_,_,_,_,k,_,_,hk,_⟩ := ha r
  obtain ⟨_,_,_,_,_,j,_,_,hj,hi,_⟩ := ha k
  by_cases h : j = k
  · exact .inr ⟨k,hk,(hi h).1⟩
  exact .inl ⟨j,k,h,hj,hk⟩

end Poly.Layout.Physical

namespace Poly.Combined
open GraphicTSP GraphicTSP.Input Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Residual Poly.Layout.Physical
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)}

def RingBlock (k : ℕ) (G : SimpleGraph (Fin n)) :=
  Gap.TwoConnected G ∧ 4 ≤ n ∧ ¬ Covered k G ∧
    PackingMasks.test (graphInput G) = false ∧
    ∃ C : Gap.Cover G, let d := Trim.coverData (graphInput G)
      Trim.Recorded d C ∧ RingObstruction C ∧ (∀ r : C.Piece, ForcedRoot d C r)

theorem residual_ring (h : ResidualBlock k G) : RingBlock k G := by
  obtain ⟨hg,hn,hu,hp,C,hd,ha⟩ := h
  have hf := fun r => forced_root (ha r)
  exact ⟨hg,hn,hu,hp,C,hd,obstruction_of_forced hn hf,hf⟩

theorem ring_failure (hn : 4 ≤ n) (hc : G.Connected)
    (hf : ⌊4 * (Gap.LP G - 1) / 3⌋ < ((run k (graphInput G)).length : ℤ)) :
    2 * Gap.LP G + 1 < 3 * (n:ℝ) ∧
    ∃ b ∈ blocks (ofSimpleGraph G,0), ∃ L : Chart G b,
      k < b.2.2.length ∧ RingBlock k L.labelled := by
  obtain ⟨h,b,hb,L,he,hr⟩ := forced hn hc hf
  exact ⟨h,b,hb,L,he,residual_ring hr⟩

end Poly.Combined
