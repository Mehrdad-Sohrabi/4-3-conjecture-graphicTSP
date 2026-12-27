import Poly.CoupleLower
import Poly.CoupleTracked
import Poly.CouplePhysical

/-! # Primitive-kernel cycle estimate from the internal cost inequality

The witness multiset need only be connected and retain the prescribed
singles. No optimality is assumed. The degree and cycle equations used
in this conversion are the ones for removing a dummy edge.
-/

namespace Poly.Coupling.Physical
open GraphicTSP GraphicTSP.MGraph
variable {G : MGraph} {α : Type} {p : Law α} {N : ℕ}

theorem primitive_bound (hG : G.WF) (hn : 1 ≤ G.card) (hp : Valid p)
    (m : α → G.Edge → ℕ) (active : α → Bool) (cycles : α → ℕ)
    (hconn : ∀ z ∈ p.cells, G.ConnectedBy (fun e => 0 < m z.value e))
    (hs : ∀ z ∈ p.cells, G.size (G.ind (G.oddPart (m z.value))) +
      (if active z.value then 1 else 0) = N)
    (hcount : ∀ z ∈ p.cells, G.numClasses (G.oddPart (m z.value)) = cycles z.value)
    (hbit : p.prob active true = 2/3)
    (hcost : 3 * p.mean (fun x => (G.size (m x) : ℚ)) ≤ 4 * N - 6) :
    2 ≤ potential N p cycles := by
  have h : p.mean (fun x => (N : ℚ) + cycles x + cycles x) ≤
      p.mean (fun x => (G.size (m x) : ℚ) + 2 + (if active x then 1 else 0)) := by
    refine Law.mean_mono _ (fun z hz => ?_)
    have hd := necessary_edges hG hn (m z.value) (hconn z hz)
    rw [hcount z hz] at hd
    have he := edge_budget (G:=G) (m z.value)
    have ht := hs z hz
    have hm : N + cycles z.value + cycles z.value ≤
        G.size (m z.value) + 2 + (if active z.value then 1 else 0) := by omega
    split <;> rename_i hb <;> simp only [hb,ite_true,add_zero] at hm ⊢ <;> exact_mod_cast hm
  simp only [Law.mean_add,hp.mean_const] at h
  rw [Law.prob_mean] at hbit
  rw [potential]
  linarith

end Poly.Coupling.Physical

namespace Poly.Coupling.Stack.Bits
open GraphicTSP Physical

theorem primitive_leaf {G : MGraph} {n N : ℕ} {p : Law Vector} {j : ℕ}
    (hG : G.WF) (hn : 1 ≤ G.card) (hp : BitLaw p n) (hj : j < n)
    (m : Vector → G.Edge → ℕ) (cycles : Vector → ℕ)
    (hconn : ∀ z ∈ p.cells, G.ConnectedBy (fun e => 0 < m z.value e))
    (hs : ∀ z ∈ p.cells, G.size (G.ind (G.oddPart (m z.value))) +
      (if bit j z.value then 1 else 0) = N)
    (hcount : ∀ z ∈ p.cells, G.numClasses (G.oddPart (m z.value)) = cycles z.value)
    (hcost : 3 * p.mean (fun x => (G.size (m x) : ℚ)) ≤ 4 * N - 6) :
    Charged [(none,p)] n N cycles 2 :=
  .leaf p hp (primitive_bound hG hn hp.valid m (bit j) cycles hconn hs hcount (hp.marg j hj) hcost)

end Poly.Coupling.Stack.Bits
