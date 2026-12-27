import Poly.CoupleSourceCore

/-!
# Cost certificates on the graph-labelled split program

Only primitive leaves require the primitive internal cost estimate.
The triple-edge leaf is evaluated directly. Parent potentials are then
derived using the exact splice equations, with one credit per primitive
leaf and zero for each triple-edge leaf.
-/

namespace Poly.Coupling.Source
open Stack Stack.Bits GraphicTSP Gap.Adaptive Gap.Adaptive.Peripheral

def join (a b : Program) (j : Code) : Program := a ++ b ++ [(some j,none)]

theorem render_join (a b : Program) (j : Code) :
    render (join a b j) = concat (render a) (render b) j := by
  unfold render join concat
  rw [List.map_append,List.map_append]
  rfl

inductive Plan : Program → ℕ → ℕ → (Bits.Vector → ℕ) → ℕ → Prop where
  | tiny : Plan [(none,none)] 3 2 (fun _ => 1) 0
  | large {G : MGraph} (h : Primitive G) (hs : SimpleStars G) (hc : ThreeConnected G)
      (hn : G.NoBridge) (b : G.Edge) (m : Bits.Vector → G.Edge → ℕ)
      (hconn : ∀ z ∈ (factors (G,b.val)).cells, G.ConnectedBy (fun e => 0 < m z.value e))
      (hbits : ∀ z ∈ (factors (G,b.val)).cells, ∀ e,
        G.oddPart (m z.value) e = (G.bits z.value e && decide (e ≠ b)))
      (hcost : 3 * (factors (G,b.val)).mean (fun x => (G.size (m x) : ℚ)) ≤
        4 * G.card - 6) :
      Plan [(none,some (G,b.val))] G.edges.length G.card (cycles G) 1
  | paid {G : MGraph} (b : G.Edge) (hl : BitLaw (factors (G,b.val)) G.edges.length)
      (hp : 2 ≤ potential G.card (factors (G,b.val)) (cycles G)) :
      Plan [(none,some (G,b.val))] G.edges.length G.card (cycles G) 1
  | pair {a b : Program} {n m u v x y : ℕ}
      {L R C : Bits.Vector → ℕ} {i k : ℕ} (j : Code)
      (ha : Plan a n u L x) (hb : Plan b m v R y)
      (hi : i < n) (hk : k < m) (hl : j.1.2 = [i]) (hr : j.2 = [k])
      (hw : ∀ r ∈ j.1.1, r < n+m)
      (hs : DropRule j (run a) (run b) L R C (bit i)) :
      Plan (join a b j) j.1.1.length (u+v) C (x+y)
  | triple {a b : Program} {n m u v w x y : ℕ}
      {L R C : Bits.Vector → ℕ} {l r : Bits.Vector → Fin 3} (j : Code)
      (ha : Plan a n u L x) (hb : Plan b m v R y)
      (hn : u+v = w+2)
      (hl : Hub (run a) n j.1.2 l) (hr : Hub (run b) m j.2 r)
      (hw : ∀ i ∈ j.1.1, i < n+m)
      (hs : DropRule j (run a) (run b) L R C (fun _ => true)) :
      Plan (join a b j) j.1.1.length w C (x+y)

variable {t : Program} {n u k : ℕ} {C : Bits.Vector → ℕ}

theorem Plan.charged (h : Plan t n u C k) : Charged (render t) n u C (2*(k:ℚ)) := by
  induction h with
  | tiny =>
    rw [Nat.cast_zero,mul_zero]
    exact triple_leaf
  | large h hs hc hn b m hx hy hz =>
    rw [Nat.cast_one,mul_one]
    exact kernel_leaf h hs hc hn b m hx hy hz
  | paid b hl hp =>
    rw [Nat.cast_one,mul_one]
    exact Charged.leaf _ hl hp
  | pair j _ _ hi hk hl hr hw hs ha hb =>
    rw [render_join,Nat.cast_add,mul_add]
    exact .pair j ha hb hi hk hl hr hw hs
  | triple j _ _ hn hl hr hw hs ha hb =>
    rw [render_join,Nat.cast_add,mul_add]
    exact .triple j ha hb hn hl hr hw hs

theorem Plan.result (h : Plan t n u C k) :
    BitLaw (run t) n ∧ (run t).cells.length ≤ leafRows (render t) ∧
      2 * (k:ℚ) ≤ potential u (run t) C := by
  obtain ⟨hr,hs⟩ := h.charged.sound
  exact ⟨(certified hr).2.1,(certified hr).2.2,hs⟩

end Poly.Coupling.Source
