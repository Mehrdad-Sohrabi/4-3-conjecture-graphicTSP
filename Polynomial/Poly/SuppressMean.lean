import Poly.SuppressRun

/-!
# Mean cost after automatic suppression

Every lifted flag still has marginal two thirds. Adding the number of
singles to the physical witness length turns the quotient-tree formula
into twice the sum of the two statistics preserved by suppression.
-/

namespace Poly.Suppress
open GraphicTSP Coupling Coupling.Stack Coupling.Stack.Bits Coupling.Source Coupling.Physical
open Finset

def shifted (r : List ℕ) (k : ℕ) := r.map (k+·)

variable {G H J : MGraph} {r : List ℕ} {k : ℕ} {p : Law Bits.Vector}

theorem shifted_eq (h : Trace G (H,r)) (k : ℕ) (z : List Bool) :
    Bits.read (shifted r k) z = Bits.read r (Bits.read (positions H k) z) := by
  simp only [Bits.read,shifted,positions,List.map_map]
  apply List.map_congr_left
  intro i hi
  have hu : i < H.edges.length := h.address _ hi
  simp [List.getD_eq_getElem?_getD,hu]

theorem trunc_length (H : MGraph) (k : ℕ) (z : List Bool) :
    (Bits.read (positions H k) z).length = H.edges.length := by
  simp [Bits.read,positions]

theorem shifted_lt (h : Trace G (H,r)) (k : ℕ) :
    ∀ i ∈ shifted r k, i < k + H.edges.length := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact Nat.add_lt_add_left (h.address _ hj) _

theorem mean_singles (G : MGraph) {n : ℕ} (hp : BitLaw p n)
    (hl : r.length = G.edges.length) (ha : ∀ i ∈ r, i < n) :
    p.mean (fun z => (singles G (Bits.read r z) : ℚ)) = G.edges.length * (2/3:ℚ) := by
  let d (e : G.Edge) (z : Bits.Vector) : Bool := bit e.val (Bits.read r z)
  have hm (e : G.Edge) : p.prob (d e) true = 2/3 := by
    have hi : e.val < r.length := hl.symm ▸ e.isLt
    have he : d e = bit r[e.val] := by
      funext z
      simp [d,bit,Bits.read,List.getD_eq_getElem?_getD,hi]
    rw [he,hp.marg _ (ha _ (List.getElem_mem hi))]
  exact live_mean p d hm

theorem trace_charge {σ : Type} (h : Trace G (H,r)) (hg : G.WF) (hc : G.IsConnected)
    (hn : 1 ≤ G.card) (hk : J.edges.length = k + H.edges.length)
    (ho : 2*H.edges.length + J.card + 2 = 4*H.card)
    (hp : BitLaw p J.edges.length) (hs : 2 ≤ potential J.card p (cycles J))
    (hx : ∀ z ∈ p.cells, components H (Bits.read (positions H k) z.value) = cycles J z.value)
    (st : Bits.Vector → σ) :
    3 * ((p.map (fun z => (st z,Bits.read (shifted r k) z))).map (Physical.build G)).mean
      (fun w => (Physical.cost w : ℚ)) ≤ 4*G.card - 6 := by
  let w (z : Bits.Vector) : Flags σ := (st z,Bits.read (shifted r k) z)
  have he : p.mean (fun z => (Physical.cost (Physical.build G (w z)) : ℚ) +
      singles G (Bits.read (shifted r k) z) + 2 + H.card + H.card) =
      p.mean (fun z => (singles H (Bits.read (positions H k) z) : ℚ) +
        singles H (Bits.read (positions H k) z) + cycles J z + cycles J z + G.card + G.card) := by
    apply Law.mean_congr
    intro z hz
    have hu := cost_formula hg hc hn (w z.value)
    change Physical.cost (Physical.build G (w z.value)) + 2 =
      singles G (Bits.read (shifted r k) z.value) + 2 * components G (Bits.read (shifted r k) z.value) at hu
    have ht := h.rank _ (trunc_length H k z.value)
    dsimp only [rankSum] at ht
    rw [← shifted_eq h,hx _ hz] at ht
    norm_cast
    omega
  have hr : (shifted r k).length = G.edges.length := by
    rw [shifted,List.length_map]; exact h.width
  have h₁ := mean_singles G hp hr (fun i hi => by rw [hk]; exact shifted_lt h k _ hi)
  have h₂ := mean_singles H hp (r:=positions H k) (by simp [positions])
    (fun i hi => by rw [hk]; exact positions_ok hi)
  simp only [Law.mean_add,hp.valid.mean_const,h₁,h₂] at he
  have h₃ : (G.edges.length : ℚ) + H.card = H.edges.length + (G.card : ℚ) :=
    by exact_mod_cast (show G.edges.length + H.card = H.edges.length + G.card from h.diff)
  have h₄ : 2 * (H.edges.length : ℚ) + J.card + 2 = 4 * (H.card : ℚ) := by exact_mod_cast ho
  rw [Law.mean_map,Law.mean_map]
  unfold w at he
  unfold potential at hs
  linarith

end Poly.Suppress
