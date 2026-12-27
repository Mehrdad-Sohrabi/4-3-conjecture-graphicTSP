import Poly.CoupleCost

/-!
# Actual dummy and hub outputs

All returned multiplicities are from the deterministic list program.
Acceptance includes connectivity, prescribed degree parity, the edge
multiplicity cap 2 and exact equality of witness cost and list sum.
-/

namespace Poly.Coupling.Physical
open GraphicTSP
variable {G : MGraph} {N s : ℕ}

def dummyResult (G : MGraph) (p : Law (Flags Bool)) :=
  dummy (p.map (build G)) Prod.fst cost

def hubResult (G : MGraph) (p : Law (Flags (Fin 3))) :=
  hub (p.map (build G)) Prod.fst cost

def dummyRemoved (i : Bool) : ℕ := if i then 1 else 0

theorem dummy_result {p : Law (Flags Bool)}
    {cycles : Flags Bool → ℕ} {b : Fin s → Flags Bool → Bool} {T : Bool → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card) (ho : G.card = N + s)
    (hp : Valid p) (hb : ∀ i, p.prob (b i) true = 2/3)
    (h : ∀ z ∈ p.cells, Counts G N dummyRemoved cycles b z.value)
    (ht : ∀ z ∈ p.cells, Pattern G T z.value)
    (hk : 2 ≤ potential N p cycles) (hf : p.prob Prod.fst true = 2/3) :
    ∃ a b, dummyResult G p = some (a,b) ∧ a.1 = false ∧ b.1 = true ∧
      Accept G T a ∧ Accept G T b ∧ a.2.sum + 2*b.2.sum + 6 ≤ 4*G.card := by
  have hd : p.mean (fun x => (dummyRemoved x.1 : ℚ)) = 2/3 := by
    rw [← hf,Law.prob_mean]
    simp [dummyRemoved]
  have hu := budget hG hc hn hp hb h hk (by rw [ho,hd]; push_cast;ring)
  have hu' : (p.map (build G)).prob Prod.fst true = 2/3 := by
    rw [Law.prob_mean,Law.mean_map]
    exact (Law.prob_mean p Prod.fst true).symm.trans hf
  obtain ⟨a,b,e,ha,hb,hcost⟩ := dummy_bound (hp.map _) hu' hu
  exact ⟨a,b,e,ha.2.1,hb.2.1,witness_accepted hG hc ht ha.1,witness_accepted hG hc ht hb.1,hcost⟩

theorem hub_result {p : Law (Flags (Fin 3))}
    {cycles : Flags (Fin 3) → ℕ} {b : Fin s → Flags (Fin 3) → Bool} {T : Fin 3 → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card) (ho : G.card + 1 = N + s)
    (hp : Valid p) (hb : ∀ i, p.prob (b i) true = 2/3)
    (h : ∀ z ∈ p.cells, Counts G N (fun _ => 2) cycles b z.value)
    (ht : ∀ z ∈ p.cells, Pattern G T z.value)
    (hk : 2 ≤ potential N p cycles) (hf : ∀ i, p.prob (spoke Prod.fst i) true = 2/3) :
    ∃ a b c, hubResult G p = some (a,b,c) ∧ a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧
      Accept G T a ∧ Accept G T b ∧ Accept G T c ∧
      a.2.sum + b.2.sum + c.2.sum + 6 ≤ 4*G.card := by
  have hu := budget hG hc hn hp hb h hk (by
    rw [hp.mean_const]
    have he : (G.card : ℚ) + 1 = N + (s : ℚ) := by exact_mod_cast ho
    push_cast
    linarith)
  have hu' (i) : (p.map (build G)).prob (spoke Prod.fst i) true = 2/3 := by
    rw [Law.prob_mean,Law.mean_map]
    exact (Law.prob_mean p (spoke Prod.fst i) true).symm.trans (hf i)
  obtain ⟨a,b,c,e,ha,hb,hc',hcost⟩ := hub_bound (hp.map _) hu' hu
  exact ⟨a,b,c,e,ha.2.1,hb.2.1,hc'.2.1,witness_accepted hG hc ht ha.1,
    witness_accepted hG hc ht hb.1,witness_accepted hG hc ht hc'.1,hcost⟩

end Poly.Coupling.Physical
