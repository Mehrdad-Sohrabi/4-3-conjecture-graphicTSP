import Poly.CouplePhysical

/-!
# Cost for physical terminal solutions

A used subdivision contributes one more single. An unused subdivision
contributes one isolated vertex. Both effects are charged before retaining
the cheapest witness of each state. The derivation needs no independence.
-/

namespace Poly.Coupling.Physical
open GraphicTSP Finset

variable {σ α : Type} {G : MGraph} {N s : ℕ}

def live (b : Fin s → α → Bool) (x : α) : ℕ := ∑ i, if b i x then 1 else 0

theorem mean_sum (p : Law α) {ι : Type} (f : ι → α → ℚ) (I : Finset ι) :
    p.mean (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, p.mean (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Law.mean,weighted_const]
  | @insert i I hi ih =>
    simp only [sum_insert hi,Law.mean_add,ih]

theorem live_mean (p : Law α) (b : Fin s → α → Bool)
    (h : ∀ i, p.prob (b i) true = 2/3) :
    p.mean (fun x => (live b x : ℚ)) = s * (2/3) := by
  have he x : (live b x : ℚ) = ∑ i, if b i x then (1 : ℚ) else 0 := by simp [live]
  simp only [he]
  rw [mean_sum p (fun i x => if b i x then (1:ℚ) else 0)]
  simp only [← Law.prob_mean,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The two integer identities read from a subdivided row. -/
structure Counts (G : MGraph) (N : ℕ) (d : σ → ℕ) (cycles : Flags σ → ℕ)
    (b : Fin s → Flags σ → Bool) (x : Flags σ) : Prop where
  singles : G.size (G.ind (G.bits x.2)) + d x.1 = N + live b x
  components : G.numClasses (G.bits x.2) + live b x = cycles x + s

variable {p : Law (Flags σ)} {d : σ → ℕ} {cycles : Flags σ → ℕ}
    {b : Fin s → Flags σ → Bool}

theorem mean_charge (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (hp : Valid p) (hb : ∀ i, p.prob (b i) true = 2/3)
    (h : ∀ z ∈ p.cells, Counts G N d cycles b z.value) :
    3 * (p.map (build G)).mean (fun w => (cost w : ℚ)) +
      3 * p.mean (fun x => (d x.1 : ℚ)) + potential N p cycles + 2 =
        4 * (N : ℚ) + 4 * (s : ℚ) := by
  have he : p.mean (fun x => (cost (build G x) : ℚ) + d x.1 + live b x + 2) =
      p.mean (fun x => (N : ℚ) + s + s + cycles x + cycles x) := by
    refine p.mean_congr fun z hz => ?_
    obtain ⟨hs,ht⟩ := h z hz
    have := cost_formula hG hc hn z.value
    exact_mod_cast (show cost (build G z.value) + d z.value.1 + live b z.value + 2 =
      N + s + s + cycles z.value + cycles z.value by omega)
  simp only [Law.mean_add,hp.mean_const,live_mean p b hb] at he
  rw [Law.mean_map,potential]
  linarith

theorem budget (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (hp : Valid p) (hb : ∀ i, p.prob (b i) true = 2/3)
    (h : ∀ z ∈ p.cells, Counts G N d cycles b z.value)
    (hk : 2 ≤ potential N p cycles)
    (hd : 4 * (N : ℚ) + 4 * (s : ℚ) + 2 = 4 * (G.card : ℚ) +
      3 * p.mean (fun x => (d x.1 : ℚ))) :
    3 * (p.map (build G)).mean (fun w => (cost w : ℚ)) ≤ 4 * G.card - 6 := by
  linarith [mean_charge hG hc hn hp hb h]

end Poly.Coupling.Physical
