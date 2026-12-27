import Poly.CouplePipeline

/-! # Correctness of the whole list-to-witness machine -/

namespace Poly.Coupling.Stack.Bits
open GraphicTSP Machine Physical

variable {V ι σ : Type} [Fintype V] [DecidableEq V] {G : MGraph}
    {p : Law Vector} {n s : ℕ} {ix : List ℕ} {t : Tape Code Vector}

def subdivisionBits (d : Fin s → ℕ) (i : Fin s) (z : Flags σ) := bit (d i) z.2

theorem subdivision_prob (hp : BitLaw p n)
    (hi : ∀ k ∈ ix, k < n)
    (state : ι → Vector → σ) (j : ι)
    {d : Fin s → ℕ} (hd : ∀ i, d i < ix.length) (i : Fin s) :
    (p.map (pack state ix j)).prob (subdivisionBits d i) true = 2/3 := by
  have h := hd i
  have hx : bit (d i) ∘ read ix = bit ix[d i] := by
    funext x
    unfold bit read
    rw [Function.comp_apply,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h]
    rfl
  rw [← hp.marg ix[d i] (hi _ (List.getElem_mem h)),Law.prob_mean,Law.mean_map,Law.prob_mean]
  refine Law.mean_congr _ fun z _ => ?_
  simp only [subdivisionBits,pack,show bit (d i) (read ix z.value) = bit ix[d i] z.value from
    congrFun hx _]

theorem solveTwo_result {j : ℕ} {d : Fin s → ℕ}
    {cycles : Flags Bool → ℕ} {T : Bool → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (ht : ReadyTape t n) (hi : ∀ k ∈ ix, k < n) (hj : j < n)
    (hd : ∀ i, d i < ix.length)
    (h : ∀ z ∈ (evaluate t).cells, let x := pack bit ix j z.value;
      ∃ r : Realization V G x.2 s (live (subdivisionBits d) x),
        r.dummyFactor x.1 (cycles x) (T x.1))
    (hk : 2 ≤ potential (Fintype.card V) (evaluate t) (cycles ∘ pack bit ix j)) :
    ∃ a b, solveTwo ((G,t),ix,j) = some (a,b) ∧ a.1 = false ∧ b.1 = true ∧
      Accept G T a ∧ Accept G T b ∧ a.2.sum + 2*b.2.sum + 6 ≤ 4*G.card := by
  have hp := (certified ht).2.1
  simp only [solveTwo,Function.comp_apply,issue]
  refine dummy_from_factors (V:=V) (cycles:=cycles) hG hc hn
    (hp.valid.map (pack bit ix j)) (subdivision_prob hp hi bit j hd) ?_ ?_ ?_
  · rw [Law.prob_mean,Law.mean_map]
    exact (Law.prob_mean _ _ _).symm.trans (hp.marg _ hj)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact h _ hy
  rw [potential,Law.mean_map]
  exact hk

theorem solveThree_result {j : ℕ × ℕ} {k : ℕ} {d : Fin s → ℕ}
    {cycles : Flags (Fin 3) → ℕ} {T : Fin 3 → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (ht : ReadyTape t n) (hi : ∀ i ∈ ix, i < n)
    (hj : Hub (evaluate t) n [j.1,j.2,k] (omission j))
    (hd : ∀ i, d i < ix.length)
    (h : ∀ z ∈ (evaluate t).cells, let x := pack omission ix j z.value;
      ∃ r : Realization V G x.2 s (live (subdivisionBits d) x),
        r.hubFactor (cycles x) (T x.1))
    (hk : 2 ≤ potential (Fintype.card (Option V)) (evaluate t) (cycles ∘ pack omission ix j)) :
    ∃ a b c, solveThree ((G,t),ix,j) = some (a,b,c) ∧ a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧
      Accept G T a ∧ Accept G T b ∧ Accept G T c ∧
      a.2.sum + b.2.sum + c.2.sum + 6 ≤ 4*G.card := by
  have hp := (certified ht).2.1
  simp only [solveThree,Function.comp_apply,issue]
  refine hub_from_factors (V:=V) (cycles:=cycles) hG hc hn
    (hp.valid.map (pack omission ix j)) (subdivision_prob hp hi omission j hd) ?_ ?_ ?_
  · intro i
    rw [Law.prob_mean,Law.mean_map]
    exact (Law.prob_mean _ _ _).symm.trans (hj.prob hp i)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact h _ hy
  rw [potential,Law.mean_map]
  exact hk

end Poly.Coupling.Stack.Bits
