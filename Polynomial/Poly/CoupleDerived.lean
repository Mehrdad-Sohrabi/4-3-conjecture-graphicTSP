import Poly.CoupleBridge
import Poly.CoupleGateTime

/-!
# Terminal compression applied to subdivided labelled factors

The factor and its explanation by subdivisions are proof data only.
Neither is supplied to the machines `dummy_machine` and `hub_machine`.
-/

namespace Poly.Coupling.Physical
open GraphicTSP

structure Realization (V : Type) (G : MGraph) (F : List Bool) (s t : ℕ) where
  E : Type
  W : Type
  D : Type
  [e : Fintype E]
  [w : Fintype W]
  [d : Fintype D]
  [eqw : DecidableEq W]
  M : Multi V E
  H : Multi W D
  f : V → W
  p : V
  q : V
  trace : M.Expansion H f s t
  record : Record G F H

attribute [local instance] Realization.e Realization.w Realization.d Realization.eqw

variable {V : Type} [Fintype V] [DecidableEq V] {G : MGraph} {s t : ℕ} {F : List Bool}

def Realization.dummyFactor (r : Realization V G F s t) (active : Bool) (cycles : ℕ)
    (T : ℕ → ℕ) :=
  (if active then (r.M.add r.p r.q).Factor else r.M.Factor) ∧
  cycles = (if active then (r.M.add r.p r.q).count else r.M.count) ∧
  T = terminals active (r.record.name (r.f r.p)) (r.record.name (r.f r.q))

def Realization.hubFactor (r : Realization V G F s t) (cycles : ℕ) (T : ℕ → ℕ) :=
  (r.M.hub r.p r.q).Factor ∧ cycles = (r.M.hub r.p r.q).count ∧
  T = terminals true (r.record.name (r.f r.p)) (r.record.name (r.f r.q))

theorem first_row {α : Type} {p : Law α} (hp : Valid p) : ∃ z, z ∈ p.cells := by
  cases he : p.cells with
  | nil =>
    have := hp.mass
    rw [he,total_nil] at this
    exact (hp.den_pos.ne this).elim
  | cons z zs => exact ⟨z,List.mem_cons_self⟩

theorem dummy_from_factors {p : Law (Flags Bool)}
    {cycles : Flags Bool → ℕ} {b : Fin s → Flags Bool → Bool} {T : Bool → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (hp : Valid p) (hb : ∀ i, p.prob (b i) true = 2/3)
    (hf : p.prob Prod.fst true = 2/3)
    (h : ∀ z ∈ p.cells, ∃ r : Realization V G z.value.2 s (live b z.value),
      r.dummyFactor z.value.1 (cycles z.value) (T z.value.1))
    (hk : 2 ≤ potential (Fintype.card V) p cycles) :
    ∃ a b, dummyResult G p = some (a,b) ∧ a.1 = false ∧ b.1 = true ∧
      Accept G T a ∧ Accept G T b ∧ a.2.sum + 2*b.2.sum + 6 ≤ 4*G.card := by
  have data (z) (hz : z ∈ p.cells) : G.card = Fintype.card V + s ∧
      Counts G (Fintype.card V) dummyRemoved cycles b z.value ∧ Pattern G T z.value := by
    obtain ⟨r,hF,hC,hT⟩ := h z hz
    exact from_dummy r.record hG r.trace hF hC hT
  obtain ⟨z,hz⟩ := first_row hp
  exact dummy_result hG hc hn (data z hz).1 hp hb
    (fun u hu => (data u hu).2.1) (fun u hu => (data u hu).2.2) hk hf

theorem hub_from_factors {p : Law (Flags (Fin 3))}
    {cycles : Flags (Fin 3) → ℕ} {b : Fin s → Flags (Fin 3) → Bool} {T : Fin 3 → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (hp : Valid p) (hb : ∀ i, p.prob (b i) true = 2/3)
    (hf : ∀ i, p.prob (spoke Prod.fst i) true = 2/3)
    (h : ∀ z ∈ p.cells, ∃ r : Realization V G z.value.2 s (live b z.value),
      r.hubFactor (cycles z.value) (T z.value.1))
    (hk : 2 ≤ potential (Fintype.card (Option V)) p cycles) :
    ∃ a b c, hubResult G p = some (a,b,c) ∧ a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧
      Accept G T a ∧ Accept G T b ∧ Accept G T c ∧
      a.2.sum + b.2.sum + c.2.sum + 6 ≤ 4*G.card := by
  have data (z) (hz : z ∈ p.cells) : G.card + 1 = Fintype.card (Option V) + s ∧
      Counts G (Fintype.card (Option V)) (fun _ => 2) cycles b z.value ∧
      Pattern G T z.value := by
    obtain ⟨r,hF,hC,hT⟩ := h z hz
    exact from_hub r.record hG r.trace hF hC hT
  obtain ⟨z,hz⟩ := first_row hp
  exact hub_result hG hc hn (data z hz).1 hp hb
    (fun u hu => (data u hu).2.1) (fun u hu => (data u hu).2.2) hk hf

end Poly.Coupling.Physical
