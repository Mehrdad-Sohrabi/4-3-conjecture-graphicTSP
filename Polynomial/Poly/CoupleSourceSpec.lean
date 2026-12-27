import Poly.Coupling
import Poly.CoupleSourcePlan

/-!
# Correctness of the composed kernel machines

`Source.dummy_machine` and `Source.hub_machine` take a physical graph, a
program of kernel leaves and splice instructions and edge-position lists.
Their correctness data include the primitive cost estimate, local cut
geometry and physical representation, but no list of matchings, no LP
solution and no optimal tours are machine inputs.
-/
namespace Poly.Coupling.Source
open Stack Stack.Bits Physical GraphicTSP
attribute [local instance] Realization.e Realization.w Realization.d Realization.eqw
variable {V σ : Type} [Fintype V] [DecidableEq V] {G : MGraph} {s : ℕ}
    {n k : ℕ} {C : Bits.Vector → ℕ} {ix : List ℕ} {t : Program}

noncomputable def recovered (G : MGraph) (d : Fin s → ℕ) (x : Flags σ) :=
  G.numClasses (G.bits x.2) + live (subdivisionBits d) x - s

theorem recover_two {d : Fin s → ℕ} {x : Flags Bool} {c : ℕ} {P : ℕ → ℕ}
    (r : Realization V G x.2 s (live (subdivisionBits d) x))
    (h : r.dummyFactor x.1 c P) : recovered G d x = c := by
  obtain ⟨hf,he,_⟩ := h
  have hc : c = r.M.count := by
    cases hb : x.1 <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] at hf he
    · exact he
    exact he.trans ((r.M.add_iff _ _).mp hf).count_close
  have ht := r.trace.formula.2.2
  rw [recovered,r.record.count_eq,ht,hc,Nat.add_sub_cancel]

theorem recover_three {d : Fin s → ℕ} {x : Flags (Fin 3)} {c : ℕ} {P : ℕ → ℕ}
    (r : Realization V G x.2 s (live (subdivisionBits d) x))
    (h : r.hubFactor c P) : recovered G d x = c := by
  obtain ⟨hf,he,_⟩ := h
  have hc : c = r.M.count := he.trans ((r.M.hub_iff _ _).mp hf).count_hub
  have ht := r.trace.formula.2.2
  rw [recovered,r.record.count_eq,ht,hc,Nat.add_sub_cancel]

theorem dummy_spec {j : ℕ} {d : Fin s → ℕ} {T : Bool → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (ht : Plan t n (Fintype.card V) C k) (hk : 0 < k)
    (hi : ∀ i ∈ ix, i < n) (hj : j < n) (hd : ∀ i, d i < ix.length)
    (h : ∀ z ∈ (run t).cells, let x := pack bit ix j z.value;
      ∃ r : Realization V G x.2 s (live (subdivisionBits d) x),
        r.dummyFactor x.1 (C z.value) (T x.1)) :
    ∃ a b, dummy ((G,t),ix,j) = some (a,b) ∧ a.1 = false ∧ b.1 = true ∧
      Accept G T a ∧ Accept G T b ∧ a.2.sum + 2*b.2.sum + 6 ≤ 4*G.card := by
  have hh (z) (hz : z ∈ (run t).cells) :
      recovered G d (pack bit ix j z.value) = C z.value := by
    obtain ⟨r,hr⟩ := h z hz
    exact recover_two (x:=pack bit ix j z.value) r hr
  simp only [dummy,Function.comp_apply,prepare]
  refine solveTwo_result (V:=V) (cycles:=recovered G d) hG hc hn
    ht.charged.sound.1 hi hj hd ?_ ?_
  · intro z hz
    obtain ⟨r,hr⟩ := h z hz
    exact ⟨r,by rw [hh _ hz]; exact hr⟩
  have hu := ht.result.2.2
  have hv : (1:ℚ) ≤ k := by exact_mod_cast hk
  have he : (run t).mean (fun x => (recovered G d (pack bit ix j x) : ℚ)) =
      (run t).mean (fun x => (C x : ℚ)) :=
    Law.mean_congr _ (fun z hz => by rw [hh _ hz])
  change 2 ≤ potential _ (run t) _
  rw [potential] at hu ⊢
  simp only [Function.comp_apply,he]
  linarith

theorem hub_spec {j : ℕ × ℕ} {l : ℕ} {d : Fin s → ℕ} {T : Fin 3 → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (ht : Plan t n (Fintype.card (Option V)) C k) (hk : 0 < k)
    (hi : ∀ i ∈ ix, i < n) (hj : Hub (run t) n [j.1,j.2,l] (omission j))
    (hd : ∀ i, d i < ix.length)
    (h : ∀ z ∈ (run t).cells, let x := pack omission ix j z.value;
      ∃ r : Realization V G x.2 s (live (subdivisionBits d) x),
        r.hubFactor (C z.value) (T x.1)) :
    ∃ a b c, hub ((G,t),ix,j) = some (a,b,c) ∧ a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧
      Accept G T a ∧ Accept G T b ∧ Accept G T c ∧
      a.2.sum + b.2.sum + c.2.sum + 6 ≤ 4*G.card := by
  have hh (z) (hz : z ∈ (run t).cells) :
      recovered G d (pack omission ix j z.value) = C z.value := by
    obtain ⟨r,hr⟩ := h z hz
    exact recover_three (x:=pack omission ix j z.value) r hr
  simp only [hub,Function.comp_apply,prepare]
  refine solveThree_result (V:=V) (cycles:=recovered G d) hG hc hn
    ht.charged.sound.1 hi hj hd ?_ ?_
  · intro z hz
    obtain ⟨r,hr⟩ := h z hz
    exact ⟨r,by rw [hh _ hz]; exact hr⟩
  have hu := ht.result.2.2
  have hv : (1:ℚ) ≤ k := by exact_mod_cast hk
  have he : (run t).mean (fun x => (recovered G d (pack omission ix j x) : ℚ)) =
      (run t).mean (fun x => (C x : ℚ)) :=
    Law.mean_congr _ (fun z hz => by rw [hh _ hz])
  change 2 ≤ potential _ (run t) _
  rw [potential] at hu ⊢
  simp only [Function.comp_apply,he]
  linarith

end Poly.Coupling.Source
