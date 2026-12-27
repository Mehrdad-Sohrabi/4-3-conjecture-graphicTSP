import Poly.MatchBudget

/-! # Agreement of the multi-tape decomposition with the exact short-list algorithm -/
namespace Poly.Matching.Batch
open Finset GraphicTSP GraphicTSP.Search Graph
variable {G : MGraph} (hG : G.WF) (hd : 1 ≤ G.edges.length) (x : Point G.Edge) (D : ℕ)
  (R : List (Finset G.Edge)) (M C : Finset G.Edge)
open Poly.Coupling

theorem extractOne_eq : extractOne (stage hG hd x D) =
    let z := (extract (engine hG hd) x D).out
    (mask G z.edges,z.t,z.q) := by
  rw [extractOne,chosen_eq,resolve_eq]
  rfl

def credit (xs : List TrialData) (z : Law Mask) : Law Mask :=
  ⟨z.den,xs.map (payout z.den) ++ z.cells⟩

theorem credit_emit (a : Run (Extraction G.Edge)) (z : Result G.Edge) (xs : List TrialData) :
    credit (xs ++ [(mask G a.out.edges,a.out.t)]) (z.out.map (mask G)) =
      credit xs ((emit a z).out.map (mask G)) := by
  simp [credit,payout,Law.map,emit]

theorem simulate (p : Stage) (hp : p.1 = (G,frame hG (root hG hd)))
    (l : ℕ) (hl : budget p = bitsNeeded G.edges.length l)
    (n : ℕ) (xs : List TrialData) (hxs : Short l G.edges.length xs)
    (hx : Feasible (H hG) x) (hm : x.mass ≤ 1) (hs : Scaled D x)
    (hD : D.size + G.edges.length * n ≤ l)
    (hn : xs.length + n ≤ G.edges.length+1) :
    close ((safe p)^[n] ((values x,D),xs)) =
    credit xs ((loop (engine hG hd) x D n).out.map (mask G)) := by
  induction n generalizing x D xs with
  | zero => simp [close,credit,loop,empty,Law.map]
  | succ n ih =>
    rw [loop]
    by_cases h : x.mass = 0
    · rw [ite_eq_left h]
      have he : safe p ((values x,D),xs) = ((values x,D),xs) := by
        simp [safe,step,values,h]
      rw [Function.iterate_fixed he]
      simp [close,credit,empty,Law.map]
    rw [ite_eq_right h,Function.iterate_succ_apply]
    let a := extract (engine hG hd) x D
    let y := residual x a.out
    let d := D*a.out.q
    let ys := xs ++ [(mask G a.out.edges,a.out.t)]
    have hpos := lt_of_le_of_ne hx.mass (Ne.symm h)
    have ho : Correct (H hG) (engine hG hd) :=
      oracle_ok hG hd _ (Linear.program_exact solves _ _) hx hpos
    have ha : Extracted (H hG) x D a :=
      extract_ok ho (by simpa using hd) hx hs hpos
    have hd' : d.size + G.edges.length*n ≤ l := by
      have hq : a.out.q ≤ G.edges.length := by simpa using ha.qle
      have hb : a.out.q.size ≤ G.edges.length :=
        (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans hq
      have hbound : d.size ≤ D.size + G.edges.length :=
        (size_mul _ _).trans (Nat.add_le_add_left hb _)
      rw [Nat.mul_succ] at hD
      omega
    have hl' := (Nat.le_add_right _ _).trans hd'
    have hm' : y.mass ≤ 1 := (sub_le_self _ ha.pos.le).trans hm
    have hcap : a.out.t ≤ 1 := (sub_nonneg.mp ha.feasible.mass).trans hm
    have hy : Short l G.edges.length ys := short_snoc hxs
      (rational_length ha.grid ha.scaled.pos ha.pos.le hcap hl')
    have hn' : ys.length + n ≤ G.edges.length+1 := by
      simp only [ys,List.length_append,List.length_cons,List.length_nil]
      omega
    have he : step p ((values x,D),xs) = ((values y,d),ys) := by
      rw [step,ite_eq_right (show (values x).2 ≠ 0 from h),hp]
      change record _ (extractOne (stage hG hd x D)) = _
      rw [extractOne_eq]
      simp only [record,subtract_eq]
      rfl
    have he' : safe p ((values x,D),xs) = ((values y,d),ys) := by
      simp only [safe,he,hl]
      exact ite_eq_left (tape_length ha.feasible hm' ha.scaled hl' hy ((Nat.le_add_right _ _).trans hn'))
    rw [he',ih y d ys hy ha.feasible hm' ha.scaled hd' hn']
    exact credit_emit a _ xs

theorem machine_eq (hs : Scaled D x) (hx : Feasible (H hG) x) (hm : x.mass ≤ 1) :
    machine (stage hG hd x D) =
    (decompose (engine hG hd) x D).out.map (mask G) := by
  simp only [machine,stage_size]
  have hh := simulate hG hd x D (stage hG hd x D) rfl (D.size+G.edges.length*(G.edges.length+1))
    (by simp [budget,stage,values]) (G.edges.length+1) [] (by simp [Short]) hx hm
  unfold decompose
  rw [Fintype.card_fin]
  exact hh hs le_rfl (by simp)

end Poly.Matching.Batch
