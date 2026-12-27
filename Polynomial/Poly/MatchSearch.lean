import Poly.MatchGrid
import Poly.MatchOracle
import Poly.MatchRank

/-! # Finding a matching respecting every tight odd cut

A unit charge for each forbidden edge allows the solver to use the
original graph throughout. A failed separation adds a requested equality.
-/
namespace Poly.Matching
open Finset
variable {E : Type} [DecidableEq E]
variable [Fintype E] {H : System E} {O : Oracle E} {x : Point E} {D : ℕ}

def Run.both {A : Type} (a : Run A) : Run A := ⟨a.out,a.weighted+1,a.separated+1⟩

def search (O : Oracle E) (x : Point E) (D : ℕ) (R : List (Finset E)) :
    ℕ → Run (Finset E)
  | 0 => ⟨∅,0,0⟩
  | n+1 =>
    let M := O.solve (costs x R)
    match O.sep (x.sub M (eps D (Fintype.card E))) with
    | none => ⟨M,1,1⟩
    | some C => (search O x D (C::R) n).both

structure Found (H : System E) (x : Point E) (D n : ℕ) (a : Run (Finset E)) : Prop where
  perfect : Perfect H a.out
  supported : Supported x a.out
  passed : Pass H (x.sub a.out (eps D (Fintype.card E)))
  calls : a.weighted ≤ n
  tests : a.separated ≤ n

theorem search_ok (ho : Correct H O) (hx : Feasible H x) (hp : 0 < x.mass) (hs : Scaled D x)
    {R : List (Finset E)} (hr : Required H x R) (n : ℕ) (hn : dim x (· ∈ R) < n) :
    Found H x D n (search O x D R n) := by
  induction n generalizing R with
  | zero => omega
  | succ n ih =>
    let M := O.solve (costs x R)
    let t := eps D (Fintype.card E)
    obtain ⟨hm,hm',hit⟩ := solve_required ho hx hp hr
    have ht : 0 < t := eps_pos hs.pos _
    have hz := ho.sep (x.sub M t) (hx.sub_pos (hs.eps_cap hp hm' _))
    rw [search]
    change Found H x D (n+1) (match O.sep (x.sub M t) with
      | none => ⟨M,1,1⟩
      | some C => (search O x D (C::R) n).both)
    cases h : O.sep (x.sub M t) with
    | none =>
      rw [h] at hz
      exact ⟨hm,hm',hz,Nat.succ_le_succ (Nat.zero_le _),Nat.succ_le_succ (Nat.zero_le _)⟩
    | some C =>
      rw [h] at hz
      obtain ⟨hc,hv,_⟩ := hz
      have he := test_tight hx hs hc hv
      have hlt := request_drop (R:=R) hp hm' (fun C hc => ⟨(hr C hc).2,hit C hc⟩)
        he (forced hx hc hv ht.le)
      have hr' : Required H x (C::R) := by
        intro S hS
        rcases List.mem_cons.mp hS with rfl|hh
        · exact ⟨hc,he⟩
        exact hr S hh
      have z := ih hr' (by omega)
      exact ⟨z.perfect,z.supported,z.passed,Nat.succ_le_succ z.calls,Nat.succ_le_succ z.tests⟩

theorem find_ok (ho : Correct H O) (hx : Feasible H x) (hp : 0 < x.mass) (hs : Scaled D x) :
    Found H x D (Fintype.card E+1) (search O x D [] (Fintype.card E+1)) :=
  search_ok ho hx hp hs (by simp [Required]) _ (Nat.lt_succ_of_le (dim_le _ _))

end Poly.Matching
