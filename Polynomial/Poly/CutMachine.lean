import Poly.CutCost
/-! # Uniform polynomial-time recursion for producing the split tree -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits

theorem length_all (G : MGraph) (n : ℕ) :
    (build G n).length ≤ 2*G.card+1 := by
  by_cases h : 2 ≤ G.card
  · apply (length_build G n h).trans
    unfold Tree.potential
    split <;> omega
  have hh : options G = [] := by
    by_contra ht
    have := (picked ht).shape
    omega
  rw [stop hh]
  simp

theorem Small.built {G : MGraph} {B : ℕ} (h : Small B G) (n : ℕ) :
    ∀ x ∈ build G n, (recordCode x).length ≤ entrySize B := by
  induction n generalizing G with
  | zero =>
    change ∀ x ∈ [Poly.Cut.job G], _
    exact fun x hx => (List.mem_singleton.mp hx).symm ▸ h.job
  | succ n ih =>
    intro x hx
    by_cases hn : options G = []
    · rw [stop hn] at hx
      obtain rfl := List.mem_singleton.mp hx
      exact h.job
    rw [branch hn] at hx
    rcases List.mem_append.mp hx with hx|hx
    · rcases List.mem_append.mp hx with hx|hx <;> exact ih (h.next (picked hn) _) x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.join hn

def bound (n : ℕ) := (2*n+1)*(2*entrySize n + 1)

theorem upper (G : MGraph) (n : ℕ) :
    (tapeCode (build G n)).length ≤ bound (encMGraph G).length :=
  length_encList_le' _ _ ((initial G).built n)
    ((length_all _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (initial G).n) _))

theorem tree_time : ComputableInPolyTime tree encMGraph tapeCode := by
  have hc : ComputableInPolyTime MGraph.card encMGraph encUnary := by
    unfold MGraph.card
    polytime
  have hi := cons' job_time (const [])
  have hb : ComputableInPolyTime bound encUnary encUnary := by
    have hn : ComputableInPolyTime (fun x : ℕ => x) encUnary encUnary := id'
    have pairS {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :=
      unary_add' (unary_mul' (const 2) hf) (const 1)
    have hv := unary_mul' hn (pairS hn)
    have he := unary_mul' hn (unary_add' (unary_mul' (const 6) hn) (const 3))
    have hg := unary_add' (pairS hv) he
    have hm := unary_mul' hn (pairS (unary_add' hn hn))
    have hw := unary_add' (pairS (unary_add' (pairS hm) (const 21))) (const 21)
    have hr := unary_add' (pairS (unary_add' (pairS hg) hv)) (unary_add' (const 3) hw)
    exact unary_mul' (pairS hn) (pairS hr)
  exact iterateWith (step:=fun _ => pass) (par:=id) id' hc hi
    (pass_time.comp (snd _ _)) (hb.comp (encoding_length encMGraph)).polyBounded
    (fun G n _ => upper G n)

end Poly.Cut
