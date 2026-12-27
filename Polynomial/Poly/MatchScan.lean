import Poly.MatchMasks

/-! # Stable minimum selection agrees with the abstract separation call -/
namespace Poly.Matching.Batch
open Finset GraphicTSP GraphicTSP.Search Graph
variable {G : MGraph} (hG : G.WF) (x : Point G.Edge) (r : Vertex G)

theorem cons_min {f : Mask → ℚ} {l : List Mask} {b : Mask} (a : Mask)
    (h : argminBy f l = some b) :
    argminBy f (a::l) = some (if f a ≤ f b then a else b) := by
  obtain ⟨hb,hle,hfirst⟩ := argminBy_eq_some_iff.mp h
  rw [argminBy_eq_some_iff]
  split
  next h =>
    refine ⟨by simp,?_,fun _ _ _ => by simp⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hh
    · exact le_rfl
    exact h.trans (hle y hh)
  next h =>
    refine ⟨by simp [hb],?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hh
      · exact le_of_not_ge h
      exact hle y hh
    intro y hy hy'
    have ha : a ≠ b := fun he => h (le_of_eq (congrArg f he))
    have hy'' : a ≠ y := fun he => h (he.symm ▸ hy')
    have := hfirst y ((List.mem_cons.mp hy).resolve_left hy''.symm) hy'
    simpa [ha,hy''] using this

theorem count_mark (S : Finset (Vertex G)) : (mark hG S).count true = S.card := by
  have h (m : Mask) : m.count true = (m.map fun b => if b then 1 else 0).sum := by
    induction m with
    | nil => rfl
    | cons b l ih => cases b <;> simp [ih,Nat.add_comm]
  rw [h,mark,List.map_ofFn,List.sum_ofFn]
  have he : ∑ v : Vertex G, (if v ∈ S then 1 else 0 : ℕ) = S.card := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  rw [← Equiv.sum_comp (vertexIndex hG).atIndex] at he
  simpa only [Function.comp_apply,decide_eq_true_eq] using he

def guesses (hG : G.WF) (r : Vertex G) (L : List (Finset (Vertex G))) :=
  ((L.map (mark hG)).filter (fun m => decide (m.count true % 2 = 1))) ++ [mark hG {r}]

theorem scan_eq (L : List (Finset (Vertex G))) :
    argminBy (price (arcs hG x)) (guesses hG r L) =
    some (mark hG (Cuts.scan (left hG) (right hG) x r L)) := by
  induction L with
  | nil => rfl
  | cons S L ih =>
    rw [Cuts.scan]
    by_cases h : S.card % 2 = 1
    · have he : guesses hG r (S::L) = mark hG S :: guesses hG r L := by
        simp [guesses,h,count_mark]
      rw [he,cons_min _ ih,price_eq,price_eq]
      simp only [h,true_and]
      split <;> rfl
    have he : guesses hG r (S::L) = guesses hG r L := by simp [guesses,h,count_mark]
    simpa [he,h] using ih

def mask (G : MGraph) (M : Finset G.Edge) := List.ofFn fun e => decide (e ∈ M)

theorem select_eq (hd : 1 ≤ G.edges.length) :
    select (prepare hG x (root hG hd)) =
    ((oracle hG hd (solver hG)).sep x).map (mask G) := by
  let r := root hG hd
  let S := Cuts.minimumOdd (left hG) (right hG) x r (Linear.solveCut (solver hG)) (vertices G)
  have hb : best (prepare hG x r) = mark hG S := by
    unfold best options prepare
    simp only [masks_eq]
    exact congrArg (fun o => Option.getD o []) (scan_eq hG x r _)
  have hc : (arcs hG x).map (crosses (mark hG S)) =
      mask G (Cuts.edges (left hG) (right hG) S) := by
    simp only [arcs,List.map_ofFn,mask,Function.comp_def,cross_eq]
  rw [select,hb]
  change (if price (arcs hG x) (mark hG S) < x.mass then
    some ((arcs hG x).map (crosses (mark hG S))) else none) = _
  rw [hc,price_eq]
  change _ = Option.map _ (if slack x (Cuts.edges (left hG) (right hG) S) < 0 then
    some (Cuts.edges (left hG) (right hG) S) else none)
  simp only [slack,sub_neg,Cuts.weight]
  split <;> simp_all only [↓reduceIte,Option.map_some,Option.map_none]

end Poly.Matching.Batch
