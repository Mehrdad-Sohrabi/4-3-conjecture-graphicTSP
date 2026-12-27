import Poly.MatchSteps

/-! # Exact simulation of the face search -/
namespace Poly.Matching.Batch
open Finset GraphicTSP GraphicTSP.Search Graph
variable {G : MGraph} (hG : G.WF) (hd : 1 ≤ G.edges.length) (x : Point G.Edge) (D : ℕ)
  (R : List (Finset G.Edge)) (M C : Finset G.Edge)

def values (x : Point G.Edge) : Values := (List.ofFn x.r,x.mass)

def stage (hG : G.WF) (hd : 1 ≤ G.edges.length) (x : Point G.Edge) (D : ℕ) : Stage :=
  ((G,frame hG (root hG hd)),values x,D)

abbrev engine (hG : G.WF) (hd : 1 ≤ G.edges.length) := oracle hG hd (solver hG)

theorem tabulate {A : Type} {n : ℕ} (f : ℕ → A) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp

@[simp] theorem contains (e : G.Edge) :
    (mask G M).getD e.val false = decide (e ∈ M) := by simp [mask,List.getD]

@[simp] theorem values_at (e : G.Edge) : (values x).1.getD e.val 0 = x.r e := by
  simp [values,List.getD]

@[simp] theorem values_size : (values x).1.length = G.edges.length := List.length_ofFn

@[simp] theorem stage_size : (stage hG hd x D).2.1.1.length = G.edges.length := values_size x

theorem tolls_eq : tolls (stage hG hd x D) (R.map (mask G)) = List.ofFn (costs x R) := by
  rw [tolls,stage_size,tabulate]
  apply congrArg List.ofFn
  funext i
  change _ + (if (values x).1.getD i.val 0 = 0 then _ else _) = _
  rw [values_at]
  induction R with
  | nil => simp [costs]
  | cons C R ih =>
    rw [List.map_cons,List.map_cons,contains,List.count_cons,costs]
    by_cases h : i ∈ C <;> simp [h] at ih ⊢ <;> omega

theorem choose_eq : choose (stage hG hd x D) (R.map (mask G)) =
    mask G ((engine hG hd).solve (costs x R)) := by
  simp only [choose,tolls_eq,stage_size,tabulate,mask]
  apply congrArg List.ofFn
  funext i
  change _ = decide (i ∈ blossom G (costs x R))
  simp [blossom,stage]

theorem subtract_eq (t : ℚ) :
    subtract (values x) (mask G M,t) = values (x.sub M t) := by
  refine Prod.ext ?_ rfl
  simp only [subtract,values_size,tabulate]
  apply congrArg List.ofFn
  funext i
  simp only [values_at,contains,decide_eq_true_eq]
  rfl

theorem probe_eq (t : ℚ) :
    probe (stage hG hd x D) (mask G M,t) =
    ((engine hG hd).sep (x.sub M t)).map (mask G) := by
  change separate (frame hG (root hG hd),subtract (values x) (mask G M,t)) = _
  rw [subtract_eq]
  exact separate_eq hG _ hd

theorem loss_eq : loss (stage hG hd x D) = eps D (Fintype.card G.Edge) := by
  simp [loss,stage,values]


theorem pick_iter (n : ℕ) (e : G.Edge) :
    ((advance (stage hG hd x D))^[n] (R.map (mask G),[])).2.getD e.val false =
      decide (e ∈ (search (engine hG hd) x D R n).out) := by
  induction n generalizing R with
  | zero => simp [search]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    let a := stage hG hd x D
    let M := (engine hG hd).solve (costs x R)
    cases h : (engine hG hd).sep (x.sub ((engine hG hd).solve (costs x R))
        (eps D (Fintype.card G.Edge))) with
    | some C =>
      have he : advance a (R.map (mask G),[]) = ((C::R).map (mask G),[]) := by
        simp only [a,advance,choose_eq,loss_eq,probe_eq,h]
        rfl
      rw [he]
      have hh : (search (engine hG hd) x D R (n+1)).out =
          (search (engine hG hd) x D (C::R) n).out := by simp only [search,h]; rfl
      rw [hh]
      exact ih _
    | none =>
      have he (m) : advance a (R.map (mask G),m) = (R.map (mask G),mask G M) := by
        simp only [a,advance,choose_eq,loss_eq,probe_eq,h]
        rfl
      rw [he,Function.iterate_fixed (he _) n]
      have hh : (search (engine hG hd) x D R (n+1)).out = M := by simp only [search,h]; rfl
      rw [hh]
      exact contains M e

def normalize (a : Stage) (m : Mask) :=
  (List.range a.2.1.1.length).map fun i => m.getD i false

def chosen (a : Stage) := normalize a (pick a)

theorem chosen_eq : chosen (stage hG hd x D) =
    mask G (search (engine hG hd) x D [] (Fintype.card G.Edge+1)).out := by
  simp only [chosen,normalize,pick,mask,stage_size,tabulate,Fintype.card_fin]
  apply congrArg List.ofFn
  exact funext fun e => pick_iter hG hd x D [] _ e

end Poly.Matching.Batch
