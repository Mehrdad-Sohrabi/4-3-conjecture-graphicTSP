import Poly.CoupleTime
import Poly.CoupleWitness
import GraphicTSP.Found.PolyTime.Search

/-!
# Deterministic polynomial time for postprocessing the local lists

For any encoded row type, given procedures for extracting the state
and binary cost, compression is itself a polynomial-time operation.
The equality with `argminBy` includes the first-hit tie-breaking rule.
-/

namespace Poly.Coupling.Machine
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
variable {α β σ : Type} [DecidableEq σ] {enc : α ↪ List Bool} {input : β ↪ List Bool}
  {encS : σ ↪ List Bool} {state : α → σ} {cost : α → ℕ}

theorem scan_eq (state : α → σ) (cost : α → ℕ) (s : σ) (xs : Rows α) :
    (scan state cost s xs).1 =
      Search.argminBy cost ((xs.map Cell.value).filter (fun a => decide (state a = s))) := by
  unfold Search.argminBy
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    by_cases hz : state z.value = s
    · simp only [scan,hz,ite_true,List.map_cons,List.filter_cons,decide_true,List.argmin_cons,ih]
      cases (List.argmin cost ((zs.map Cell.value).filter (fun a => decide (state a = s)))) with
      | none => rfl
      | some a =>
        simp only [better]
        split_ifs <;> first | rfl | omega
    simp [scan,hz,ih]

theorem scan_time (hs : ComputableInPolyTime state enc encS)
    (hc : ComputableInPolyTime cost enc encNat)
    {xs : β → Rows α} {s : β → σ}
    (hxs : ComputableInPolyTime xs input (encList (encCell enc)))
    (hk : ComputableInPolyTime s input encS) :
    ComputableInPolyTime (fun b => (scan state cost (s b) (xs b)).1) input (encOption enc) := by
  simp only [scan_eq]
  refine Search.argminBy' (key:=fun _ => cost) ?_ (hc.comp (snd _ _)) binary_lt
  refine filterWithInput (test:=fun b a => decide (state a = s b)) ?_ ?_
  · exact mapWithInput (f:=fun _ => Cell.value) hxs (value_time (snd _ _))
  exact (hs.comp (snd _ _)).decide_eq' (hk.comp (fst _ _))

theorem cells_time {x : β → Law α} (hx : ComputableInPolyTime x input (encLaw enc)) :
    ComputableInPolyTime (fun b => (x b).cells) input (encList (encCell enc)) :=
  (snd _ _).comp (law_parts.comp hx)

theorem table_time (hs : ComputableInPolyTime state enc encS)
    (hc : ComputableInPolyTime cost enc encNat) :
    ComputableInPolyTime (fun b : Law α × List σ => table state cost b.1 b.2)
      (encPair (encLaw enc) (encList encS))
      (encList (encPair encS (encPair (encOption enc) encUnary))) := by
  rw [show (fun b : Law α × List σ => table state cost b.1 b.2) =
      (fun b => b.2.map (fun s => (s,(scan state cost s b.1.cells).1,b.1.cells.length))) from by
    funext b
    unfold table
    apply List.map_congr_left
    exact fun s _ => Prod.ext rfl (Prod.ext rfl (scan_steps _ _ _ _))]
  refine mapWithInput (snd _ _) ?_
  have h := cells_time ((fst (encLaw enc) (encList encS)).comp
    (fst _ encS))
  exact (snd _ _).prod ((scan_time hs hc h (snd _ _)).prod ((length_list _).comp h))

theorem join_opt {γ : Type} {encG : γ ↪ List Bool}
    {x : β → Option α} {y : β → Option γ}
    (hx : ComputableInPolyTime x input (encOption enc))
    (hy : ComputableInPolyTime y input (encOption encG)) :
    ComputableInPolyTime (fun b => do
        let a ← x b
        let c ← y b
        return (a,c)) input (encOption (encPair enc encG)) := by
  have h := optionElimWithInput (body:=fun b a => (y b).map (fun c => (a,c))) hx
    (const none) (optionMapWithInput (f:=fun (p : β × α) c => (p.2,c))
      (hy.comp (fst _ _)) (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  convert h using 1
  funext b
  cases x b <;> cases y b <;> rfl

theorem dummy_time {state : α → Bool}
    (hs : ComputableInPolyTime state enc encBool)
    (hc : ComputableInPolyTime cost enc encNat) :
    ComputableInPolyTime (fun p => dummy p state cost) (encLaw enc)
      (encOption (encPair enc enc)) := by
  exact join_opt (scan_time hs hc (cells_time id') (const false))
    (scan_time hs hc (cells_time id') (const true))

theorem hub_time {state : α → Fin 3} {encI : Fin 3 ↪ List Bool}
    (hs : ComputableInPolyTime state enc encI)
    (hc : ComputableInPolyTime cost enc encNat) :
    ComputableInPolyTime (fun p => hub p state cost) (encLaw enc)
      (encOption (encPair enc (encPair enc enc))) := by
  have h (s : Fin 3) : ComputableInPolyTime
      (fun p => (scan state cost s p.cells).1) (encLaw enc) (encOption enc) :=
    scan_time hs hc (cells_time id') (const s)
  convert join_opt (h 0) (join_opt (h 1) (h 2)) using 1
  funext p
  unfold hub
  cases (scan state cost 0 p.cells).1 <;> cases (scan state cost 1 p.cells).1 <;>
    cases (scan state cost 2 p.cells).1 <;> rfl

end Poly.Coupling.Machine
