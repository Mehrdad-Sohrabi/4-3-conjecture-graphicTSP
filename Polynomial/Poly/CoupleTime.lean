import Poly.CoupleSize

/-!
# Turing-machine polynomial time for exact rational list coupling

The two lists may have different denominators. Input lengths include
the binary representations of all row tags, numerators and denominators.
-/

namespace Poly.Coupling.Machine
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

theorem loop_time : ComputableInPolyTime
    (fun i : Input => advance^[rounds i] (i,[])) encIn encState := by
  have h₁ : ComputableInPolyTime rounds encIn encUnary := by
    unfold rounds encIn
    polytime
  have h₂ : ComputableInPolyTime (fun i : Input => (i,([] : Output))) encIn encState :=
    id'.prod (const [])
  refine iterate_bounded (step:=fun _ s => advance s) (par:=id) id' h₁ h₂
    (advance_time.comp (snd encIn encState))
    (fun i k s => Limit (encIn i).length k s) ?_ (fun _ _ _ _ => preserve) 12 2 ?_
  · intro x
    exact ⟨le_rfl,by simp [encOut]⟩
  exact fun x k s hk hs => limit_size (hk.trans (rounds_le x)) hs

theorem greedy_time : ComputableInPolyTime
    (fun i : Input => (greedy Prod.fst Prod.fst i.1 i.2).rows) encIn encOut := by
  have h : ComputableInPolyTime code encIn encOut :=
    (snd encIn encOut).comp loop_time
  exact (funext code_eq) ▸ h

def encLaw {α : Type} (e : α ↪ List Bool) : Law α ↪ List Bool where
  toFun p := encPair encNat (encList (encCell e)) (p.den,p.cells)
  inj' x y h := by
    have := (encPair encNat (encList (encCell e))).injective h
    cases x
    cases y
    simpa using this

abbrev encL := encLaw encTag
abbrev encP := encLaw (encPair encTag encTag)

theorem law_parts {α : Type} {e : α ↪ List Bool} :
    ComputableInPolyTime (fun p : Law α => (p.den,p.cells))
      (encLaw e) (encPair encNat (encList (encCell e))) := .of_eq (fun _ => rfl)

theorem law_make {α : Type} {e : α ↪ List Bool} :
    ComputableInPolyTime (fun p : ℕ × Rows α => Law.mk p.1 p.2)
      (encPair encNat (encList (encCell e))) (encLaw e) := .of_eq (fun _ => rfl)

theorem scale_time : ComputableInPolyTime
    (fun x : ℕ × Rows Tag => scale x.1 x.2) (encPair encNat (encList encR)) (encList encR) := by
  unfold scale encR
  polytime

theorem couple_time : ComputableInPolyTime
    (fun x : Law Tag × Law Tag => couple Prod.fst Prod.fst x.1 x.2)
    (encPair encL encL) encP := by
  have hl := law_parts.comp (fst encL encL)
  have hr := law_parts.comp (snd encL encL)
  have dl := (fst _ _).comp hl
  have dr := (fst _ _).comp hr
  have l := scale_time.comp (dr.prod ((snd _ _).comp hl))
  have r := scale_time.comp (dl.prod ((snd _ _).comp hr))
  exact law_make.comp ((binary_mul' dl dr).prod (greedy_time.comp (l.prod r)))

theorem couple_machine : RunsInPolyTime (encPair encL encL) encP
    (fun x : Law Tag × Law Tag => couple Prod.fst Prod.fst x.1 x.2) :=
  runsInPolyTime_of_computableInPolyTime couple_time

end Poly.Coupling.Machine
