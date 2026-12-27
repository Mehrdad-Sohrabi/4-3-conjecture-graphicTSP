import Poly.CoupleTracked

/-!
# Small leaves

A triple edge has the uniform distribution on its three two-factors.
A cycle component uses the two all-or-none outcomes. Both are given
explicitly, with constant support and binary denominator three.
-/
namespace Poly.Coupling.Stack.Bits

def triple : Law Vector :=
  ⟨3,[⟨[false,true,true],1⟩,⟨[true,false,true],1⟩,⟨[true,true,false],1⟩]⟩

theorem triple_law : BitLaw triple 3 := by
  constructor
  · exact ⟨by decide, by simp [Positive,triple],by decide⟩
  · simp [triple]
  intro i hi
  interval_cases i <;> norm_num [Law.prob,triple,indicator,bit,List.getD_eq_getElem?_getD]

theorem triple_leaf : Charged [(none,triple)] 3 2 (fun _ => 1) 0 := by
  refine .leaf triple triple_law ?_
  rw [potential,triple_law.valid.mean_const]
  norm_num

def cycle (n : ℕ) : Law Vector :=
  ⟨3,[⟨List.replicate n false,1⟩,⟨List.replicate n true,2⟩]⟩

theorem cycle_law (n : ℕ) : BitLaw (cycle n) n := by
  constructor
  · exact ⟨by simp [cycle],by simp [Positive,cycle],rfl⟩
  · simp [cycle]
  intro i hi
  simp [Law.prob,cycle,indicator,bit,List.getD_eq_getElem?_getD,hi]

/-- An executable check with distinct first matching rows and split mass. -/
example : (evaluate [(none,cycle 1),(none,triple),(some (([0,2,3],[0]),[0]),empty)]).cells =
    [⟨[false,true,true],3⟩,⟨[true,false,true],3⟩,⟨[true,true,false],3⟩] := by
  let j : Code := (([0,2,3],[0]),[0])
  have h : Compiled op [(none,cycle 1),(none,triple),(some j,empty)]
      (merge (op j) (cycle 1) triple) :=
    .join j (.base _ (cycle_law 1).valid) (.base _ triple_law.valid)
      (two (j:=j) (cycle_law 1) triple_law 0 0 (by decide) (by decide) rfl rfl)
  rw [show evaluate [(none,cycle 1),(none,triple),(some j,empty)] =
      merge (op j) (cycle 1) triple from h.correct modest]
  rfl

end Poly.Coupling.Stack.Bits
