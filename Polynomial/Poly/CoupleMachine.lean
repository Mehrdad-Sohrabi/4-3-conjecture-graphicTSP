import Poly.CoupleLaw
import GraphicTSP.Found.PolyTime.Basic
import GraphicTSP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! # A binary-mass multi-tape implementation of greedy coupling

A tag consists of the computed state and a row identifier. Both are
binary naturals, as are all masses. There is no validity promise required
for the machine's running time.
-/

namespace Poly.Coupling.Machine
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Tag := ℕ × ℕ
abbrev Input := Rows Tag × Rows Tag
abbrev Output := Rows (Tag × Tag)
abbrev State := Input × Output

def encCell {α : Type} (enc : α ↪ List Bool) : Cell α ↪ List Bool where
  toFun x := encPair enc encNat (x.value,x.mass)
  inj' x y h := by
    have := (encPair enc encNat).injective h
    cases x
    cases y
    simpa using this

abbrev encTag := encPair encNat encNat
abbrev encR := encCell encTag
abbrev encO := encCell (encPair encTag encTag)
abbrev encIn := encPair (encList encR) (encList encR)
abbrev encOut := encList encO
abbrev encState := encPair encIn encOut

def advance (s : State) : State :=
  match s.1.1 with
  | [] => s
  | x :: xs =>
    match (probe Prod.fst x.value.1 s.1.2).1 with
    | none => s
    | some (y,ys) =>
      let m := min x.mass y.mass
      ((spend x xs m,spend y ys m),s.2 ++ [⟨(x.value,y.value),m⟩])

def marked (key : ℕ) (ys : Rows Tag) := (ys.map (fun y => y.value.1)).idxOf key

def found (key : ℕ) (ys : Rows Tag) :=
  let j := marked key ys
  match ys.drop j with
  | [] => none
  | y::zs => some (y,ys.take j ++ zs)

theorem found_eq (key : ℕ) (ys : Rows Tag) :
    found key ys = (probe Prod.fst key ys).1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y.value.1 = key
    · simp [marked,found,probe,h]
    have he : marked key (y :: ys) = marked key ys + 1 := by
      simp [marked,h]
    rw [probe,ite_eq_right h]
    dsimp only
    rw [← ih]
    unfold found
    rw [he]
    simp only [List.drop_succ_cons,List.take_succ_cons]
    cases ys.drop (marked key ys) <;> rfl

def front (xs : Rows Tag) : Cell Tag := xs.headD ⟨(0,0),0⟩

def stage (s : State) : State :=
  let x := front s.1.1
  let j := marked x.value.1 s.1.2
  let zs := s.1.2.drop j
  let y := front zs
  let m := if x.mass ≤ y.mass then x.mass else y.mass
  if s.1.1.isEmpty then s else
  if zs.isEmpty then s else
  ((spend x s.1.1.tail m,spend y (s.1.2.take j ++ zs.tail) m),
    s.2 ++ [⟨(x.value,y.value),m⟩])

theorem stage_eq (s : State) : stage s = advance s := by
  obtain ⟨⟨xs,ys⟩,out⟩ := s
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [stage,advance,← found_eq,found,front,List.headD_cons]
    obtain ⟨zs,hz⟩ : ∃ zs, ys.drop (marked x.value.1 ys) = zs := ⟨_,rfl⟩
    cases zs <;> simp [hz,min_def]

def rounds (i : Input) := i.1.length + i.2.length
def code (i : Input) := ((advance^[rounds i]) (i,[])).2

theorem iterate_eq (n : ℕ) (i : Input) (out : Output) :
    ((advance^[n]) (i,out)).2 =
      out ++ (run Prod.fst Prod.fst n i.1 i.2).rows := by
  induction n generalizing i out with
  | zero => simp [run]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨⟨⟩ | ⟨x,xs⟩,ys⟩ := i
    · change ((advance^[n]) (([],ys),out)).2 = _
      rw [ih]
      cases n <;> simp [run]
    simp only [advance,run]
    cases h : probe Prod.fst x.value.1 ys with
    | mk opt k =>
      cases opt with
      | none =>
        rw [ih]
        cases n <;> simp [run,h]
      | some z =>
        obtain ⟨y,zs⟩ := z
        rw [ih]
        simp

theorem code_eq (i : Input) : code i = (greedy Prod.fst Prod.fst i.1 i.2).rows := by
  simp [code,iterate_eq,greedy,rounds]

end Poly.Coupling.Machine
