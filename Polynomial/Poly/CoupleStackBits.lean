import Poly.CoupleStackTime

/-!
# Joins of stored bit vectors on a single multi-tape machine

An instruction consists of three index lists. The first reads the
parent vector from the concatenation of the children. The others read
the agreed boundary state from each child. Indices may be reordered
and repeated. For example a virtual edge bit can be copied twice to
the two physical crossing positions. Empty boundary lists implement
disjoint union. The same evaluator handles all tree shapes and sizes.
-/
namespace Poly.Coupling.Stack.Bits
open Poly.Splits Machine GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Vector := List Bool
abbrev Code := (List ℕ × List ℕ) × List ℕ
abbrev E := encList encBool
abbrev I := encList encUnary
abbrev U := encPair (encPair I I) I

def read (indices : List ℕ) (x : Vector) := indices.map (fun i => x.getD i false)
def key (indices : List ℕ) (x : Vector) := serial E (read indices x)

def op (j : Code) : Join Vector where
  left := key j.1.2
  right := key j.2
  splice := fun xy => read j.1.1 (xy.1 ++ xy.2)

theorem key_eq {i j : List ℕ} {x y : Vector} :
    key i x = key j y ↔ read i x = read j y :=
  (serial_inj E).eq_iff

theorem read_time : ComputableInPolyTime (fun z : List ℕ × Vector => read z.1 z.2)
    (encPair I E) E := by
  refine mapWithInput (f:=fun (z : List ℕ × Vector) i => getDB z.2 i) (fst _ _) ?_
  exact getDB' ((snd _ _).comp (fst _ _)) (snd _ _)

theorem key_time : ComputableInPolyTime (fun z : List ℕ × Vector => key z.1 z.2)
    (encPair I E) encNat := (serial_time E).comp read_time

theorem procedures : Procedures op U E := by
  have h := fst U E
  have k := fst U (encPair E E)
  have xs := snd U (encPair E E)
  exact ⟨key_time.comp ((((snd _ _).comp (fst _ _)).comp h).prod (snd _ _)),
    key_time.comp (((snd _ _).comp h).prod (snd _ _)),
    read_time.comp ((((fst _ _).comp (fst _ _)).comp k).prod ((listAppend encBool).comp xs))⟩

theorem width (x : Vector) : (E x).length = 3*x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    unfold E at *
    rw [list_cons,List.length_cons,ih]
    rw [show (encBool b).length = 1 by cases b <;> rfl]
    omega

theorem modest : Modest op U E := by
  intro i x y
  rw [width]
  have h : i.1.1.length ≤ (I i.1.1).length := length_le_length_encList _ _
  simp only [op,read,List.length_map,length_encPair]
  omega

def evaluate (code : Tape Code Vector) := execute op U E code

theorem evaluator_time : ComputableInPolyTime evaluate (encTape U E) (encLaw E) :=
  procedures.execute_time

theorem evaluator_machine : RunsInPolyTime (encTape U E) (encLaw E) evaluate :=
  procedures.machine

theorem evaluates {k : ℕ} {t : Tree k} {W B : ℕ} (q : Task Vector t)
    (h : Ready W B q) (hl : Labeled op q) :
    ∃ code : Tape Code Vector, code.length ≤ 2*k ∧ evaluate code = (Splits.run q).p := by
  obtain ⟨code,hn,hc⟩ := compile q h hl
  exact ⟨code,hn.trans_le t.linear.1,hc.correct modest⟩

end Poly.Coupling.Stack.Bits
