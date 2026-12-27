import Poly.BipolarRoute

/-! # Two labelled arms from bipolar numbering
An arm follows the first edge improving the bipolar rank in its
prescribed direction. We retain every physical edge of the arm.
-/
namespace Poly.Plain
open Poly.Layout Poly.Pathway GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Task := Pathway.Input × Bool
abbrev ETa := encPair EPath encBool
abbrev ArmState := ℕ × Table
abbrev ESt := encPair encUnary ET

def level (t : Task) (i : ℕ) : ℕ :=
  if t.2 then t.1.1.2.length - Bipolar.rank t.1.1 i else Bipolar.rank t.1.1 i

def exits (t : Task) (i : ℕ) :=
  t.1.2.filter fun a => (a.2.1 == i || a.2.2 == i) &&
    decide (level t (other i a) < level t i)

def next (t : Task) (s : ArmState) : ArmState :=
  let l := exits t s.1
  let z := l.headD default
  if l.isEmpty then s else (other s.1 z,z :: s.2)

def walk (t : Task) (x : ℕ) (a : Link) := ((next t)^[t.1.1.2.length] (x,[a])).2

variable {α : Type} {e : α ↪ List Bool} {p : α → Task} {x : α → ℕ} {z : α → Link}

@[fun_prop] theorem level_time (hp : ComputableInPolyTime p e ETa)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun i => level (p i) (x i)) e encUnary := by
  unfold level
  fun_prop

@[fun_prop] theorem exits_time (hp : ComputableInPolyTime p e ETa)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun i => exits (p i) (x i)) e ET := by
  unfold exits
  fun_prop

theorem next_time : ComputableInPolyTime (fun i : Task × ArmState => next i.1 i.2)
    (encPair ETa ESt) ESt := by
  unfold next ESt
  dsimp only
  fun_prop

theorem growth (t : Task) (s : ArmState) :
    (ESt (next t s)).length ≤ (ESt s).length + (4 * (ETa t).length + 2) := by
  unfold next
  dsimp only
  split
  · omega
  rename_i h
  let z := (exits t s.1).headD default
  have hz : z ∈ t.1.2 := List.mem_of_mem_filter (head_witness _ (by
    change ∃ z, z ∈ exits t s.1
    cases he : exits t s.1 with
    | nil => simp [he] at h
    | cons a as => exact ⟨a,List.mem_cons_self⟩))
  have hz' := (length_le_encList_of_mem EK hz).trans
    ((length_le_encPair_right Bipolar.ED ET t.1).trans (length_le_encPair_left EPath encBool t))
  have hn : (encUnary (other s.1 z)).length ≤ (ETa t).length := by
    unfold other
    split
    · exact (length_le_encPair_right _ _ z.2).trans ((length_le_encPair_right EP EP z).trans hz')
    · exact (length_le_encPair_left _ _ z.2).trans ((length_le_encPair_right EP EP z).trans hz')
  change (ESt (other s.1 z,z::s.2)).length ≤ _
  simp only [ESt,ET,ETa,EK,length_encPair,encList_cons,List.length_append,length_frame] at hn hz' ⊢
  omega

theorem walk_time : ComputableInPolyTime
    (fun i : Task × ℕ × Link => walk i.1 i.2.1 i.2.2)
    (encPair ETa (encPair encUnary EK)) ET := by
  let ei := encPair ETa (encPair encUnary EK)
  refine ComputableInPolyTime.snd' (iterateWith_of_bounded_growth (par:=Prod.fst)
    (count:=fun i : Task × ℕ × Link => i.1.1.1.2.length)
    (init:=fun i => (i.2.1,[i.2.2])) (step:=next)
    (fst _ _) (by fun_prop) (by fun_prop) next_time
    (growth:=fun i => 4 * (ei i).length + 2)
    (((PolyBounded.const 4).mul .self).add (.const 2)) ?_)
  intro i s
  have : (ETa i.1).length ≤ (ei i).length := length_le_encPair_left _ _ i
  exact (growth _ _).trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 4 this) 2) _)

end Poly.Plain
