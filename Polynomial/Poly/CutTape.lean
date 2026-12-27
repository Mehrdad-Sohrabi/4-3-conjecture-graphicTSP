import Poly.CutShape
import Poly.CutTime

/-! # Building the entire postfix split tree

In each pass all remaining splittable pieces are replaced in place by their
two children and a join instruction. The original parent label and shore
are carried in each join record, retaining the full tree for verification.
-/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits

abbrev Entry := (MGraph × Ids) × Bool × Wire
abbrev Script := List Entry
abbrev recordCode := encPair (encPair encMGraph E) (encPair encBool U)
abbrev tapeCode := encList recordCode

def job (G : MGraph) : Entry := ((G,[]),false,([],[]),[])
def join (G : MGraph) (S : Ids) : Entry := ((G,S),true,wire G S)

def expand (a : Entry) : Script :=
  let G := a.1.1
  let S := pick G
  if a.2.1 || (options G).isEmpty then [a]
  else [job (child G S true),job (child G S false),join G S]

def pass (u : Script) := u.flatMap expand

def build (G : MGraph) (k : ℕ) := pass^[k] [job G]

def tree (G : MGraph) := build G G.card

theorem pick_time : ComputableInPolyTime pick encMGraph E :=
  headD' [] options_time

theorem job_time : ComputableInPolyTime job encMGraph recordCode :=
  (id'.prod (const [])).prod (const _)

theorem expand_time : ComputableInPolyTime expand recordCode tapeCode := by
  have hg := (fst (encPair encMGraph E) (encPair encBool U)).fst'
  have hs := pick_time.comp hg
  have hj := (hg.prod hs).prod ((const (encOut:=encBool) true).prod (wire_time hg hs))
  have hl := job_time.comp (child_time hg hs (const true))
  have hr := job_time.comp (child_time hg hs (const false))
  have hh := bool_or.comp ((snd _ (encPair encBool U)).fst'.prod (isEmpty' (options_time.comp hg)))
  exact ComputableInPolyTime.ite hh (cons' id' (const []))
    (cons' hl (cons' hr (cons' hj (const []))))

theorem pass_time : ComputableInPolyTime pass tapeCode tapeCode :=
  flatMapWithInput id' (expand_time.comp (snd _ _))

theorem pass_append (u v : Script) (n : ℕ) :
    pass^[n] (u ++ v) = pass^[n] u ++ pass^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',
      Function.iterate_succ_apply']; simp [pass]

theorem fixed_join (G : MGraph) (S : Ids) (n : ℕ) :
    pass^[n] [join G S] = [join G S] :=
  Function.iterate_fixed (by simp [pass,expand,join]) _

theorem stop {G : MGraph} (h : options G = []) (n : ℕ) :
    build G n = [job G] :=
  Function.iterate_fixed (by simp [pass,expand,job,h]) _

theorem branch {G : MGraph} (h : options G ≠ []) (n : ℕ) :
    build G (n+1) = build (child G (pick G) true) n ++
      build (child G (pick G) false) n ++ [join G (pick G)] := by
  have hh : pass [job G] = [job (child G (pick G) true)] ++
      [job (child G (pick G) false)] ++ [join G (pick G)] := by
    simp [pass,expand,job,h]
  unfold build
  rw [Function.iterate_succ_apply,hh,pass_append,pass_append,fixed_join]

theorem length_build (G : MGraph) (n : ℕ) (hn : 2 ≤ G.card) :
    (build G n).length ≤ Tree.potential G.card := by
  induction n generalizing G with
  | zero => change 1 ≤ _; unfold Tree.potential; split <;> omega
  | succ n ih =>
    by_cases h : options G = []
    · rw [stop h]; simp only [List.length_singleton]; unfold Tree.potential; split <;> omega
    have hp := picked h
    have hh := hp.shape
    rw [branch h,List.length_append,List.length_append,List.length_singleton]
    exact (Nat.add_le_add_right (Nat.add_le_add (ih _ (by omega)) (ih _ (by omega))) _).trans hp.cost

end Poly.Cut
