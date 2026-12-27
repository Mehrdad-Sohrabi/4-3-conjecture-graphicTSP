import Poly.TrimFlood

namespace Poly.Trim
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev EA := encPair (encPair encUnary encUnary) encBool
abbrev ET := encList EA
abbrev EX := encPair ER encUnary
abbrev EJ := encPair EX ET

theorem wave_time : ComputableInPolyTime
    (fun x : (Flood × List Arc) × Arc => wave x.1.1 x.1.2 x.2)
    (encPair (encPair EJ ET) EA) ET := by
  unfold wave move seed EJ EX ET EA ER EL
  fun_prop

theorem close_time : ComputableInPolyTime close EJ ET := by
  refine foldl_bounded (step:=wave) id' (snd _ _) (const []) wave_time
    (fun x _ s => s.Sublist x.2) (fun _ => List.nil_sublist _)
    (fun _ _ _ _ _ _ => List.filter_sublist) 1 1 ?_
  intro x l s _ h
  have h₁ := Prune.length_encList_le_of_sublist EA h
  have h₂ := length_le_encPair_right EX ET x
  simp only [pow_one,one_mul]
  exact h₁.trans (h₂.trans (Nat.le_succ _))

variable {A : Type} {e : A ↪ List Bool}

@[fun_prop] theorem spread_time {a : A → Rows} {w : A → ℕ}
    (ha : ComputableInPolyTime a e ER) (hw : ComputableInPolyTime w e encUnary) :
    ComputableInPolyTime (fun x => spread (a x) (w x)) e ET := by
  have ht : ComputableInPolyTime (fun B : Rows => space B.length) ER ET := by
    unfold space tag ER ET EA EL; polytime
  exact close_time.comp ((ha.prod hw).prod (ht.comp ha))

@[fun_prop] theorem pool_time {a : A → Rows} {h : A → List ℕ} {i : A → ℕ}
    (ha : ComputableInPolyTime a e ER) (hh : ComputableInPolyTime h e EL)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => pool (a x) (h x) (i x)) e EL := by
  unfold pool EL
  fun_prop

@[fun_prop] theorem bump_time {a : A → Rows} {h : A → List ℕ} {i j : A → ℕ}
    (ha : ComputableInPolyTime a e ER) (hh : ComputableInPolyTime h e EL)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => bump (a x) (h x) (i x) (j x)) e encRat := by
  have hp := pool_time ha hh hi
  have hw := spread_time ha (listHeadDWithInput hp (const 0))
  have ht : ComputableInPolyTime (fun x => tag (i x) (j x) true) e EA :=
    (hi.prod hj).prod (const true)
  have neg : ComputableInPolyTime Bool.not encBool encBool := by fun_prop
  exact ComputableInPolyTime.ite (bool_or' ((listIsEmpty' _).comp hp)
    (neg.comp (ComputableInPolyTime.contains (row_time ha hi) hj))) (const 0)
      (ComputableInPolyTime.ite (ComputableInPolyTime.contains hw ht) (const _) (const _))

end Poly.Trim
