import Poly.Trim

namespace Poly.Trim
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev EL := encList encUnary
abbrev ER := encList EL
abbrev ES := encPair ER (encPair ER EL)
abbrev EP := encPair ER ER
abbrev EI := encPair EP EL

theorem fold_time {A : Type} {e : A ↪ List Bool} (f : A → List ℕ → ℕ → List ℕ)
    (ht : ComputableInPolyTime (fun p : (A × List ℕ) × ℕ => f p.1.1 p.1.2 p.2)
      (encPair (encPair e EL) encUnary) EL)
    (hs : ∀ a s i, (f a s i).Sublist s) :
    ComputableInPolyTime (fun x : A × List ℕ => x.2.foldl (f x.1) x.2)
      (encPair e EL) EL := by
  refine foldl_bounded (step:=f) (fst e EL) (snd _ _) (snd _ _) ht
    (fun x _ s => s.Sublist x.2) (fun _ => List.Sublist.refl _)
    (fun x _ s i _ h => (hs x.1 s i).trans h) 1 1 ?_
  intro x l s _ h
  have h₁ := Prune.length_encList_le_of_sublist encUnary h
  have h₂ := length_le_encPair_right e EL x
  simp only [pow_one,one_mul]
  exact h₁.trans (h₂.trans (Nat.le_succ _))

variable {A : Type} {e : A ↪ List Bool}

@[fun_prop] theorem row_time {a : A → Rows} {i : A → ℕ}
    (ha : ComputableInPolyTime a e ER) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => row (a x) (i x)) e EL :=
  listGetDWithInput ha hi []

@[fun_prop] theorem neighbors_time {a : A → Rows} {i : A → ℕ} {s : A → List ℕ}
    (hs : ComputableInPolyTime s e EL) (ha : ComputableInPolyTime a e ER)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => neighbors (s x) (a x) (i x)) e EL :=
  filterWithInput hs (ComputableInPolyTime.contains ((row_time ha hi).comp (fst _ _)) (snd _ _))

@[fun_prop] theorem pairs_time {a : A → Rows} {s : A → List ℕ}
    (hs : ComputableInPolyTime s e EL) (ha : ComputableInPolyTime a e ER) :
    ComputableInPolyTime (fun x => pairs (s x) (a x)) e ER := by
  unfold pairs ER EL
  fun_prop

@[fun_prop] theorem pick_time {a : A → Rows} {i : A → ℕ} {s : A → List ℕ}
    (hs : ComputableInPolyTime s e EL) (ha : ComputableInPolyTime a e ER)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => pick (s x) (a x) (i x)) e EL :=
  ComputableInPolyTime.ite ((listIsEmpty' _).comp (row_time ha hi))
    (listHeadDWithInput (pairs_time hs ha) (listTakeWithInput hs (const 2)))
    (listTakeWithInput hs (const 1))

theorem peel_time : ComputableInPolyTime
    (fun p : (Rows × List ℕ) × ℕ => peel p.1.1 p.1.2 p.2)
    (encPair (encPair ER EL) encUnary) EL := by
  unfold peel ER EL
  fun_prop

theorem core_time : ComputableInPolyTime core ER EL := by
  exact (fold_time peel peel_time (fun _ _ _ => List.filter_sublist)).comp
    (id'.prod (show ComputableInPolyTime (fun A : Rows => List.range A.length) ER EL by
      unfold ER EL; polytime))

theorem choose_time : ComputableInPolyTime (fun x : SetUp × List ℕ => choose x.1 x.2)
    (encPair ES EL) ER := by
  unfold choose row ES ER EL
  polytime

theorem step_time : ComputableInPolyTime
    (fun p : (SetUp × List ℕ) × ℕ => step p.1.1 p.1.2 p.2)
    (encPair (encPair ES EL) encUnary) EL := by
  have ht := core_time.comp (choose_time.comp (fst (encPair ES EL) encUnary))
  have htest := ComputableInPolyTime.contains ht (snd _ _)
  have hg := ComputableInPolyTime.contains (fst (encPair ES EL) encUnary).fst'.snd'.snd' (snd _ _)
  unfold step
  apply ComputableInPolyTime.ite (bool_and' hg htest)
  · unfold ES ER EL; polytime
  exact (fst _ _).snd'

theorem finish_time : ComputableInPolyTime finish (encPair ES EL) ER := by
  have hs (a : SetUp) (s : List ℕ) (i : ℕ) : (step a s i).Sublist s := by
    unfold step
    split
    · exact List.filter_sublist
    exact List.Sublist.refl _
  exact choose_time.comp ((fst _ _).prod (fold_time step step_time hs))

theorem make_time : ComputableInPolyTime make EI ES := by
  unfold make other EI EP ES ER EL
  dsimp only
  fun_prop

theorem start_time : ComputableInPolyTime start EP EI := by
  unfold start EI EP ER EL
  polytime

theorem run_time : ComputableInPolyTime run EP ER :=
  finish_time.comp ((make_time.prod (snd _ _)).comp start_time)

theorem machine : RunsInPolyTime EP ER run :=
  runsInPolyTime_of_computableInPolyTime run_time

end Poly.Trim
