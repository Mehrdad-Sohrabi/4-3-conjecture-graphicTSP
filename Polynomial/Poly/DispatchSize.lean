import Poly.DispatchLoop

/-! # Cubic space bound for the replay data on arbitrary tapes -/
namespace Poly.Layout.Dispatch
open Trim GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

def fitsPatch (n : ℕ) (k : Patch) :=
  (∀ i ∈ k.1, i < n) ∧ k.1.length ≤ n ∧ k.2.1 ≤ n ∧ k.2.2 ≤ n

def safe (n t : ℕ) (a : Tick) :=
  (∀ i ∈ a.1, i < n) ∧ a.1.length ≤ n ∧
  (a.2.1.length ≤ t ∧ ∀ k ∈ a.2.1, fitsPatch n k) ∧
  (a.2.2.length ≤ t ∧ ∀ k ∈ a.2.2, fitsPatch n k)

theorem fits_stamp {j : Job} {a : Tick} {t : ℕ} (ha : safe (order j.1.2) t a) :
    fitsPatch (order j.1.2) (stamp j a) := by
  refine ⟨ha.1,ha.2.1,?_⟩
  unfold stamp ask fetch
  dsimp only
  generalize he : a.2.1.filter _ = l
  cases l with
  | nil => simp
  | cons k ks =>
    have hm : k ∈ a.2.1 := (List.mem_filter.mp (he.symm ▸ (List.mem_cons_self : k ∈ k :: ks))).1
    exact (ha.2.2.1.2 _ hm).2.2

theorem names (d : Record) : (pieces d).length ≤ order d :=
  List.length_range (n:=order d) ▸ (show (pieces d).length ≤ (List.range (order d)).length from
    List.filter_sublist.length_le)

theorem stays {j : Job} {a : Tick} {t : ℕ} (f : Method)
    (ha : safe (order j.1.2) t a) (i : ℕ) :
    safe (order j.1.2) (t+1) (advance f j a i) := by
  have h := ha
  obtain ⟨hv,hl,⟨h₁,h₂⟩,h₃,h₄⟩ := ha
  unfold advance
  split
  · exact ⟨hv,hl,⟨by omega,h₂⟩,by omega,h₄⟩
  dsimp only
  refine ⟨fun i hi => hv i (List.mem_filter.mp hi).1,List.filter_sublist.length_le.trans hl,
    ?_,by simpa using h₃,?_⟩
  · unfold register
    split
    · rename_i ht
      simp only [Bool.and_eq_true,task] at ht
      refine ⟨by simpa using h₁,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hh
      · exact ⟨fun i hi => List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hi).1).1,
          List.filter_sublist.length_le.trans (names _),(of_decide_eq_true ht.1.2).le,(of_decide_eq_true ht.2).le⟩
      exact h₂ k hh
    exact ⟨Nat.le_succ_of_le h₁,h₂⟩
  intro k hk
  rcases List.mem_cons.mp hk with rfl|hk
  · exact fits_stamp h
  exact h₄ k hk

theorem size_aux {n : ℕ} {l : Bank} (hl : l.length ≤ n) (hk : ∀ k ∈ l, fitsPatch n k) :
    (EBank l).length ≤ n * (2*(2*(n*(2*n+1))+1+(2*n+1+n))+1) := by
  refine length_encList_le' EChange l ?_ hl
  intro k h
  obtain ⟨hv,hl,hx,hy⟩ := hk k h
  have hh := length_encList_unary_le k.1 (fun i hi => (hv i hi).le) hl
  simp only [EChange,EL,EP,length_encPair,length_encUnary]
  omega

theorem size_bound {n t : ℕ} {a : Tick} (ht : t ≤ n) (h : safe n t a) :
    (ETick a).length ≤ 64 * (n+1)^3 := by
  obtain ⟨hv,hl,⟨h₁,h₂⟩,h₃,h₄⟩ := h
  have hA := length_encList_unary_le a.1 (fun i hi => (hv i hi).le) hl
  have hB := size_aux (h₁.trans ht) h₂
  have hC := size_aux (h₃.trans ht) h₄
  simp only [ETick,EL,length_encPair]
  nlinarith [Nat.zero_le (n^3)]

theorem order_le (j : Job) : order j.1.2 ≤ (EJob j).length := by
  have h := length_le_length_encList EL j.1.2.1.1.1.1
  simp only [EJob, EI,Block.Matrix.encInstance,ERecord,EO,Trim.EI,Trim.EP,ER,length_encPair]
  unfold order
  omega

theorem replay_time {f : Method} (hf : ComputableInPolyTime f EIS EAns) :
    ComputableInPolyTime (replay f) EJob EBank := by
  have hi : ComputableInPolyTime (fun j : Job => drive f j (init j) (pieces j.1.2)) EJob ETick := by
    refine foldl_bounded (step:=advance f) (id' (encIn:=EJob))
      (pieces_time (fst EI encUnary).snd') init_time (advance_time hf)
      (fun j l a => safe (order j.1.2) l.length a) ?_ ?_ 64 3 ?_
    · intro j
      exact ⟨fun i hi => List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hi).1).1,
        List.filter_sublist.length_le.trans (names _),by simp [init]⟩
    · intro j l a i _ ha
      simpa only [List.length_append,List.length_singleton] using stays f ha i
    intro j l a hl ha
    exact (size_bound (hl.length_le.trans (names _)) ha).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (order_le j) 1) _))
  exact listReverseWithInput hi.snd'.snd'

theorem replay_machine {f : Method} (hf : ComputableInPolyTime f EIS EAns) :
    RunsInPolyTime EJob EBank (replay f) := runsInPolyTime_of_computableInPolyTime (replay_time hf)

end Poly.Layout.Dispatch
