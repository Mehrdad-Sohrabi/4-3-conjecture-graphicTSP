import Gap.CircleAttach

/-!
# A safe stem for a split set of incidences

Separate selected incidences from one vertex and insert an edge between
the two copies. The stem is safe if a component outside the vertex meets
both groups. Connectivity outside the vertex is expressed by a cut test.
-/

namespace Gap.Circle.Stem
open Finset Labelled
variable {V E : Type} [DecidableEq V] {a b : E → V} {v : V} {P : E → Bool}

def Touch (a b : E → V) (v : V) (e : E) (u : V) :=
  (a e = v ∧ b e = u) ∨ (b e = v ∧ a e = u)

def Outside (a b : E → V) (v i j : V) : Prop :=
  ∀ S : Finset V, (∀ e, a e ≠ v → b e ≠ v → (a e ∈ S ↔ b e ∈ S)) → (i ∈ S ↔ j ∈ S)

def Safe (a b : E → V) (v : V) (P : E → Bool) : Prop :=
  ∃ e f i j, P e = true ∧ P f = false ∧ Touch a b v e i ∧ Touch a b v f j ∧
    Outside a b v i j

def move (v : V) (P : E → Bool) (a : E → V) (e : E) :=
  if a e = v ∧ P e then none else some (a e)

def start (v : V) (P : E → Bool) (a : E → V) : Option E → Option V
  | none => none
  | some e => move v P a e

def stop (v : V) (P : E → Bool) (b : E → V) : Option E → Option V
  | none => some v
  | some e => move v P b e

theorem split_loopless (v : V) (P : E → Bool) (hl : ∀ e, a e ≠ b e) :
    ∀ e, start v P a e ≠ stop v P b e := by
  rintro (_|e)
  · simp [start,stop]
  · have hh := hl e
    simp only [start,stop,move]
    split_ifs <;> grind

variable [Fintype V]

private theorem cross (hl : ∀ e, a e ≠ b e) (hs : Safe a b v P)
    (S : Finset (Option V)) (h : ¬(none ∈ S ↔ some v ∈ S)) :
    ∃ e, move v P a e ∈ S ↔ move v P b e ∉ S := by
  by_contra hn
  have same (e : E) : move v P a e ∈ S ↔ move v P b e ∈ S := by
    by_contra h'
    exact hn ⟨e,by tauto⟩
  obtain ⟨e,f,i,j,he,hf,hie,hjf,hout⟩ := hs
  let T := univ.filter fun u => some u ∈ S
  have ht (u : V) : u ∈ T ↔ some u ∈ S := by simp [T]
  have ho : some i ∈ S ↔ some j ∈ S := by
    rw [← ht,← ht]
    apply hout
    intro d ha hb
    rw [ht,ht]
    simpa [move,ha,hb] using same d
  have hi : none ∈ S ↔ some i ∈ S := by
    have hd := hl e
    have hh := same e
    unfold move at hh
    rcases hie with ⟨ha,hb⟩|⟨hb,ha⟩ <;> split_ifs at hh <;> grind
  have hj : some v ∈ S ↔ some j ∈ S := by
    have hh := same f
    simp only [move,hf,Bool.false_eq_true,and_false,ite_false] at hh
    rcases hjf with ⟨ha,hb⟩|⟨hb,ha⟩ <;> grind
  exact h ((hi.trans ho).trans hj.symm)

theorem split_bridgeless (hl : ∀ e, a e ≠ b e) (h : noBridge a b) (hs : Safe a b v P) :
    noBridge (start v P a) (stop v P b) := by
  intro S d hd hd'
  by_cases hcopy : none ∈ S ↔ some v ∈ S
  · let T := univ.filter fun u => some u ∈ S
    have old (g : E → V) (e : E) : move v P g e ∈ S ↔ g e ∈ T := by
      simp only [T,mem_filter,mem_univ,true_and,move]
      split
      · next h' => rw [h'.1]; exact hcopy
      · rfl
    cases d with
    | none => exact (hd' (hcopy.mp hd)).elim
    | some e =>
      obtain ⟨f,hf,hcross⟩ := h T e ((old a e).mp hd) (fun he => hd' ((old b e).mpr he))
      refine ⟨some f,fun h' => hf (Option.some.inj h'),?_⟩
      change move v P a f ∈ S ↔ move v P b f ∉ S
      rwa [old,old]
  · cases d with
    | none =>
      obtain ⟨e,he⟩ := cross hl hs S hcopy
      exact ⟨some e,by simp,he⟩
    | some e =>
      refine ⟨none,by simp,?_⟩
      change none ∈ S ↔ some v ∉ S
      tauto

variable [Fintype E]

omit [Fintype V] in
lemma child_count (v : V) (P : E → Bool) (a b : E → V) (B : Option E → Bool) :
    (((inc (start v P a) (stop v P b) none).filter fun e => B e).card) =
      (B none).toNat + (((inc a b v).filter fun e => P e ∧ B (some e)).card) := by
  simp only [inc,card_filter,sum_filter,Fintype.sum_option]
  congr 1
  · cases h : B none <;> simp [start,stop]
  · refine sum_congr rfl fun e _ => ?_
    simp only [start,stop,move]
    split_ifs <;> grind

omit [Fintype V] in
lemma child_deg (v : V) (P : E → Bool) (a b : E → V) :
    (inc (start v P a) (stop v P b) none).card = 1 + ((inc a b v).filter fun e => P e).card := by
  simpa using child_count v P a b (fun _ => true)

omit [Fintype V] in
theorem saturated_pair [DecidableEq E] {e f : E} (hne : e ≠ f)
    (hpair : (inc a b v).filter (fun d => P d) = {e,f})
    (B : Option E → Bool)
    (hsat : (inc (start v P a) (stop v P b) none).card = 3 →
      ((inc (start v P a) (stop v P b) none).filter fun d => B d).card = 2) :
    Saturated (B (some e)) (B (some f)) (B none) := by
  have h := hsat (by rw [child_deg,hpair,card_pair hne])
  rw [child_count,← filter_filter,hpair,card_filter,sum_insert (by simpa using hne),
    sum_singleton] at h
  unfold Saturated
  cases h₁ : B (some e) <;> cases h₂ : B (some f) <;> cases h₃ : B none <;>
    simp [h₁,h₂,h₃] at h ⊢

omit [Fintype V] in
lemma parent_count (v : V) (P : E → Bool) (a b : E → V) (B : Option E → Bool) :
    (((inc (start v P a) (stop v P b) (some v)).filter fun e => B e).card) =
      (B none).toNat + (((inc a b v).filter fun e => ¬ P e ∧ B (some e)).card) := by
  simp only [inc,card_filter,sum_filter,Fintype.sum_option]
  congr 1
  · cases h : B none <;> simp [start,stop]
  · refine sum_congr rfl fun e _ => ?_
    simp only [start,stop,move]
    split_ifs <;> grind

omit [Fintype V] in
lemma elsewhere (B : Option E → Bool) {u : V} (hu : u ≠ v) :
    ((inc (start v P a) (stop v P b) (some u)).filter fun e => B e).card =
      ((inc a b u).filter fun e => B (some e)).card := by
  simp only [inc,card_filter,sum_filter,Fintype.sum_option]
  have hnone : ¬ (start v P a none = some u ∨ stop v P b none = some u) := by simp [start,stop,hu.symm]
  rw [ite_eq_right hnone,zero_add]
  refine sum_congr rfl fun e _ => ?_
  simp only [start,stop,move]
  split_ifs <;> grind

omit [Fintype V] in
/-- After reidentifying the copies, the two ends of the stem cancel. -/
theorem project (B : Option E → Bool)
    (heven : ∀ u, Even (((inc (start v P a) (stop v P b) u).filter fun e => B e).card)) :
    ∀ i, Even (((inc a b i).filter fun e => B (some e)).card) := by
  intro i
  by_cases hi : i = v
  · subst i
    have h₁ := heven none
    have h₂ := heven (some v)
    rw [child_count,Nat.even_iff] at h₁
    rw [parent_count,Nat.even_iff] at h₂
    have hm := card_filter_add_card_filter_not (s:=(inc a b v).filter fun e => B (some e))
      (fun e => P e = true)
    rw [filter_filter,filter_filter] at hm
    have h : ((inc a b v).filter fun e => P e ∧ B (some e)).card +
        ((inc a b v).filter fun e => ¬ P e ∧ B (some e)).card =
        ((inc a b v).filter fun e => B (some e)).card := by
      simpa only [and_comm] using hm
    rw [Nat.even_iff]
    omega
  · rw [← elsewhere (P:=P) B hi]
    exact heven _

end Gap.Circle.Stem
