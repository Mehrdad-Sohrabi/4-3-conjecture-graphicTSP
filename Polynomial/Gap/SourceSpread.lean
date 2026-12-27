import Gap.SourceSharedWiring

/-! Replace the internal labels of one member by parallel triples.
Each parity bit can be encoded by three bits of marginal 2/3. Thus
the exterior law yields an ordinary all-label law on the enlarged
graph, keeping every original incidence at every other member. -/
noncomputable section
namespace Gap.Source.Spread
open Finset Slots Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {a b : E → V} {S : Finset V}

abbrev Inner (a b : E → V) (S : Finset V) := {e // a e ∈ S ∧ b e ∈ S}
abbrev Label (a b : E → V) (S : Finset V) := E ⊕ (Inner a b S × Bool)
abbrev Toss := Fin 3 × Bool

def origin : Label a b S → E := Sum.elim id (fun x => x.1.val)
def start (a b : E → V) (S : Finset V) : Label a b S → V := a ∘ origin
def stop (a b : E → V) (S : Finset V) : Label a b S → V := b ∘ origin

def paint (t : Toss) (k : Fin 3) (z : Bool) : Bool :=
  if z then t.2 || decide (t.1 = k) else decide (t.1 ≠ k)

def sample (a b : E → V) (S : Finset V) (B : E → Bool) (t : Toss) : Label a b S → Bool
  | .inl e => if a e ∈ S ∧ b e ∈ S then paint t 0 (B e) else B e
  | .inr (e,f) => paint t (if f then 1 else 2) (B e.val)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma loopless (S : Finset V) (hl : ∀ e, a e ≠ b e) :
    ∀ d, start a b S d ≠ stop a b S d := fun d => hl (origin d)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma safe (S : Finset V) (hb : noBridge a b) : noBridge (start a b S) (stop a b S) := by
  intro T d hd he
  obtain ⟨e,hn,ht⟩ := hb T (origin d) hd he
  exact ⟨.inl e,fun h => hn (congrArg origin h),ht⟩

lemma average (k : Fin 3) (z : Bool) (w : ℝ) :
    ∑ t : Toss, (if paint t k z then w / 6 else 0) = w * (2/3) := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  fin_cases k <;> cases z <;> norm_num [Fintype.sum_bool,paint] <;> ring

lemma parity (t : Toss) (z : Bool) :
    Even ((if z then 1 else 0 : ℕ) + (if paint t 0 z then 1 else 0) +
      ((if paint t 1 z then 1 else 0) + (if paint t 2 z then 1 else 0))) := by
  rw [Nat.even_iff]
  revert t z
  decide

omit [Fintype V] [DecidableEq E] in
lemma counts (B : E → Bool) (t : Toss) (P : E → Prop) [DecidablePred P] :
    Even ((univ.filter fun e => P e ∧ B e).card +
      (univ.filter fun e => P (origin e) ∧ sample a b S B t e).card) := by
  rw [card_filter,card_filter,Fintype.sum_sum_type,← add_assoc,← sum_add_distrib,
    Fintype.sum_prod_type]
  let g := fun e : E =>
    (if P e ∧ B e then 1 else 0 : ℕ) +
    (if P e ∧ sample a b S B t (.inl e) then 1 else 0)
  let T := univ.filter fun e => a e ∈ S ∧ b e ∈ S
  change Even ((∑ e, g e) + _)
  rw [← sum_add_sum_compl T,add_right_comm]
  apply Even.add
  · rw [sum_subtype T (p:=fun e => a e ∈ S ∧ b e ∈ S) (by simp [T]),← sum_add_distrib]
    apply even_sum
    intro e _
    rw [Fintype.sum_bool]
    by_cases h : P e.val
    · simpa [g,h,origin,sample,e.property] using parity t (B e.val)
    simp [g,h,origin]
  apply even_sum
  intro e he
  have hn : ¬(a e ∈ S ∧ b e ∈ S) := by simpa [T] using he
  simp [g,sample,hn]

omit [Fintype V] [DecidableEq E] in
lemma chosen_even (B : E → Bool) (t : Toss) (v : V) (hv : Even (chosen a b B v)) :
    Even (chosen (start a b S) (stop a b S) (sample a b S B t) v) := by
  have hh := counts (a:=a) (b:=b) (S:=S) B t (fun e => a e = v ∨ b e = v)
  rw [chosen,inc,filter_filter] at hv ⊢
  exact (Nat.even_add.mp hh).mp hv

omit [Fintype V] [DecidableEq E] in
lemma bill_even (B : E → Bool) (t : Toss) (v : V) :
    Even (Accounts.bill a b S B v + Accounts.bill (start a b S) (stop a b S) S
      (sample a b S B t) v) := by
  rw [Accounts.bill,Accounts.bill,inc,inc,filter_filter,filter_filter]
  simp only [← and_assoc]
  exact counts (a:=a) (b:=b) (S:=S) B t (fun e => (a e = v ∨ b e = v) ∧ a e ∈ S)

omit [DecidableEq E] in
lemma localize {G : SimpleGraph V} {rank : V → ℕ} {m : V → V → ℕ} {B : E → Bool}
    (h : Local G a b S ∅ rank B m) (t : Toss) :
    Local G (start a b S) (stop a b S) S ∅ rank (sample a b S B t) m := by
  refine ⟨h.symm,h.host,?_,h.escape⟩
  intro v
  exact Nat.even_add.mpr ((Nat.even_add.mp (h.parity v)).trans (Nat.even_add.mp (bill_even B t v)))

end Gap.Source.Spread
