import Gap.Plain

/-! # Projecting one joint parity law through the stems -/
noncomputable section
open Finset
open scoped Classical
namespace Gap.Plain
open Labelled
variable {V : Type} {G : SimpleGraph V} (T : Plain G)

abbrev D := T.P ⊕ ↥T.L
def lift : T.D → T.E
  | .inl v => .inl v
  | .inr e => .inr (.inl e)
def tail (e : T.D) := (T.a (T.lift e)).1
def head (e : T.D) := (T.b (T.lift e)).1

theorem adj : ∀ e, G.Adj (T.tail e) (T.head e) := by
  rintro (v|e)
  · exact T.tree _ v.property
  · exact T.links _ e.property

theorem desc : ∀ e, T.f (T.head e) < T.f (T.tail e) := by
  rintro (v|e)
  · exact T.down _ v.property
  · exact T.jump _ e.property

variable [Fintype V]
theorem project (C : T.E → Bool) (he : ∀ u, Even ((inc T.a T.b u).filter fun e => C e).card)
    (v : V) : Even ((inc T.tail T.head v).filter fun d => C (T.lift d)).card := by
  let N (u : V × Bool) (e : T.E) := if T.a e = u ∨ T.b e = u then
    (if C e then 1 else 0 : ℕ) else 0
  have H (u : V × Bool) : Even (∑ e, N u e) := by
    simpa only [inc,card_filter,sum_filter,N] using he u
  have h := (H (v,false)).add (H (v,true))
  rw [← sum_add_distrib] at h
  have cnt (e : T.E) : N (v,false) e + N (v,true) e =
      (if (T.a e).1 = v then (if C e then 1 else 0 : ℕ) else 0) +
      (if (T.b e).1 = v then (if C e then 1 else 0 : ℕ) else 0) := by
    have hh := T.loopless e
    unfold N
    generalize T.a e = x, T.b e = y at *
    rcases x with ⟨i,(_|_)⟩ <;> rcases y with ⟨j,(_|_)⟩ <;> simp_all only [Prod.mk.injEq]
      <;> grind
  let q (d : T.D) := if T.tail d = v ∨ T.head d = v then
    (if C (T.lift d) then 1 else 0 : ℕ) else 0
  have step (d : T.D) :
      N (v,false) (T.lift d) + N (v,true) (T.lift d) = q d := by
    rw [cnt]
    have := (T.adj d).ne
    unfold q tail head at *
    grind
  have tw (s : T.S) :
      Even (N (v,false) (.inr (.inr s)) + N (v,true) (.inr (.inr s))) := by
    rw [cnt]
    exact ⟨_,rfl⟩
  have eq : (∑ e, (N (v,false) e + N (v,true) e)) =
      (∑ d, q d) + ∑ s : T.S, (N (v,false) (.inr (.inr s)) + N (v,true) (.inr (.inr s))) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
    congr 1
    exact congrArg₂ (· + ·) (sum_congr rfl fun w _ => step (.inl w))
      (sum_congr rfl fun w _ => step (.inr w))
  rw [eq] at h
  have hq := (Nat.even_add.mp h).mpr (even_sum _ fun s _ => tw s)
  simpa only [inc,card_filter,sum_filter,q] using hq

theorem out_degree (v : T.P) (e : ↥T.L) (he : e.val.1 = v.val)
    (h : Child T.p v.val) : (inc T.a T.b (out v.val)).card = 3 := by
  classical
  let s : T.S := ⟨v.val,v.property,h⟩
  have hb (w : V) : T.pin w ≠ out v.val := by
    intro hw
    have hw' : w = v.val := congrArg Prod.fst hw
    subst w
    exact T.pin_ne.mpr ⟨v.property,h⟩ hw
  have eq : inc T.a T.b (out v.val) = {.inl v,.inr (.inl e),.inr (.inr s)} := by
    ext d
    rw [inc,mem_filter]
    rcases d with u|d|u
    · simp [a,b,out,Subtype.ext_iff,pin]
      grind [split]
    · have key : d.val.1 = v.val ↔ d = e := by
        refine ⟨fun hd => Subtype.ext (T.unique _ d.property _ e.property (hd.trans he.symm)),?_⟩
        rintro rfl
        exact he
      simp only [a,b,hb,or_false,mem_univ,true_and,mem_insert,mem_singleton]
      simpa [out] using key
    · simp only [a,b,hb,or_false,mem_univ,true_and,mem_insert,mem_singleton]
      simp [Subtype.ext_iff,out,s]
  rw [eq]
  simp

def reserve : T.D → Bool
  | .inl v => decide (¬ (Child T.p v.val ∧ ∃ e : ↥T.L, e.val.1 = v.val))
  | .inr _ => false

theorem escape (C : T.E → Bool) (hc : ∀ u, (inc T.a T.b u).card = 3 →
    ((inc T.a T.b u).filter fun e => C e).card = 2) (w : V) (hw : w ≠ T.r) :
    ∃ d, T.tail d = w ∧ 0 < copies T.reserve (C ∘ T.lift) d := by
  classical
  let v : T.P := ⟨w,hw⟩
  by_cases h : Child T.p w ∧ ∃ e : ↥T.L, e.val.1 = w
  · obtain ⟨h,e,he⟩ := h
    have hd := T.out_degree v e he h
    by_cases h1 : C (.inl v)
    · exact ⟨.inl v,rfl,by simp [copies,lift,h1]⟩
    by_cases h2 : C (.inr (.inl e))
    · exact ⟨.inr e,he,by simp [copies,lift,h2]⟩
    have hsub : ({.inl v,.inr (.inl e)} : Finset T.E) ⊆
        (inc T.a T.b (out w)).filter (fun d => ¬ C d) := by
      intro d hmem
      simp only [mem_insert,mem_singleton] at hmem
      rcases hmem with rfl|rfl
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,h1⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl (congrArg out he)⟩,h2⟩
    have hl := card_le_card hsub
    rw [card_pair (by simp)] at hl
    have heq := card_filter_add_card_filter_not (s:=inc T.a T.b (out w)) (fun e => C e = true)
    rw [hc _ hd,hd] at heq
    omega
  · have hr : T.reserve (.inl v) = true := decide_eq_true h
    exact ⟨.inl v,rfl,by cases hb : C (.inl v) <;> simp [copies,lift,hr,hb]⟩

end Gap.Plain
