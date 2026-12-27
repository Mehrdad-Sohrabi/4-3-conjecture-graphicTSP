import Poly.CoupleRun

/-!
# Exact laws with a common denominator

Each input has its own denominator. Coupling first rescales both to the
product denominator. This requires one multiplication per input row,
then all matching and subtraction take place on integers.
-/

namespace Poly.Coupling
variable {α β γ σ : Type}

structure Law (α : Type) where
  den : Nat
  cells : Rows α
  deriving Repr, DecidableEq

structure Valid (p : Law α) : Prop where
  den_pos : 0 < p.den
  positive : Positive p.cells
  mass : total p.cells = p.den

def scale (d : Nat) (xs : Rows α) : Rows α :=
  xs.map (fun x => ⟨x.value,d*x.mass⟩)

@[simp] theorem scale_length (d : Nat) (xs : Rows α) : (scale d xs).length = xs.length := by
  simp [scale]

theorem score_scale (f : α → Nat) (d : Nat) (xs : Rows α) :
    score f (scale d xs) = d * score f xs := by
  induction xs with
  | nil => simp [scale]
  | cons x xs ih =>
    change score f (⟨x.value,d*x.mass⟩ :: scale d xs) = _
    rw [score_cons,score_cons,ih,Nat.mul_add,Nat.mul_assoc]

theorem scale_positive {d : Nat} {xs : Rows α} (hd : 0 < d) (hx : Positive xs) :
    Positive (scale d xs) := by
  intro z hz
  obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hz
  exact Nat.mul_pos hd (hx x hx')

theorem scale_origin {a : α} {d : Nat} {xs : Rows α}
    (h : fromRows (scale d xs) a) : fromRows xs a := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact ⟨x,hx,rfl⟩

/-- Postprocess realizations, for example by splicing virtual-edge pairs.
Distinct input rows are retained even if their images agree. -/
def Law.map (p : Law α) (f : α → β) : Law β :=
  ⟨p.den,p.cells.map (fun x => ⟨f x.value,x.mass⟩)⟩

theorem score_remap (xs : Rows α) (f : α → β) (g : β → Nat) :
    score g (xs.map (fun x => ⟨f x.value,x.mass⟩)) = score (fun a => g (f a)) xs := by
  induction xs <;> simp_all

theorem Law.score_map (p : Law α) (f : α → β) (g : β → Nat) :
    score g (p.map f).cells = score (fun a => g (f a)) p.cells := score_remap _ _ _

@[simp] theorem Law.length_map (p : Law α) (f : α → β) :
    (p.map f).cells.length = p.cells.length := by simp [Law.map]

theorem Valid.map {p : Law α} (h : Valid p) (f : α → β) : Valid (p.map f) := by
  refine ⟨h.den_pos,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact h.positive _ hx
  exact (p.score_map f (fun _ => 1)).trans h.mass

variable [DecidableEq σ]

/-- Equality of state probabilities by exact cross-multiplication. -/
def Same (left : α → σ) (right : β → σ) (p : Law α) (q : Law β) : Prop :=
  ∀ s, q.den * score (indicator left s) p.cells =
    p.den * score (indicator right s) q.cells

def evaluate (left : α → σ) (right : β → σ) (p : Law α) (q : Law β) : Trace (α × β) :=
  greedy left right (scale q.den p.cells) (scale p.den q.cells)

def couple (left : α → σ) (right : β → σ) (p : Law α) (q : Law β) : Law (α × β) :=
  ⟨p.den * q.den,(evaluate left right p q).rows⟩

variable {left : α → σ} {right : β → σ} {p : Law α} {q : Law β}

/-- Even malformed inputs incur at most a quadratic number of state tests. -/
theorem evaluate_bound (left : α → σ) (right : β → σ) (p : Law α) (q : Law β) :
    (evaluate left right p q).rounds ≤ p.cells.length + q.cells.length ∧
    (evaluate left right p q).tests ≤ (p.cells.length + q.cells.length) * q.cells.length := by
  simpa only [evaluate,scale_length] using
    greedy_time left right (scale q.den p.cells) (scale p.den q.cells)

theorem measured (hp : Valid p) (hq : Valid q) (h : Same left right p q) :
    Matched left right (scale q.den p.cells) (scale p.den q.cells) (evaluate left right p q) := by
  apply greedy_correct (scale_positive hq.den_pos hp.positive)
    (scale_positive hp.den_pos hq.positive)
  intro s
  rw [score_scale,score_scale,h]

structure Certificate (left : α → σ) (right : β → σ) (p : Law α) (q : Law β) : Prop where
  valid : Valid (couple left right p q)
  compatible : ∀ z ∈ (couple left right p q).cells,
    fromRows p.cells z.value.1 ∧ fromRows q.cells z.value.2 ∧
    left z.value.1 = right z.value.2
  fst : ∀ f, score (fun z => f z.1) (couple left right p q).cells = q.den * score f p.cells
  snd : ∀ f, score (fun z => f z.2) (couple left right p q).cells = p.den * score f q.cells
  sparse : (couple left right p q).cells.length + 1 ≤ p.cells.length + q.cells.length
  rounds : (evaluate left right p q).rounds = (couple left right p q).cells.length
  tests : (evaluate left right p q).tests ≤
    (p.cells.length + q.cells.length - 1) * q.cells.length
  peak : (evaluate left right p q).peak ≤ p.den * q.den

theorem Valid.nonempty {p : Law α} (h : Valid p) : 0 < p.cells.length := by
  have ht := h.den_pos
  rw [← h.mass] at ht
  cases hs : p.cells with
  | nil => simp [hs] at ht
  | cons => simp

/-- Greedy list coupling, including the sharp additive support estimate. -/
theorem correct (hp : Valid p) (hq : Valid q) (h : Same left right p q) :
    Certificate left right p q := by
  have ht := measured hp hq h
  have s : (evaluate left right p q).rows.length ≤ p.cells.length + q.cells.length - 1 := by
    simpa only [scale_length] using ht.sparse
  have f (g : α → Nat) := (ht.fst g).trans (score_scale _ _ _)
  refine ⟨⟨Nat.mul_pos hp.den_pos hq.den_pos,?_,?_⟩,?_,f,
    fun g => (ht.snd g).trans (score_scale _ _ _),?_,ht.count,?_,?_⟩
  · intro z hz
    exact (ht.support z hz).1
  · exact (f (fun _ => 1)).trans ((congrArg (q.den * ·) hp.mass).trans (Nat.mul_comm _ _))
  · intro z hz
    obtain ⟨_,hl,hr,he⟩ := ht.support z hz
    exact ⟨scale_origin hl,scale_origin hr,he⟩
  · have := hp.nonempty
    change (evaluate left right p q).rows.length + 1 ≤ _
    omega
  · have htest : (evaluate left right p q).tests ≤
        (evaluate left right p q).rounds * q.cells.length := by
      unfold evaluate greedy
      simpa only [scale_length] using
        (run_time left right (p.cells.length + q.cells.length)
          (scale q.den p.cells) (scale p.den q.cells)).2
    rw [ht.count] at htest
    exact Nat.le_trans htest (Nat.mul_le_mul_right _ s)
  · have he : total (scale q.den p.cells) = p.den * q.den :=
      (score_scale (fun _ => 1) _ _).trans
        ((congrArg (q.den * ·) hp.mass).trans (Nat.mul_comm _ _))
    have he' : total (scale p.den q.cells) = p.den * q.den :=
      (score_scale (fun _ => 1) _ _).trans (congrArg (p.den * ·) hq.mass)
    simpa only [he,he',Nat.max_self] using ht.peak

theorem Valid.mass_bound {p : Law α} (hp : Valid p) {z : Cell α} (hz : z ∈ p.cells) :
    z.mass ≤ p.den := by
  rw [← hp.mass]
  exact mass_le_total hz

theorem denominator_bits {a b i j : Nat} (ha : a < 2^i) (hb : b < 2^j) :
    a * b < 2^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt ha))
    (Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by decide)))

/-- The denominator and all numerators used in matching or emitted as
output fit in the sum of the denominator bit budgets. -/
theorem Certificate.bits (h : Certificate left right p q) {i j : Nat}
    (hp : p.den < 2^i) (hq : q.den < 2^j) :
    (couple left right p q).den < 2^(i+j) ∧
    (evaluate left right p q).peak < 2^(i+j) ∧
    ∀ z ∈ (couple left right p q).cells, z.mass < 2^(i+j) := by
  have ht := denominator_bits hp hq
  exact ⟨ht,Nat.lt_of_le_of_lt h.peak ht,
    fun _ hz => Nat.lt_of_le_of_lt (h.valid.mass_bound hz) ht⟩

end Poly.Coupling
