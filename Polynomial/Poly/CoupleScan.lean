import Poly.CoupleBoundary

/-!
# Local witness compression after the last use of the internal marginals

One pass for each requested state, retaining the earliest minimum-cost
occurrence. No minimization over objects outside the supplied list is used.
-/

namespace Poly.Coupling
variable {α σ : Type} [DecidableEq σ]

def better (cost : α → ℕ) (a : α) : Option α → Option α
  | none => some a
  | some b => if cost a ≤ cost b then some a else some b

/-- The second projection counts comparisons with the requested state. -/
def scan (state : α → σ) (cost : α → ℕ) (s : σ) : Rows α → Option α × ℕ
  | [] => (none,0)
  | x :: xs =>
    let tail := scan state cost s xs
    (if state x.value = s then better cost x.value tail.1 else tail.1,tail.2+1)

def Best (state : α → σ) (cost : α → ℕ) (s : σ) (xs : Rows α) (a : α) : Prop :=
  fromRows xs a ∧ state a = s ∧ ∀ z ∈ xs, state z.value = s → cost a ≤ cost z.value

theorem scan_steps (state : α → σ) (cost : α → ℕ) (s : σ) (xs : Rows α) :
    (scan state cost s xs).2 = xs.length := by
  induction xs <;> simp_all [scan]

theorem scan_spec (state : α → σ) (cost : α → ℕ) (s : σ) (xs : Rows α) :
    match (scan state cost s xs).1 with
    | none => ∀ z ∈ xs, state z.value ≠ s
    | some a => Best state cost s xs a := by
  induction xs with
  | nil => simp [scan]
  | cons z zs ih =>
    have old (a) (hb : Best state cost s zs a)
        (he : state z.value = s → cost a ≤ cost z.value) : Best state cost s (z :: zs) a := by
      obtain ⟨⟨u,hu,rfl⟩,ha,h⟩ := hb
      exact ⟨⟨u,List.mem_cons_of_mem _ hu,rfl⟩,ha,by simpa using And.intro he h⟩
    have fresh (he : state z.value = s) (hh : ∀ u ∈ zs, state u.value = s → cost z.value ≤ cost u.value) :
        Best state cost s (z :: zs) z.value :=
      ⟨⟨z,by simp,rfl⟩,he,by simpa only [List.forall_mem_cons] using And.intro (fun _ => le_rfl) hh⟩
    rw [scan]
    cases h : (scan state cost s zs).1 with
    | none =>
      rw [h] at ih
      by_cases he : state z.value = s
      · simpa only [he,ite_true,h,better] using
          fresh he (fun u hu h' => (ih u hu h').elim)
      simp only [he,ite_false,h]
      simpa using And.intro he ih
    | some a =>
      rw [h] at ih
      by_cases he : state z.value = s
      · by_cases ht : cost z.value ≤ cost a
        · simpa only [he,ite_true,h,better,ht] using
            fresh he (fun u hu h' => ht.trans (ih.2.2 _ hu h'))
        simpa only [he,ite_true,h,better,ht,ite_false] using old a ih (fun _ => by omega)
      simpa only [he,ite_false,h] using old a ih (fun h' => (he h').elim)

variable {state : α → σ} {cost : α → ℕ} {p : Law α} {s : σ}

theorem scan_exists (cost : α → ℕ) (h : 0 < p.prob state s) :
    ∃ a, (scan state cost s p.cells).1 = some a ∧ Best state cost s p.cells a := by
  have hi : 0 < score (indicator state s) p.cells := by
    by_contra! hn
    simp [Law.prob,Nat.eq_zero_of_le_zero hn] at h
  obtain ⟨u,y,v,he,hy,_⟩ := probe_found hi
  have hf := scan_spec state cost s p.cells
  cases ha : (scan state cost s p.cells).1 with
  | none =>
    rw [ha] at hf
    exact (hf y (by rw [he];simp) hy).elim
  | some a =>
    rw [ha] at hf
    exact ⟨a,rfl,hf⟩

def fee (state : α → σ) (cost : α → ℕ) (p : Law α) (s : σ) : ℕ :=
  ((scan state cost s p.cells).1.map cost).getD 0

theorem fee_le (state : α → σ) (cost : α → ℕ) {z : Cell α} (hz : z ∈ p.cells) :
    fee state cost p (state z.value) ≤ cost z.value := by
  have hs := scan_spec state cost (state z.value) p.cells
  unfold fee
  cases h : (scan state cost (state z.value) p.cells).1 with
  | none => simp
  | some a =>
    rw [h] at hs
    exact hs.2.2 _ hz rfl

/-- The price of keeping one minimum row per state is at most the initial
mean, even when zero-probability states are absent from the table. -/
theorem fee_mean [Fintype σ] (p : Law α) (state : α → σ) (cost : α → ℕ) :
    ∑ s, p.prob state s * (fee state cost p s : ℚ) ≤ p.mean (fun a => (cost a : ℚ)) := by
  rw [← p.decompose state (fun s => (fee state cost p s : ℚ))]
  refine p.mean_mono fun z hz => ?_
  exact_mod_cast fee_le state cost hz

def table (state : α → σ) (cost : α → ℕ) (p : Law α) (states : List σ) :=
  states.map (fun s => (s,scan state cost s p.cells))

theorem table_steps (state : α → σ) (cost : α → ℕ) (p : Law α) (states : List σ) :
    ((table state cost p states).map (fun e => e.2.2)).sum = states.length * p.cells.length := by
  induction states with
  | nil => simp [table]
  | cons s ss ih =>
    simp only [table,List.map_cons,List.sum_cons,scan_steps,List.length_cons] at *
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem table_hit (cost : α → ℕ) {states : List σ} (hs : s ∈ states) (hp : 0 < p.prob state s) :
    ∃ a, (s,some a,p.cells.length) ∈ table state cost p states ∧
      Best state cost s p.cells a ∧ fee state cost p s = cost a := by
  obtain ⟨a,h,ha⟩ := scan_exists cost hp
  refine ⟨a,List.mem_map.mpr ⟨s,hs,?_⟩,ha,by simp [fee,h]⟩
  exact Prod.ext rfl (Prod.ext h (scan_steps _ _ _ _))

end Poly.Coupling
