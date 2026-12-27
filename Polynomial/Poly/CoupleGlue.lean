import Poly.CoupleCycles

/-! # Exact marginals and the additive potential at a splice -/
namespace Poly.Coupling
variable {α β γ σ : Type} [DecidableEq σ]
    {p : Law (Fragment α σ)} {q : Law (Fragment β σ)}

abbrev Fits (p : Law (Fragment α σ)) (q : Law (Fragment β σ)) :=
  Certificate Fragment.state Fragment.state p q

def joined (gate : Gates σ γ) (p : Law (Fragment α σ)) (q : Law (Fragment β σ)) :=
  (couple Fragment.state Fragment.state p q).map (splice gate)

theorem joined_valid (gate : Gates σ γ) (h : Fits p q) : Valid (joined gate p q) :=
  h.valid.map (splice gate)

theorem joined_bound (gate : Gates σ γ) (h : Fits p q) :
    (joined gate p q).cells.length + 1 ≤ p.cells.length + q.cells.length := by
  rw [joined,Law.length_map]
  exact h.sparse

def potential (n : ℕ) (p : Law α) (cycles : α → ℕ) : ℚ :=
  n + 4 - 6 * p.mean (fun x => (cycles x : ℚ))

theorem joined_mean (gate : Gates σ γ) (h : Fits p q) :
    (joined gate p q).mean (fun x => (x.length : ℚ)) +
      p.mean (fun x => if (gate x.state).isSome then 1 else 0) =
    p.mean (fun x => (x.cycles gate : ℚ)) + q.mean (fun y => (y.cycles gate : ℚ)) := by
  rw [joined,Law.mean_map,← h.mean_fst,← h.mean_fst (fun x => (x.cycles gate : ℚ)),
    ← h.mean_snd,← Law.mean_add,← Law.mean_add]
  refine Law.mean_congr _ fun z hz => ?_
  have hc := splice_count gate z.value (h.compatible z hz).2.2
  split <;> rename_i hh <;> simp only [hh,ite_true,add_zero] at hc ⊢ <;>
    exact_mod_cast hc

theorem two_add {p : Law (Fragment α Bool)} {q : Law (Fragment β Bool)}
    (hp : Valid p) (hq : Valid q)
    (hl : p.prob Fragment.state true = 2/3) (hr : q.prob Fragment.state true = 2/3)
    (m n : ℕ) :
    potential (m+n) (joined twoGates p q) List.length =
      potential m p (Fragment.cycles twoGates) + potential n q (Fragment.cycles twoGates) := by
  have h : Fits p q := two_cut_law hp hq (hl.trans hr.symm)
  have hm := joined_mean twoGates h
  have he : p.mean (fun x => if (twoGates x.state).isSome then 1 else 0) = 2/3 := by
    rw [← hl,Law.prob_mean]
    exact p.mean_congr (fun x _ => by cases x.value.state <;> rfl)
  rw [he] at hm
  unfold potential
  push_cast
  linarith

theorem three_add {p : Law (Fragment α (Fin 3))} {q : Law (Fragment β (Fin 3))}
    (hp : Valid p) (hq : Valid q)
    (hl : ∀ i, p.prob (spoke Fragment.state i) true = 2/3)
    (hr : ∀ i, q.prob (spoke Fragment.state i) true = 2/3)
    {m n r : ℕ} (hn : m+n = r+2) :
    potential r (joined threeGates p q) List.length =
      potential m p (Fragment.cycles threeGates) + potential n q (Fragment.cycles threeGates) := by
  have h : Fits p q := three_cut_law hp hq hl hr
  have hm := joined_mean threeGates h
  simp only [three_active,ite_true,hp.mean_const] at hm
  have he : (m : ℚ) + n = r + 2 := by exact_mod_cast hn
  unfold potential
  linarith

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def appears (e : α) (x : List (List α)) : Bool := decide (e ∈ x.flatten)

def localBit (gate : Gates σ γ) (e : α) (x : Fragment α σ) : Bool :=
  decide (e ∈ x.labels gate)

theorem joined_left (gate : Gates σ γ) (h : Fits p q) (a : α) :
    (joined gate p q).prob (appears (markL a)) true = p.prob (localBit gate a) true := by
  rw [Law.prob_mean,joined,Law.mean_map,Law.prob_mean,← h.mean_fst]
  refine Law.mean_congr _ fun z _ => ?_
  simp only [appears,localBit,decide_eq_true_eq,mem_splice_left]

theorem joined_right (gate : Gates σ γ) (h : Fits p q) (b : β) :
    (joined gate p q).prob (appears (markR b)) true = q.prob (localBit gate b) true := by
  rw [Law.prob_mean,joined,Law.mean_map,Law.prob_mean,← h.mean_snd]
  refine Law.mean_congr _ fun z hz => ?_
  simp only [appears,localBit,decide_eq_true_eq,mem_splice_right _ _ (h.compatible z hz).2.2]

theorem joined_cut (gate : Gates σ γ) (h : Fits p q) (c : γ) :
    (joined gate p q).prob (appears (markC c)) true =
      p.prob (fun x => crosses gate x.state c) true := by
  rw [Law.prob_mean,joined,Law.mean_map,Law.prob_mean,← h.mean_fst]
  refine Law.mean_congr _ fun z _ => ?_
  simp only [appears,decide_eq_true_eq,mem_splice_cut]

theorem joined_marginals (gate : Gates σ γ) (h : Fits p q)
    (hl : ∀ a, p.prob (localBit gate a) true = 2/3)
    (hr : ∀ b, q.prob (localBit gate b) true = 2/3)
    (hc : ∀ c, p.prob (fun x => crosses gate x.state c) true = 2/3)
    (e : Label α β γ) : (joined gate p q).prob (appears e) true = 2/3 := by
  rcases e with a|b|c
  · exact (joined_left gate h a).trans (hl a)
  · exact (joined_right gate h b).trans (hr b)
  exact (joined_cut gate h c).trans (hc c)

end Poly.Coupling
