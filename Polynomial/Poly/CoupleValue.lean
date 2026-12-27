import Poly.CoupleBitMachine
import Poly.CoupleGraph

/-!
# Propagation of the cycle budget on the postfix tape

The only estimates are at leaves. At a join, state compatibility and the
integer equation for the physical cycle counts give exact additivity.
-/
namespace Poly.Coupling.Stack.Bits
open Poly.Splits

variable {a b : Tape Code Vector} {m n : ℕ} {j : Code}
    {p q : Law Vector} {L R C : Vector → ℕ} {u v w : ℕ}

def terms (j : Code) (p q : Law Vector) := couple (op j).left (op j).right p q

def DropRule (j : Code) (p q : Law Vector)
    (L R C : Vector → ℕ) (drop : Vector → Bool) :=
  ∀ z ∈ (terms j p q).cells, C ((op j).splice z.value) + (if drop z.value.1 then 1 else 0) =
    L z.value.1 + R z.value.2

theorem add_value (hp : BitLaw p n) (hq : BitLaw q m) (hi : balanced j p q)
    {drop : Vector → Bool} (hs : DropRule j p q L R C drop)
    (hc : (w : ℚ) + 6 * p.prob drop true = u + (v:ℚ) + 4) :
    potential w (merge (op j) p q) C = potential u p L + potential v q R := by
  have h := correct hp.valid hq.valid hi
  have he : (merge (op j) p q).mean (fun x => (C x : ℚ)) + p.prob drop true =
      p.mean (fun x => (L x : ℚ)) + q.mean (fun y => (R y : ℚ)) := by
    rw [merge,Law.mean_map,Law.prob_mean,← h.mean_fst,← h.mean_fst (fun x => (L x : ℚ)),
      ← h.mean_snd,← Law.mean_add,← Law.mean_add]
    refine Law.mean_congr _ fun z hz => ?_
    have ht := hs z hz
    split <;> rename_i h' <;> simp only [h',ite_true,add_zero] at ht ⊢ <;> exact_mod_cast ht
  unfold potential
  linarith

/-- A genuine two-edge split supplies the drop rule for the evaluator
from the component equation on labelled factors, not an estimate. -/
theorem two_rule {V W : Type} {E D : Vector → Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [∀ z, Fintype (E z)] [∀ z, Fintype (D z)]
    (X : Side Vector V E) (Y : Side Vector W D)
    (hp : BitLaw p n) (hq : BitLaw q m)
    {i k : ℕ} (hi : i < n) (hk : k < m)
    (hl : j.1.2 = [i]) (hr : j.2 = [k])
    (hx : ∀ a, fromRows p.cells a → X.Complete (bit i) a)
    (hy : ∀ b, fromRows q.cells b → Y.Complete (bit k) b)
    (hout : ∀ z ∈ (terms j p q).cells,
      C ((op j).splice z.value) = X.splicedCount Y (bit i) z.value) :
    DropRule j p q (X.virtualCount (bit i)) (Y.virtualCount (bit k)) C (bit i) := by
  have h := correct hp.valid hq.valid (two hp hq i k hi hk hl hr)
  intro z hz
  obtain ⟨ha,hb,he⟩ := h.compatible z hz
  have he' : bit i z.value.1 = bit k z.value.2 := by
    have h' := key_eq.mp he
    simpa [hl,hr,read,bit] using h'
  rw [hout z hz]
  exact (X.splice_two Y z.value he' (hx _ ha) (hy _ hb)).2

theorem three_rule {V W : Type} {E D : Vector → Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [∀ z, Fintype (E z)] [∀ z, Fintype (D z)]
    (X : Side Vector V E) (Y : Side Vector W D)
    (hp : BitLaw p n) (hq : BitLaw q m) (h : balanced j p q)
    (hx : ∀ a, fromRows p.cells a → (X.cap a).Factor)
    (hy : ∀ b, fromRows q.cells b → (Y.cap b).Factor)
    (hout : ∀ z ∈ (terms j p q).cells,
      C ((op j).splice z.value) = X.joinedCount Y z.value) :
    DropRule j p q X.hubCount Y.hubCount C (fun _ => true) := by
  have hu := correct hp.valid hq.valid h
  intro z hz
  obtain ⟨ha,hb,_⟩ := hu.compatible z hz
  rw [hout z hz]
  exact (X.splice_three Y z.value (hx _ ha) (hy _ hb)).2

end Poly.Coupling.Stack.Bits
