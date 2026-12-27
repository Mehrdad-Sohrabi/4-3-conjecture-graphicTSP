import Poly.CoupleValue

/-!
# Accounting for a full two-cut and three-cut decomposition

A leaf is charged a certified lower bound on its potential, typically
zero or two. Internal nodes are supplied only the equations on integer
cycle counts, as given by `two_rule` and `three_rule` on labelled factors.
-/

namespace Poly.Coupling.Stack.Bits
variable {a b : Tape Code Vector} {m n : ℕ} {j : Code}

def concat (a b : Tape Code Vector) (j : Code) :=
  a ++ b ++ [(some j,empty)]

theorem evaluate_concat (ha : ReadyTape a n) (hb : ReadyTape b m)
    (hs : balanced j (evaluate a) (evaluate b)) :
    evaluate (concat a b j) = merge (op j) (evaluate a) (evaluate b) :=
  (Compiled.join j (certified ha).1 (certified hb).1 hs).correct modest

inductive Charged : Tape Code Vector → ℕ → ℕ → (Vector → ℕ) → ℚ → Prop where
  | leaf {n v : ℕ} {C : Vector → ℕ} {slack : ℚ} (p : Law Vector) (hp : BitLaw p n)
      (hs : slack ≤ potential v p C) : Charged [(none,p)] n v C slack
  | pair {a b : Tape Code Vector} {n m u v : ℕ} {x y : ℚ}
      {L R C : Vector → ℕ} {i k : ℕ} (j : Code)
      (ha : Charged a n u L x) (hb : Charged b m v R y)
      (hi : i < n) (hk : k < m) (hl : j.1.2 = [i]) (hr : j.2 = [k])
      (hw : ∀ r ∈ j.1.1, r < n+m)
      (hs : DropRule j (evaluate a) (evaluate b) L R C (bit i)) :
      Charged (concat a b j) j.1.1.length (u+v) C (x+y)
  | triple {a b : Tape Code Vector} {n m u v w : ℕ} {x y : ℚ}
      {L R C : Vector → ℕ} {l r : Vector → Fin 3} (j : Code)
      (ha : Charged a n u L x) (hb : Charged b m v R y)
      (hn : u+v = w+2)
      (hl : Hub (evaluate a) n j.1.2 l) (hr : Hub (evaluate b) m j.2 r)
      (hw : ∀ i ∈ j.1.1, i < n+m)
      (hs : DropRule j (evaluate a) (evaluate b) L R C (fun _ => true)) :
      Charged (concat a b j) j.1.1.length w C (x+y)

theorem Charged.sound {t : Tape Code Vector} {u : ℕ} {C : Vector → ℕ} {x : ℚ}
    (h : Charged t n u C x) :
    ReadyTape t n ∧ x ≤ potential u (evaluate t) C := by
  induction h with
  | leaf p hp hs =>
    have hh : Compiled op [(none,p)] p := .base p hp.valid
    exact ⟨.base p hp,by rw [show evaluate [(none,p)] = p from hh.correct modest]; exact hs⟩
  | @pair a b n m u v x y L R C i k j _ _ hi hk hl hr hw hs ha hb =>
    have hI : Interface j (evaluate a) (evaluate b) n m := .pair i k hi hk hl hr
    have hp := (certified ha.1).2.1
    have hq := (certified hb.1).2.1
    have he := hI.same hp hq
    refine ⟨.join j ha.1 hb.1 hI hw,?_⟩
    rw [evaluate_concat ha.1 hb.1 he,add_value (u:=u) (v:=v) hp hq he hs]
    · exact add_le_add ha.2 hb.2
    rw [hp.marg i hi,Nat.cast_add]
    ring
  | @triple a b n m u v w x y L R C l r j _ _ hn hl hr hw hs ha hb =>
    have hI : Interface j (evaluate a) (evaluate b) n m := .triple l r hl hr
    have hp := (certified ha.1).2.1
    have hq := (certified hb.1).2.1
    have he := hI.same hp hq
    refine ⟨.join j ha.1 hb.1 hI hw,?_⟩
    rw [evaluate_concat ha.1 hb.1 he,add_value (u:=u) (v:=v) hp hq he hs]
    · exact add_le_add ha.2 hb.2
    have hv : (u:ℚ) + v = w + 2 := by exact_mod_cast hn
    simp only [Law.prob_mean,ite_true,hp.valid.mean_const]
    linarith

end Poly.Coupling.Stack.Bits
