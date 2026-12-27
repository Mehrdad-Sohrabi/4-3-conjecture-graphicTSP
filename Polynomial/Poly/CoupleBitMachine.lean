import Poly.CoupleBitLaw

/-!
# End-to-end bit-vector list computation on a decomposition

No precomputed laws at the internal nodes are part of the input.
Balancing every join follows from the leaf marginals and the semantics
of the cut labels. The output length is bounded by the sum of the
lengths at the leaves.
-/

namespace Poly.Coupling.Stack.Bits

inductive Interface (j : Code) (p q : Law Vector) (n m : ℕ) : Prop where
  | none (hl : j.1.2 = []) (hr : j.2 = [])
  | pair (i k : ℕ) (hi : i < n) (hk : k < m) (hl : j.1.2 = [i]) (hr : j.2 = [k])
  | triple (l r : Vector → Fin 3) (hl : Hub p n j.1.2 l) (hr : Hub q m j.2 r)

theorem Interface.same {j : Code} {p q : Law Vector} {n m : ℕ}
    (h : Interface j p q n m) (hp : BitLaw p n) (hq : BitLaw q m) :
    balanced j p q := by
  cases h with
  | none hl hr => exact disjoint hp hq hl hr
  | pair i k hi hk hl hr => exact two hp hq i k hi hk hl hr
  | triple _ _ hl hr => exact three hp hq hl hr

/-- A postfix tape with well-formed leaves, interfaces and position lists. -/
inductive ReadyTape : Tape Code Vector → ℕ → Prop where
  | base {n : ℕ} (p : Law Vector) (hp : BitLaw p n) : ReadyTape [(none,p)] n
  | join {a b : Tape Code Vector} {n m : ℕ} (j : Code)
      (ha : ReadyTape a n) (hb : ReadyTape b m)
      (hs : Interface j (evaluate a) (evaluate b) n m)
      (hw : ∀ i ∈ j.1.1, i < n+m) :
      ReadyTape (a ++ b ++ [(some j,empty)]) j.1.1.length

/-- Internal instructions carry an empty law. -/
def leafRows (t : Tape Code Vector) := (t.map (fun a => a.2.cells.length)).sum

theorem certified {t : Tape Code Vector} {n : ℕ} (h : ReadyTape t n) :
    Compiled op t (evaluate t) ∧ BitLaw (evaluate t) n ∧
      (evaluate t).cells.length ≤ leafRows t := by
  induction h with
  | base p hp =>
    have h : Compiled op [(none,p)] p := .base _ hp.valid
    have he : evaluate [(none,p)] = p := h.correct modest
    rw [he]
    exact ⟨h,hp,by simp [leafRows]⟩
  | @join a b n m j _ _ hs hw ha hb =>
    have hsame := hs.same ha.2.1 hb.2.1
    have h := Compiled.join j ha.1 hb.1 hsame
    have he : evaluate (a ++ b ++ [(some j,empty)]) =
        merge (op j) (evaluate a) (evaluate b) := h.correct modest
    rw [he]
    refine ⟨h,merge_law ha.2.1 hb.2.1 hsame hw,?_⟩
    have hsp := (correct ha.2.1.valid hb.2.1.valid hsame).sparse
    rw [merge,Law.length_map]
    have hh : leafRows (a ++ b ++ [(some j,empty)]) = leafRows a + leafRows b := by
      simp [leafRows,empty]
    rw [hh]
    exact (Nat.le_succ _).trans (hsp.trans (Nat.add_le_add ha.2.2 hb.2.2))

theorem ready_tape_result {t : Tape Code Vector} {n : ℕ} (h : ReadyTape t n) :
    Valid (evaluate t) ∧ (evaluate t).cells.length ≤ leafRows t ∧
      (∀ z ∈ (evaluate t).cells, z.value.length = n) ∧
      ∀ i < n, (evaluate t).prob (bit i) true = 2/3 := by
  obtain ⟨_,hb,hl⟩ := certified h
  exact ⟨hb.valid,hl,hb.width,hb.marg⟩

end Poly.Coupling.Stack.Bits
