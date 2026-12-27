import Gap.EarRank
import Gap.AccountsTerminal
import Gap.AccountsSites
import Gap.CircleAll

/-! # Expanding the selected labels to the physical graph

Every internal edge has one canonical label. A selected intermember
edge is oriented by rank, breaking the tie on the reserved edge of a
two-center ear by its original orientation.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Labelled Accounts Missing Contraction
open scoped Classical
variable {V : Type} [Fintype V] {M G : SimpleGraph V}

structure Wiring (M G : SimpleGraph V) where
  labels : Finset (Edge M G)
  rank : Member M → ℕ
  host : M ≤ G
  solid : noBridge (startF (Ear.host M G) labels) (stopF (Ear.host M G) labels)

namespace Wiring
variable (X : Wiring M G)

abbrev Wire := Plan.Interior M ⊕ ↥X.labels

def level (i : V) := X.rank (part M i)

def start (e : ↥X.labels) :=
  if X.rank (left e.val) < X.rank (right e.val) then e.val.val.2 else e.val.val.1

def stop (e : ↥X.labels) :=
  if X.rank (left e.val) < X.rank (right e.val) then e.val.val.1 else e.val.val.2

def a : X.Wire → V := Sum.elim (fun e => e.val.1) X.start
def b : X.Wire → V := Sum.elim (fun e => e.val.2) X.stop

abbrev endpoints : Ends V X.Wire := ⟨X.a,X.b⟩
abbrev insideAt [DecidableEq V] (A : Member M) (v : V) := Missing.inner X.a X.b (fiber A) v
abbrev outs [DecidableEq V] (A : Member M) := outgoing X.a X.b (fiber A)

lemma original (e : ↥X.labels) :
    X.endpoints.joins (.inr e) e.val.val.1 e.val.val.2 := by
  simp only [Ends.joins,a,b,Sum.elim_inr,start,stop]
  split <;> simp

lemma directed (e : ↥X.labels) :
    (Ear.host M G).joins e.val (part M (X.start e)) (part M (X.stop e)) := by
  by_cases h : X.rank (left e.val) < X.rank (right e.val) <;>
    simp [start,stop,h,Ear.host,Ends.joins] <;> simp [left,right]

lemma unequal (e : ↥X.labels) : part M (X.start e) ≠ part M (X.stop e) := by
  have he := X.directed e
  have hn : (Ear.host M G).a e.val ≠ (Ear.host M G).b e.val := Contraction.loopless _
  unfold Ends.joins at he
  grind

lemma lower (e : ↥X.labels) : X.level (X.stop e) ≤ X.level (X.start e) := by
  by_cases h : X.rank (left e.val) < X.rank (right e.val)
  · simp only [level,start,stop,ite_eq_left h]; exact h.le
  simp only [level,start,stop,ite_eq_right h]; exact le_of_not_gt h

lemma external {e : Edge M G} (he : e ∈ X.labels) {u v : Member M}
    (h : (Ear.host M G).joins e u v) (hr : X.rank v < X.rank u) :
    part M (X.start ⟨e,he⟩) = u ∧ part M (X.stop ⟨e,he⟩) = v := by
  have hl := X.lower ⟨e,he⟩
  have hh := X.directed ⟨e,he⟩
  unfold level at hl
  unfold Ends.joins at h hh
  grind

lemma physical (e : X.Wire) : G.Adj (X.a e) (X.b e) := by
  cases e with
  | inl e => exact X.host e.property.1.1
  | inr e =>
    simp only [a,b,Sum.elim_inr,start,stop]
    split
    · exact e.val.property.1.symm
    exact e.val.property.1

lemma kept {i j} (h : (Contraction.core M).Adj i j) :
    ∃ e, X.endpoints.joins e i j := by
  obtain ⟨e,he|he⟩ := Plan.inner_edge h
  · exact ⟨.inl e,.inl ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩⟩
  exact ⟨.inl e,.inr ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩⟩

omit [Fintype V] in
lemma constant {p : V → Prop} (hc : ∀ i j, (Contraction.core M).Adj i j → (p i ↔ p j))
    {i j : V} (he : part M i = part M j) : p i ↔ p j := by
  have h := Contraction.same.mp he
  clear he
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ ha ih => exact ih.trans (hc _ _ ha)

lemma expanded : noBridge X.a X.b := by
  intro S e hi hj
  cases e with
  | inl e =>
    change e.val.1 ∈ S at hi
    change e.val.2 ∉ S at hj
    obtain ⟨i,hi',j,hj',he,hne⟩ := core_bridgeless M S _ _ hi hj e.property.1
    obtain ⟨d,hd|hd⟩ := Plan.inner_edge he
    · refine ⟨.inl d,?_,?_⟩
      · intro h
        obtain rfl := Sum.inl.inj h
        exact hne.elim (fun h => h (congrArg Prod.fst hd.symm))
          (fun h => h (congrArg Prod.snd hd.symm))
      simp [a,b,hd,hi',hj']
    refine ⟨.inl d,?_,?_⟩
    · intro h
      obtain rfl := Sum.inl.inj h
      simp [hd,hj'] at hi
    simp [a,b,hd,hi',hj']
  | inr e =>
    by_cases hc : ∃ i ∈ S, ∃ j ∉ S, (Contraction.core M).Adj i j
    · obtain ⟨i,hi',j,hj',he⟩ := hc
      obtain ⟨d,hd|hd⟩ := Plan.inner_edge he
      · exact ⟨.inl d,by simp,by simp [a,b,hd,hi',hj']⟩
      exact ⟨.inl d,by simp,by simp [a,b,hd,hi',hj']⟩
    push Not at hc
    have equal (i j) (h : (Contraction.core M).Adj i j) : i ∈ S ↔ j ∈ S :=
      ⟨fun hi => Classical.byContradiction fun hj => hc _ hi _ hj h,
        fun hj => Classical.byContradiction fun hi => hc _ hj _ hi h.symm⟩
    let T := S.image (part M)
    have mem (i : V) : part M i ∈ T ↔ i ∈ S := by
      refine ⟨fun hh => ?_,mem_image_of_mem _⟩
      obtain ⟨j,hj,he⟩ := mem_image.mp hh
      exact (constant (p := (· ∈ S)) equal he).mp hj
    by_contra! hno
    have he := pass X.solid (e:=id) Function.injective_id (· ∈ T) e (fun d hd => by
      have hd' := hno (.inr d) (fun h => hd (Sum.inr.inj h))
      have eq : X.a (.inr d) ∈ S ↔ X.b (.inr d) ∈ S := by tauto
      change part M d.val.val.1 ∈ T ↔ part M d.val.val.2 ∈ T
      rw [mem,mem]
      exact (same_iff (X.original d) _).mp eq) e
    change part M e.val.val.1 ∈ T ↔ part M e.val.val.2 ∈ T at he
    rw [mem,mem] at he
    exact hj (((same_iff (X.original e) _).mpr he).mp hi)

end Wiring
end Gap.Ear
