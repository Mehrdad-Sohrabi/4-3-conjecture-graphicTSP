import Gap.EarPrivate

/-!
# Orienting the two sides of an ear

An arm is indexed from zero at the center to the final target. The two
arms identify the same center. Their other vertices are disjoint before
the root targets are identified.
-/
noncomputable section
namespace Gap.Ear
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {s t q x y : V} {l m : List V}

def point (q : V) (l : List V) (i : Fin (l.length + 1)) : V := (q :: l)[i.val]
def src (q : V) (l : List V) (i : Fin l.length) := point q l i.castSucc
def dst (q : V) (l : List V) (i : Fin l.length) := point q l i.succ

@[simp] lemma point_zero (q : V) (l : List V) : point q l 0 = q := rfl
@[simp] lemma point_succ (q : V) (l : List V) (i : Fin l.length) :
    point q l i.succ = l[i.val] := rfl

lemma Route.getLast (p : Route G x s l) (h : l ≠ []) : l.getLast h = s := by
  induction p with
  | one => rfl
  | step _ p ih =>
    cases p with
    | one => rfl
    | step => exact ih (by simp)

lemma point_last (q : V) (p : Route G x s l) : point q l (Fin.last _) = s := by
  have hn : l ≠ [] := by intro e; have := p.first; simp [e] at this
  have hh : (q :: l).getLast (by simp) = s := by
    rw [List.getLast_cons hn]
    exact p.getLast hn
  rw [List.getLast_eq_getElem] at hh
  exact hh

lemma point_inj (h : l.Nodup) (hq : q ∉ l) : Function.Injective (point q l) := by
  intro i j he
  exact Fin.ext ((List.Nodup.getElem_inj (List.nodup_cons.mpr ⟨hq,h⟩)).mp he)

lemma src_mem (q : V) (l : List V) (i : Fin l.length) : src q l i = q ∨ src q l i ∈ l :=
  List.mem_cons.mp (List.getElem_mem _)

lemma dst_mem (q : V) (l : List V) (i : Fin l.length) : dst q l i ∈ l :=
  List.getElem_mem _

lemma arm_edge (h : G.Adj q x) (p : Route G x s l) (i : Fin l.length) :
    G.Adj (src q l i) (dst q l i) :=
  (Route.step h p).chain.getElem i.val (by simp)

lemma arm_constant (q : V) (l : List V) (c : V → Prop)
    (hc : ∀ i, c (src q l i) ↔ c (dst q l i)) (i : Fin (l.length + 1)) :
    c (point q l i) ↔ c q := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => exact (hc j).symm.trans ih

/-- An arm with one exceptional edge has that edge's endpoints on
the same side whenever the center and the target agree. -/
lemma arm_close (q : V) (p : Route G x s l) (c : V → Prop)
    (he : c q ↔ c s) (e : Fin l.length)
    (hc : ∀ i, i ≠ e → (c (src q l i) ↔ c (dst q l i))) :
    c (src q l e) ↔ c (dst q l e) := by
  have before (j : Fin (l.length + 1)) (hj : j.val ≤ e.val) :
      c (point q l j) ↔ c q := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h : i.val + 1 ≤ e.val := hj
      exact (hc i (Fin.ne_of_val_ne (by omega))).symm.trans (ih (by simp; omega))
  have later (j : Fin (l.length + 1)) (hj : e.val < j.val) :
      c (point q l j) ↔ c s := by
    induction j using Fin.reverseInduction with
    | last => rw [point_last q p]
    | cast i ih =>
      have h : e.val < i.val := hj
      exact (hc i (Fin.ne_of_val_ne (by omega))).trans (ih (by simp; omega))
  exact (before e.castSucc (by simp)).trans (he.trans (later e.succ (by simp)).symm)

abbrev Arc (l m : List V) := Fin l.length ⊕ Fin m.length
def source (q : V) (l m : List V) : Arc l m → V := Sum.elim (src q l) (src q m)
def target (q : V) (l m : List V) : Arc l m → V := Sum.elim (dst q l) (dst q m)

lemma Turn.outlets (h : Turn G s t q x y l m) {i j : Arc l m}
    (he : source q l m i = source q l m j) (hn : source q l m i ≠ q) : i = j := by
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (Fin.ext (congrArg (@Fin.val (l.length+1))
      (point_inj h.nodup₁ h.avoids₁ (a₁:=i.castSucc) (a₂:=j.castSucc) he)))
  · have hi : source q l m (.inl i) ∈ l := (src_mem q l i).resolve_left hn
    have hj : source q l m (.inr j) ∈ m := (src_mem q m j).resolve_left (fun e => hn (he.trans e))
    exact (h.disjoint hi (he.symm ▸ hj)).elim
  · have hi : source q l m (.inr i) ∈ m := (src_mem q m i).resolve_left hn
    have hj : source q l m (.inl j) ∈ l := (src_mem q l j).resolve_left (fun e => hn (he.trans e))
    exact (h.disjoint hj (he ▸ hi)).elim
  · exact congrArg Sum.inr (Fin.ext (congrArg (@Fin.val (m.length+1))
      (point_inj h.nodup₂ h.avoids₂ (a₁:=i.castSucc) (a₂:=j.castSucc) he)))

end Gap.Ear
