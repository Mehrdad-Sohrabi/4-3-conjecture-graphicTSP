import Gap.EarLabels

/-!
# Projecting an oriented ear to the original labelled block

After identifying the split root, the ear is a bridgeless auxiliary
cycle. Only the center has two outgoing arcs. Both contacts with the
root respect the prescribed bipartition, and both arms meet the center
before returning to the root.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical

variable {V E : Type} [DecidableEq V] {L : Ends V E} {z q : V} {side : E → Bool}
  {a b : E} {p r : List (Option V)}

def project (z : V) (u : Option V) := u.getD z

def fromV (z q : V) (p r : List (Option V)) := project z ∘ source (some q) p r
def toV (z q : V) (p r : List (Option V)) := project z ∘ target (some q) p r
def level (q : V) (p r : List (Option V)) (v : V) := rank (some q) p r (some v)

lemma projected {u v : Option V} (h : (split L z side).joins (some a) u v) :
    L.joins a (project z u) (project z v) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Ends.joins,split,project]

lemma split_contacts {u : Option V} 
    (h : (split L z side).joins (some a) u (some z)) : side a = false := by
  simp only [Ends.joins,split,move] at h
  split_ifs at h <;> grind

lemma second_contact {u : Option V}
    (h : (split L z side).joins (some a) u none) : side a = true := by
  simp only [Ends.joins,split,move] at h
  split_ifs at h <;> grind

omit [DecidableEq V] in
lemma Route.last_edge {G : SimpleGraph V} {l : List V} {x s : V} (p : Route G x s l) (q : V) :
    ∃ i, dst q l i = s := by
  let i : Fin l.length := ⟨l.length-1,by have := p.nonempty; omega⟩
  have he : i.succ = Fin.last _ := Fin.ext (by simp [i]; have := p.nonempty; omega)
  exact ⟨i,by rw [dst,he,point_last q p]⟩

structure Network (L : Ends V E) (z q : V) (side : E → Bool)
    (p r : List (Option V)) (a b : E) where
  label : Arc p r → E
  inj : Function.Injective label
  joins : ∀ i, L.joins (label i) (fromV z q p r i) (toV z q p r i)
  root : level q p r z = 0
  down : ∀ i, level q p r (toV z q p r i) < level q p r (fromV z q p r i)
  unique : ∀ i j, fromV z q p r i = fromV z q p r j → fromV z q p r i ≠ q → i = j
  central : ∀ i, fromV z q p r i = q ↔ label i = a ∨ label i = b
  occurs : (∃ i, label i = a) ∧ (∃ i, label i = b)
  contacts : ∀ c, ∃ i, toV z q p r i = z ∧ side (label i) = c
  bridgeless : noBridge (fromV z q p r) (toV z q p r)

theorem network [Fintype V] (hl : ∀ e, L.a e ≠ L.b e) (hq : q ≠ z)
    (ha : (split L z side).joins (some a) (some q) (far L z side q a))
    (hb : (split L z side).joins (some b) (some q) (far L z side q b))
    (h : Turn (graph (split L z side)) (some z) none (some q)
        (far L z side q a) (far L z side q b) p r) :
    Nonempty (Network L z q side p r a b) := by
  obtain ⟨label,hinj,h1,h2,he⟩ := labels hl hq ha hb h
  have low : level q p r z = 0 := h.order.1
  have eq (u : Option V) : level q p r (project z u) = rank (some q) p r u := by
    cases u with
    | none => exact low.trans h.order.2.1.symm
    | some => rfl
  have down (i) : level q p r (toV z q p r i) < level q p r (fromV z q p r i) := by
    unfold toV fromV
    rw [Function.comp_apply,Function.comp_apply,eq,eq]
    exact h.order.2.2 i
  have out (i) : fromV z q p r i ≠ z := by
    intro e
    have hlt := down i
    rw [e,low] at hlt
    omega
  have restore (i) : some (fromV z q p r i) = source (some q) p r i := by
    have ho := out i
    unfold fromV at ho ⊢
    rw [Function.comp_apply] at ho ⊢
    cases hh : source (some q) p r i with
    | none => rw [hh] at ho; exact (ho rfl).elim
    | some => rfl
  refine ⟨⟨label,hinj,fun i => projected (he i),low,down,?_,?_,
    ⟨⟨_,h1⟩,⟨_,h2⟩⟩,?_,h.attached (project z) rfl⟩⟩
  · intro i j heq hn
    apply h.outlets
    · rw [← restore,← restore,heq]
    · rw [← restore]
      exact mt Option.some.inj hn
  · intro i
    rw [← Option.some_inj,restore,h.center]
    exact or_congr
      ⟨fun he => (congrArg label he).trans h1, fun he => hinj (he.trans h1.symm)⟩
      ⟨fun he => (congrArg label he).trans h2, fun he => hinj (he.trans h2.symm)⟩
  · rintro (_|_)
    · obtain ⟨i,hi⟩ := h.left.last_edge (some q)
      have hd : target (some q) p r (.inl i) = some z := hi
      have hj := he (.inl i)
      rw [hd] at hj
      exact ⟨.inl i,by rw [toV,Function.comp_apply,hd];rfl,split_contacts hj⟩
    · obtain ⟨i,hi⟩ := h.right.last_edge (some q)
      have hd : target (some q) p r (.inr i) = none := hi
      have hj := he (.inr i)
      rw [hd] at hj
      exact ⟨.inr i,by rw [toV,Function.comp_apply,hd];rfl,second_contact hj⟩

variable [Fintype V]

theorem first_network (h : Nonseparable L) (hs : Proper L z side) (hq : q ≠ z)
    {allow : E → E → Prop} (ha : Allowed L q allow) :
    ∃ a b p r, a ≠ b ∧ allow a b ∧
      Turn (graph (split L z side)) (some z) none (some q)
        (far L z side q a) (far L z side q b) p r ∧
      Nonempty (Network L z q side p r a b) := by
  obtain ⟨a,b,p,r,hne,hallow,ha,hb,ht⟩ := first h hs hq ha
  exact ⟨a,b,p,r,hne,hallow,ht,network h.loopless hq ha hb ht⟩

end Gap.Ear
