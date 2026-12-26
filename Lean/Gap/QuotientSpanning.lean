import Gap.QuotientLocal

/-!
# Connectivity after restoring the physical sites

The restored labels form a connected spanning simple graph. Its
edges are all different even as unoriented physical edges.
-/
noncomputable section
namespace Gap.Contraction.Plan
open Finset Links
open scoped Classical
variable {V : Type} [Fintype V] {M G : SimpleGraph V} {P : Plan M G}
    (C : P.Selection)

/-- Constancy on every selected physical edge forces global constancy. -/
lemma across_all (s : V → Prop) (h : ∀ e, s (a C e) ↔ s (b C e)) (i j : V) :
    s i ↔ s j := by
  have hc {x y} (he : (core M).Adj x y) : s x ↔ s y := by
    obtain ⟨e,he|he⟩ := inner_edge he
    · simpa [a,b,he] using h (.inl e)
    · simpa [a,b,he] using (h (.inl e)).symm
  have eq {x y} (hm : part M x = part M y) : s x ↔ s y := by
    have hr := same.mp hm
    clear hm
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => rfl
    | tail _ he ih => exact ih.trans (hc he)
  have hu : ∀ u v, s (P.lower u) ↔ s (P.lower v) := by
    apply Expansion.tree_core (a:=P.tree.lowerEnd) (b:=P.tree.upperEnd) P.tree
      (fun u hu => ⟨⟨u,hu⟩,rfl,rfl⟩)
    intro e
    have h' : s (P.lower e.val) ↔ s (P.upper e.val) := h (.inr (.inl e))
    exact h'.trans (eq ((P.hi _).trans (P.lo _).symm))
  exact (eq (P.lo (part M i)).symm).trans ((hu _ _).trans (eq (P.lo (part M j))))

lemma connected_labels [DecidableEq V] (S : Finset V) (hs : S.Nonempty) (ht : S ≠ univ) :
    ∃ e, a C e ∈ S ↔ b C e ∉ S := by
  by_contra! hn
  obtain ⟨i,hi⟩ := hs
  apply ht
  apply eq_univ_of_forall
  intro j
  exact (across_all C (fun x => x ∈ S) (fun e => by specialize hn e; tauto) i j).mp hi

lemma exterior {e : Arc C} (rank : Member M → ℕ)
    (h : ∀ e, rank (dst C e) < rank (src C e)) :
    rank (part M (finish C e)) < rank (part M (start C e)) := by
  rw [(physical_arc C e).2.1,(physical_arc C e).2.2]
  exact h _

lemma unique_labels (hu : Function.Injective C.tail) (rank : Member M → ℕ)
    (h : ∀ e, rank (dst C e) < rank (src C e)) {e d : Label C}
    (he : (a C e = a C d ∧ b C e = b C d) ∨ (a C e = b C d ∧ b C e = a C d)) :
    e = d := by
  have disj {x : Interior M} {y : Arc C}
      (he : (x.val.1 = start C y ∧ x.val.2 = finish C y) ∨
        (x.val.1 = finish C y ∧ x.val.2 = start C y)) : False := by
    have heq := (internal.mp x.property.1).2
    have hh := exterior C (e:=y) rank h
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2] at heq
      rw [heq] at hh
      exact lt_irrefl _ hh
    · rw [h1,h2] at heq
      rw [heq] at hh
      exact lt_irrefl _ hh
  cases e with
  | inl x =>
    cases d with
    | inl y =>
      rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext h1 h2))
      · change x.val.1 = y.val.2 at h1
        change x.val.2 = y.val.1 at h2
        have hh := x.property.2
        rw [h1,h2] at hh
        exact (hh.not_ge y.property.2.le).elim
    | inr y => exact (disj (x:=x) (y:=y) he).elim
  | inr y =>
    cases d with
    | inl x =>
      apply (disj (x:=x) (y:=y) _).elim
      exact he.imp (fun z => ⟨z.1.symm,z.2.symm⟩) (fun z => ⟨z.2.symm,z.1.symm⟩)
    | inr z =>
      rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact congrArg Sum.inr (injective C hu (Prod.ext h1 h2))
      · change start C y = finish C z at h1
        change finish C y = start C z at h2
        have hh := exterior C (e:=y) rank h
        rw [h1,h2] at hh
        exact (hh.not_ge (exterior C (e:=z) rank h).le).elim

end Gap.Contraction.Plan

namespace Gap.Cover
open Finset Contraction Contraction.Plan
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Cover G)

/-- Combined full-tree statement. The auxiliary graph on physical
vertices contains the packing, has no parallel edges or bridges, and
spans the host. Its external arcs give one or two exits per nonroot
member. The defect bounds the plain leaves. -/
theorem quotient (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece) :
    ∃ H : C.Augmentation, H.plan.tree.root = r ∧
      (∀ e, G.Adj (a H.links e) (b H.links e)) ∧
      (∀ i j, C.packing.Adj i j →
        ∃ e, (a H.links e = i ∧ b H.links e = j) ∨ (a H.links e = j ∧ b H.links e = i)) ∧
      (∀ e d, ((a H.links e = a H.links d ∧ b H.links e = b H.links d) ∨
        (a H.links e = b H.links d ∧ b H.links e = a H.links d)) → e = d) ∧
      (∀ S : Finset V, S.Nonempty → S ≠ univ →
        ∃ e, a H.links e ∈ S ↔ b H.links e ∉ S) ∧
      Labelled.noBridge (a H.links) (b H.links) ∧
      (∀ e, src H.links e ≠ r) ∧
      (∀ A, A ≠ r →
        1 ≤ (univ.filter (fun e => src H.links e = A)).card ∧
        (univ.filter (fun e => src H.links e = A)).card ≤ 2) ∧
      (univ.filter (fun A => Contraction.Plain A ∧ ¬ H.plan.tree.hasChild A)).card ≤ C.defect := by
  obtain ⟨H,hr⟩ := C.augment hg hn r
  subst r
  exact ⟨H,rfl,Plan.host H.links C.packing_host,fun _ _ he => Plan.kept H.links he,
    fun _ _ => unique_labels H.links H.tails H.rank H.down,connected_labels H.links,
    expanded H.links,no_root H.links,fun _ => outlets H.links,C.plain_leaves H.plan⟩

end Gap.Cover
