import Gap.EarPrunedLabels

/-! # Installing a pruned network before the mixed attachment -/
noncomputable section
namespace Gap.Ear.TrunkLabel
open Finset Links Labelled Contraction
open scoped Classical
variable {V U E : Type} [Fintype V] [DecidableEq V] [Fintype U] [Fintype E]
  {G : SimpleGraph V} {C : Cover G} {P : Plan C.packing G}
  {A : P.tree.Augmented C.mandatory (Contraction.graph C.packing G) U E}
  (Y : TrunkLabel P A) {X : Wiring C.packing G} (h : X.Advance A.late Y.prior A.init)

def installed (e : E) : ↥X.labels := ⟨Y.label e,h.included (Y.belongs e)⟩

lemma injective : Function.Injective (Y.installed h) :=
  fun _ _ he => Y.unique (congrArg Subtype.val he)

include h in
lemma levels (u : U) : X.rank (A.p u) = A.level u :=
  (h.ranks _ (A.visited u)).trans (A.init_eq _)

lemma physical (e : E) :
    C.owner (X.start (Y.installed h e)) = A.p (A.a e) ∧
    C.owner (X.stop (Y.installed h e)) = A.p (A.b e) := by
  apply X.external _ (Y.endpoints e)
  rw [Y.levels h,Y.levels h]
  exact A.ordered e

lemma recover (k : C.Piece) (hk : k ∉ A.late)
    (d : X.Wire) (hd : d ∈ X.outs k) :
    ∃ e, d = .inr (Y.installed h e) ∧ A.p (A.a e) = k := by
  obtain ⟨f,rfl,hf,hf'⟩ := h.outside X k hk d hd
  obtain ⟨e,_,he⟩ := mem_image.mp hf
  have eq : f = Y.installed h e := Subtype.ext he.symm
  rw [eq] at hf'
  exact ⟨e,congrArg _ eq,(Y.physical h e).1.symm.trans hf'⟩

include h in
lemma counts (u : U) : (X.outs (A.p u)).card = (Labelled.exits A.a u).card := by
  symm
  apply card_bij (fun e _ => Sum.inr (Y.installed h e))
  · intro e he
    apply (X.outgoing_iff _).mpr
    exact (Y.physical h e).1.trans (congrArg _ (mem_filter.mp he).2)
  · intro e he d hd h'
    exact Y.injective h (Sum.inr.inj h')
  intro d hd
  obtain ⟨e,rfl,he⟩ := Y.recover h _ (A.visited u) d hd
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,A.injective he⟩,rfl⟩

include h in
lemma carries (k : C.Piece) (hk : P.tree.Kept C.mandatory k) (hn : k ≠ P.tree.root) :
    ∃ d : ↥X.labels, X.start d = P.lower k ∧ X.stop d = P.upper k := by
  obtain ⟨e,he,he'⟩ := A.tree k hk hn
  have hh := Y.tree e (he'.trans (congrArg _ he.symm))
  dsimp only at hh
  rw [he] at hh
  have h₁ := (Y.physical h e).1.trans he
  have h₂ := (Y.physical h e).2.trans he'
  have hne : P.tree.parent k ≠ k := fun he => (P.tree.down _ hn).ne (congrArg _ he)
  have hs : X.start (Y.installed h e) ≠ P.upper k := fun he =>
    hne ((P.hi _).symm.trans ((congrArg C.owner he.symm).trans h₁))
  have hS := X.original (Y.installed h e)
  change (X.start _ = (Y.label e).val.1 ∧ X.stop _ = (Y.label e).val.2) ∨
    (X.start _ = (Y.label e).val.2 ∧ X.stop _ = (Y.label e).val.1) at hS
  refine ⟨Y.installed h e,?_⟩
  rcases hh with h|h <;> rw [h] at hS <;> simp only at hS <;> tauto

include h in
theorem trunk : C.Trunk P X A.late := by
  refine ⟨fun _ hk => A.kept hk,?_,?_,?_,?_,Y.carries h,h.classified,h.protected_plain⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨e,_,he⟩ := Y.recover h _ (A.kept (.inl rfl)) d hd
    exact A.tail_ne _ he
  · intro k hk d ha hb
    have hm : d ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,ha,hb⟩
    obtain ⟨e,rfl,_⟩ := Y.recover h k hk d hm
    change X.rank (C.owner (X.stop (Y.installed h e))) < X.rank (C.owner (X.start (Y.installed h e)))
    rw [(Y.physical h e).1,(Y.physical h e).2,Y.levels h,Y.levels h]
    exact A.ordered _
  · intro k hk hn
    obtain ⟨u,rfl⟩ := A.of_visited hk
    rw [Y.counts h]
    obtain ⟨e,he⟩ := A.goes _ hn
    exact ⟨card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩,A.out_two u⟩
  intro k hk hn
  obtain ⟨u,rfl⟩ := A.of_visited hk
  rw [Y.counts h]
  obtain ⟨e,he,hu⟩ := A.remote u hn
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext d
  simp only [Labelled.exits,mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨hu d,fun he' => he'.symm ▸ he⟩

end Gap.Ear.TrunkLabel

namespace Gap.Cover
open Finset Links Labelled Contraction Ear
open scoped Classical
variable {V U E : Type} [Fintype V] [DecidableEq V] [Fintype U] [Fintype E]
  {G : SimpleGraph V} (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
  (P : Plan C.packing G)

include hg hn in
theorem install_network
    (A : P.tree.Augmented C.mandatory (Contraction.graph C.packing G) U E)
    (Y : TrunkLabel P A) (ask : Requests C.Piece (Edge C.packing G)) :
    ∃ X : Wiring C.packing G, C.Trunk P X A.late ∧ X.Advance A.late Y.prior A.init ∧
      ∃ B, X.labels = Y.prior ∪ B ∧ Disjoint Y.prior B ∧
        (∃ old, Timed C.mixed X.labels X.rank A.late old B) ∧
        (∀ K, Private (Separation.graph C.exterior) A.lateᶜ K →
          Request C.exterior K (ask K) → RouteOut C.exterior K (ask K) B) := by
  obtain ⟨X,B,he,hd,ht,hr,h⟩ := C.extend_mixed hg hn _ _ Y.earlier ask A.init
  exact ⟨X,Y.trunk h,h,B,he,hd,ht,hr⟩

include hg hn in
theorem install_pruned
    (A : P.tree.Augmented C.mandatory (Contraction.graph C.packing G) U E) :
    ∃ X : Wiring C.packing G, ∃ T, C.Trunk P X T := by
  obtain ⟨Y⟩ := trunk_labels P A
  obtain ⟨X,h,_⟩ := C.install_network hg hn P A Y (fun _ _ => false)
  exact ⟨X,A.late,h⟩

include hg hn in
theorem pruned_system [Nontrivial (C.TrunkV P)]
    (hq : TwoConnected (Contraction.graph C.packing G))
    (hs : 3 ≤ Fintype.card C.Piece) :
    ∃ X : Wiring C.packing G, ∃ T, C.Trunk P X T := by
  have ht (k) (hk : P.tree.Kept C.mandatory k) (hne : k ≠ P.tree.root) :
      (Contraction.graph C.packing G).Adj k (P.tree.parent k) :=
    C.trunk_adj P ⟨k,hk⟩ (fun h => hne (congrArg Subtype.val h))
  obtain ⟨U,E,instU,instE,⟨A⟩⟩ :=
    P.tree.construct C.mandatory _ (fun k _ => k) hq hs ht
  exact C.install_pruned hg hn P A

end Gap.Cover
