import Gap.EarPrunedSafe

/-! # Every internal pruned-tree vertex has a useful incoming edge

In particular the only plain vertices that require the two-exit
surcharge are leaves. Their allowance is at least one by retention of
all prescribed forest edges.
-/
noncomputable section
namespace Gap.Cover
open Finset Links Labelled Ear Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)
  (P : Plan C.packing G) (X : Wiring C.packing G)

def TrunkUseful :=
  ∀ k : C.TrunkV P, k ≠ (C.trunk P).root → (C.trunk P).hasChild k → X.Through k.val

end Gap.Cover

namespace Gap.Ear.TrunkLabel
open Finset Links Labelled Contraction
open scoped Classical
variable {V U E : Type} [Fintype V] [DecidableEq V] [Fintype U] [Fintype E]
  {G : SimpleGraph V} {C : Cover G} {P : Plan C.packing G}
  {A : P.tree.Augmented C.mandatory (Contraction.graph C.packing G) U E}
  (Y : TrunkLabel P A) {X : Wiring C.packing G} (h : X.Advance A.late Y.prior A.init)

include h in
theorem useful (hb : (C.trunk P).Bypass Subtype.val (A.p ∘ A.a) (A.p ∘ A.b)) :
    C.TrunkUseful P X := by
  intro k hk hchild
  obtain ⟨w,hw,hp,he⟩ := hb k hk hchild
  have hn : k.val ≠ P.tree.root := fun h => hk (Subtype.ext h)
  have hp' : P.tree.parent w.val = k.val := congrArg Subtype.val hp
  have hw' : w.val ≠ P.tree.root := by
    intro he
    rw [he,P.tree.fixed] at hp'
    exact hn hp'.symm
  obtain ⟨e,he₁,he₂⟩ := Y.carries h _ k.property hn
  obtain ⟨d,hd₁,hd₂⟩ := Y.carries h _ w.property hw'
  refine ⟨e,d,by rw [he₁,P.lo],by rw [hd₂,P.hi,hp'],?_⟩
  rw [he₂,hd₁,P.hi,P.lo]
  intro S hS
  apply he (· ∈ S)
  intro i hi hj
  have hi' : A.p (A.a i) ≠ k.val := hi
  have hj' : A.p (A.b i) ≠ k.val := hj
  have hjn := Y.endpoints i
  apply (same_iff hjn (· ∈ S)).mp
  refine hS (Y.installed h i) ?_ ?_
  · change C.exterior.a (Y.label i) ≠ k.val
    unfold Ends.joins at hjn
    grind
  change C.exterior.b (Y.label i) ≠ k.val
  unfold Ends.joins at hjn
  grind

end Gap.Ear.TrunkLabel

namespace Gap.Cover
open Finset Links Labelled Ear Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
  (P : Plan C.packing G)

include hg hn in
theorem pruned_useful [Nontrivial (C.TrunkV P)]
    (hq : TwoConnected (Contraction.graph C.packing G))
    (hs : 3 ≤ Fintype.card C.Piece) :
    ∃ X : Wiring C.packing G, ∃ T, C.Trunk P X T ∧ C.TrunkUseful P X ∧
      ∃ B old, Timed C.mixed X.labels X.rank T old B ∧ X.Control T B := by
  have ht (k) (hk : P.tree.Kept C.mandatory k) (hne : k ≠ P.tree.root) :
      (Contraction.graph C.packing G).Adj k (P.tree.parent k) :=
    C.trunk_adj P ⟨k,hk⟩ (fun h => hne (congrArg Subtype.val h))
  obtain ⟨U,E,instU,instE,A,hb⟩ :=
    P.tree.construct_bypass C.mandatory _ (fun k _ => k) hq hs ht
  obtain ⟨Y⟩ := trunk_labels P A
  obtain ⟨X,htr,hadv,B,he,_,⟨old,ht⟩,_⟩ := C.install_network hg hn P A Y (fun _ _ => false)
  refine ⟨X,A.late,htr,Y.useful hadv hb,B,old,ht,?_,?_⟩
  · rw [he]
    exact subset_union_right
  intro d hd
  have hm := (show X.labels ⊆ Y.prior ∪ B from he.le) d.property
  exact (mem_union.mp hm).resolve_left (fun h => (hadv.starts d).mp h hd)

variable {P C} {X : Wiring C.packing G} {T : Finset C.Piece}

theorem Trunk.plain_allowance (h : C.Trunk P X T) (hu : C.TrunkUseful P X)
    (k : C.Piece) (hk : Contraction.Plain k) :
    X.extra k ≤ C.allowance k := by
  have hm : P.tree.Kept C.mandatory k := P.tree.keep _ _ (.inl hk)
  unfold Wiring.extra
  rw [ite_eq_left hk]
  by_cases hn : k = P.tree.root
  · subst k
    rw [h.root,card_empty]
    split_ifs <;> omega
  let i : C.TrunkV P := ⟨_,hm⟩
  have hi : i ≠ (C.trunk P).root := fun h => hn (congrArg Subtype.val h)
  by_cases hc : (C.trunk P).hasChild i
  · have ht : X.Through k := hu _ hi hc
    rw [ite_eq_left ht]
    split_ifs <;> omega
  have ha : 1 ≤ C.allowance k := by
    rcases C.trunk_leaf P i hi hc with h|⟨hr,_⟩
    · exact h.2
    obtain ⟨v,hv,hc⟩ := hr
    exact (C.plain_off_ring (hv.symm ▸ (show Contraction.Plain i.val from hk)) hc).elim
  have hsize := (h.counts k (h.kept k hm) hn).2
  split_ifs <;> omega

end Gap.Cover
