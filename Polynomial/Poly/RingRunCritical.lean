import Poly.RingRun
import Poly.WeaveActualCircle

/-! # Identifying the remaining two-site ring configurations

The computed solver also handles a cubic terminal pair when either
endpoint can lose an edge. Disjoint rich shores are only a possible
obstruction when neither endpoint admits this operation.
-/
namespace Poly.Layout.Physical
open Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Cover Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k r : C.Piece} {a b : ↥(fiber k)}

def TwinBarrier (k : C.Piece) (a b : ↥(fiber k)) :=
    (neigh (Contraction.inside k) a).card = 3 ∧
    (neigh (Contraction.inside k) b).card = 3 ∧
    ¬ Adaptive.Removable (Contraction.inside k) a ∧
    ¬ Adaptive.Removable (Contraction.inside k) b ∧
    ¬ NoSplit (C:=C) k a b

theorem ring_run_supply (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hp : ActivePair X k a b)
    (hn : ¬ TwinBarrier (C:=C) k a b) :
    Unlock.Bud.Supplied (Contraction.inside k) a b := by
  have hq (i : ↥(fiber k)) (hi : Source.Inner a b i) : ¬ X.Active k i.val :=
    hp.2.2.2 _ i.property (Subtype.val_injective.ne hi.1) (Subtype.val_injective.ne hi.2)
  rcases Unlock.Bud.quiet_or_disjoint X hr hex ha hp.1 hq with hout|hh
  · exact @hout
  have hs (i : ↥(fiber k)) :
      (neigh (Contraction.inside k) i).card = 2 ∨ (neigh (Contraction.inside k) i).card = 3 := by
    rw [X.vertex_measure k Subset.rfl i]
    exact X.degree_range k (nonplain_ring k hr) i i.property
  rcases hs a with ha'|ha'
  · intro m f W hW
    exact Unlock.Bud.supplied (Unlock.Seam.quiet X hr hex ha hp.1 ha' hq) f hW
  rcases hs b with hb'|hb'
  · have h' : Unlock.Seam.Serves (Contraction.inside k) b a := Unlock.Seam.quiet X hr hex ha hp.1.symm hb'
      (fun v hv => hq v ⟨hv.2,hv.1⟩)
    intro m f W hW
    exact Unlock.Bud.from_remove (Unlock.Remove.Wins.flip
      (Unlock.Remove.use_whole (G:=Contraction.inside k) (p:=b) (q:=a) h')) f hW
  apply Unlock.Bud.cubic X hr hex ha hp.1 ha' hb' hq
  by_contra! he
  exact hn ⟨ha',hb',he.1,he.2,fun h => h hh⟩

/-- Counting sites independent of a choice of terminal labels. -/
noncomputable def activeVertices (X : Wiring C.packing G) (k : C.Piece) :=
  (fiber k).filter (X.Active k)

theorem two_active_vertices (hs : (activeVertices X k).card = 2) :
    ∃ a b, ActivePair X k a b := by
  obtain ⟨u,v,hne,he⟩ := card_eq_two.mp hs
  obtain ⟨hu,ha⟩ := mem_filter.mp (show u ∈ activeVertices X k from by simp [he])
  obtain ⟨hv,hb⟩ := mem_filter.mp (show v ∈ activeVertices X k from by simp [he])
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,fun e => hne (congrArg Subtype.val e),ha,hb,?_⟩
  intro y hy h₁ h₂ hh
  have : y ∈ activeVertices X k := mem_filter.mpr ⟨hy,hh⟩
  rw [he,mem_insert,mem_singleton] at this
  exact this.elim h₁ h₂

theorem two_active_vertices' (hp : ActivePair X k a b) :
    activeVertices X k = {a.val,b.val} := by
  ext y
  rw [activeVertices,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hy,hh⟩
    exact or_iff_not_imp_left.mpr fun h₁ => by_contra fun h₂ => hp.2.2.2 _ hy h₁ h₂ hh
  rintro (rfl|rfl)
  · exact ⟨a.property,hp.2.1⟩
  exact ⟨b.property,hp.2.2.1⟩

end Poly.Layout.Physical
