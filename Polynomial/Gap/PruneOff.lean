import Gap.PruneTree

/-! # The components deleted when pruning a tree -/
namespace Gap.Links.Tree
open Expansion
open scoped Classical
noncomputable section
variable {W K : Type} (B : Tree W) (D : W → Prop) (G : SimpleGraph W) (site : W → W → K)

abbrev Remote := {w // ¬B.Kept D w}
abbrev deleted := G.comap (fun w : B.Remote D => w.val)
abbrev Group := (B.deleted D G).ConnectedComponent
abbrev group (w : B.Remote D) : B.Group D G := (B.deleted D G).connectedComponentMk w

def pieces : Pieces G (B.KeptV D) (B.Group D G) K where
  pos := Subtype.val
  inj := Subtype.val_injective
  off i := {w | ∃ hw, B.group D G ⟨w,hw⟩ = i}
  inhabited i := SimpleGraph.ConnectedComponent.ind (fun w => ⟨w.val,w.property,rfl⟩) i
  part w := by
    by_cases hw : B.Kept D w
    · exact .inl ⟨⟨_,hw⟩,rfl⟩
    exact .inr ⟨_,hw,rfl⟩
  apart := by
    rintro i v ⟨h,_⟩
    exact h v.property
  closed := by
    rintro i w ⟨hw,rfl⟩ y he
    by_cases hy : B.Kept D y
    · exact .inr ⟨⟨_,hy⟩,rfl⟩
    have ha : (B.deleted D G).Adj ⟨w,hw⟩ ⟨y,hy⟩ := he
    exact .inl ⟨hy,SimpleGraph.ConnectedComponent.sound ha.symm.reachable⟩
  port := site

abbrev PiecePoint := (B.pieces D G site).Interior

def embed (w : B.Remote D) : B.PiecePoint D G site :=
  ⟨B.group D G w, w.val, w.property, rfl⟩

lemma represent (v : B.PiecePoint D G site) : ∃ w, B.embed D G site w = v := by
  obtain ⟨i,w,hw⟩ := v
  obtain ⟨h,rfl⟩ := hw
  exact ⟨⟨w,h⟩,rfl⟩

lemma disjoint {i j : B.Group D G} {w : W}
    (hi : w ∈ (B.pieces D G site).off i) (hj : w ∈ (B.pieces D G site).off j) : i = j := by
  obtain ⟨_,rfl⟩ := hi
  obtain ⟨_,rfl⟩ := hj
  rfl

lemma connectedParts : ConnectedParts (fun z : B.PiecePoint D G site => z.fst)
    (B.pieces D G site).adjacent := by
  intro i P hc u v hu hv
  obtain ⟨x,rfl⟩ := B.represent D G site u
  obtain ⟨y,rfl⟩ := B.represent D G site v
  have h : (B.deleted D G).Reachable x y :=
    SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | @tail z w _ he ih =>
    have hz : (B.embed D G site z).fst = (B.embed D G site w).fst :=
      SimpleGraph.ConnectedComponent.sound he.reachable
    exact (ih (hz.trans hv)).trans (hc _ _ (hz.trans hv) hv ⟨hz,he⟩)

end
end Gap.Links.Tree
