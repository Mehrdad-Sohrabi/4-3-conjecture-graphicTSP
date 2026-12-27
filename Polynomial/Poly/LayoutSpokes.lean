import Poly.LayoutLinks
import Poly.LayoutLabels

namespace Poly.Layout
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}

namespace Carved
variable (h : Carved I vs A G w T D) (H : (T.pieces D G site).Centers h.trunk.regrade)

include h
theorem pinned (v : T.KeptV D) : w.2.2.contains (I v.val) :=
  List.contains_iff_mem.mpr (h.trunk.named v)

theorem absent (z : T.Remote D) : ¬w.2.2.contains (I z.val) := by
  intro hm
  obtain ⟨v,hv⟩ := (h.trunk.names _).mp (List.contains_iff_mem.mp hm)
  exact z.property (h.graph.inj hv ▸ v.property)

theorem direct (v u : T.KeptV D) :
    eligible A vs w (I v.val) (I u.val) ↔ G.Adj v.val u.val ∧
      h.trunk.regrade.parent v ≠ u ∧ h.trunk.regrade.parent u ≠ v := by
  rw [eligible,ite_eq_left (h.pinned u),Bool.and_eq_true,List.contains_iff_mem,h.graph.adj,
    Bool.and_eq_true,bne_iff_ne,bne_iff_ne,h.trunk.parent v,h.trunk.parent u]
  exact and_congr Iff.rfl (and_congr h.trunk.inj.ne_iff h.trunk.inj.ne_iff)

variable (hc : ∀ x : T.Remote D, centerAt A vs w (I x.val) =
        (I (H.hub (T.group D G x)).val,I (H.anchor (T.group D G x))))
include hc

theorem virtual (v : T.KeptV D) (z : T.Remote D) :
    eligible A vs w (I v.val) (I z.val) ↔ G.Adj v.val z.val ∧ v ≠ H.hub (T.group D G z) := by
  rw [eligible,ite_eq_right (h.absent z),Bool.and_eq_true,List.contains_iff_mem,h.graph.adj,
    bne_iff_ne,hc z]
  exact and_congr Iff.rfl h.trunk.inj.ne_iff

theorem link_mem {q : Link} :
    q ∈ links A vs w ↔ ∃ e : H.Label, h.link H e = q := by
  rw [links,List.mem_flatMap]
  constructor
  · rintro ⟨v,hv,hm⟩
    obtain ⟨a,rfl⟩ := (h.trunk.names _).mp hv
    obtain ⟨y,hy,rfl⟩ := (h.spoke a).mp hm
    by_cases hh : T.Kept D y
    · let b : T.KeptV D := ⟨y,hh⟩
      refine ⟨.inl ⟨(a,b),(h.direct a b).mp hy⟩,?_⟩
      rw [starEdge,ite_eq_left (h.pinned b)]
      rfl
    let z : T.Remote D := ⟨y,hh⟩
    obtain ⟨he,hne⟩ := (h.virtual H hc a z).mp hy
    refine ⟨.inr ⟨(T.group D G z,a,y),⟨hh,rfl⟩,he,hne⟩,?_⟩
    rw [starEdge,ite_eq_right (h.absent z),hc z]
    rfl
  rintro ⟨(⟨⟨a,b⟩,he⟩|⟨⟨i,a,y⟩,hi,he,hne⟩),rfl⟩
  · refine ⟨_,h.trunk.named a,(h.spoke a).mpr ⟨b.val,(h.direct a b).mpr he,?_⟩⟩
    rw [starEdge,ite_eq_left (h.pinned b)]
    rfl
  obtain ⟨hy,hg⟩ := hi
  let z : T.Remote D := ⟨y,hy⟩
  have hgi : T.group D G z = i := hg
  have hn : a ≠ H.hub (T.group D G z) := by rw [hgi]; exact hne
  refine ⟨_,h.trunk.named a,(h.spoke a).mpr ⟨y,(h.virtual H hc a z).mpr ⟨he,hn⟩,?_⟩⟩
  rw [starEdge,ite_eq_right (h.absent z),hc z,hgi]
  rfl

omit hc in
theorem link_inj : Function.Injective (fun e => (h.link H e).1) := by
  intro e f hef
  have ha : H.ends.a e = H.ends.a f := Subtype.ext (h.graph.inj (Prod.mk.inj hef).1)
  have ht : h.tip H e = h.tip H f := h.graph.inj (Prod.mk.inj hef).2
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      exact congrArg Sum.inl (Subtype.ext (Prod.ext ha (Subtype.ext ht)))
    | inr f =>
      exact ((T.pieces D G site).apart f.val.1 e.val.2 (by change e.val.2.val ∈ _; rw [show e.val.2.val = f.val.2.2 from ht];exact f.property.1)).elim
  | inr e =>
    cases f with
    | inl f =>
      exact ((T.pieces D G site).apart e.val.1 f.val.2 (by change f.val.2.val ∈ _; rw [show f.val.2.val = e.val.2.2 from ht.symm];exact e.property.1)).elim
    | inr f =>
      change e.val.2.2 = f.val.2.2 at ht
      have hi := T.disjoint D G site e.property.1
        (show e.val.2.2 ∈ (T.pieces D G site).off f.val.1 by rw [ht];exact f.property.1)
      exact congrArg Sum.inr (Subtype.ext (Prod.ext hi (Prod.ext ha ht)))

end Carved
end Poly.Layout
