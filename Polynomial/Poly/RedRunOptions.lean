import Poly.RedRunFits

/-! # Deletions and quiet shores funding the order algorithm -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {x y : V}

def CanThin (H : SimpleGraph V) (x : V) :=
  (neigh H x).card = 2 ∨ Removable H x

def ThinBoth (H : SimpleGraph V) (x y : V) :=
  ∃ J ≤ H, ConnectedOn J univ 2 ∧ (neigh J x).card = 2 ∧ (neigh J y).card = 2

theorem CanThin.graph (hb : ConnectedOn H univ 2) (hd : Subcubic H) (hc : CanThin H x) :
    ThinBoth H x x := by
  rcases hc with h|⟨u,ha,hs⟩
  · exact ⟨H,le_rfl,hb,h,h⟩
  have h₃ := hs {x} (mem_singleton_self _) (mt mem_singleton.mp ha.ne.symm)
  rw [Shore.singleton] at h₃
  have he : (neigh (Lines.breakAt H x u) x).card = 2 := by
    rw [← Shore.singleton,Shore.ends ha (by rw [Shore.singleton]; exact le_antisymm (hd x) h₃)]
  exact ⟨_,break_le _ _ _,hs.delete hb ha,he,he⟩

theorem CanThin.other (hb : ConnectedOn H univ 2) (hd : Subcubic H) (hc : CanThin H x)
    (hy : (neigh H y).card = 2) (hne : x ≠ y) : ThinBoth H x y := by
  obtain ⟨J,hj,hh,hx,_⟩ := hc.graph hb hd
  refine ⟨J,hj,hh,hx,?_⟩
  have hs : neigh J y ⊆ neigh H y := fun _ hi => mem_neigh.mpr (hj (mem_neigh.mp hi))
  have hu := card_le_card hs
  have hl := hh {y} y (mem_univ _) (mem_singleton_self _) x (mem_univ _) (mt mem_singleton.mp hne)
  rw [Shore.singleton] at hl
  omega

variable {G : SimpleGraph V} {C : Cover G} {X : Wiring C.packing G}
  {k : C.Piece} {p q c : ↥(fiber k)}

def RedPatch (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k))
    (S : Finset ↥(fiber k)) :=
  p ∉ S ∧ q ∉ S ∧ (∀ i ∈ S, ¬ X.Active k i.val) ∧
    Shore.d (Contraction.inside k) S = 2 ∧
    ∀ {n : ℕ} (e : Fin n ≃ ↥(fiber k)) {A : Trim.Rows},
      Trim.Codes A ((Contraction.inside k).comap e) →
      Detached.Realized e (Contraction.inside k) S (Detached.list A)

def RedCandidate (X : Wiring C.packing G) (k : C.Piece) (p q c : ↥(fiber k)) :=
  c ≠ p ∧ c ≠ q ∧ X.Active k c.val

def RedOptions (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k)) :=
  ∃ c, RedCandidate X k p q c ∧
    let H := Contraction.inside k
    ThinBoth H c (if p = q then c else q) ∨
    ((p = q ∨ CanThin H c ∨ CanThin H q) ∧
      (1 ≤ C.allowance k ∨ ∃ S, RedPatch X k p q S)) ∨
    (1 ≤ C.allowance k ∧ ∃ S, RedPatch X k p q S) ∨
    ∃ S T, Disjoint S T ∧ RedPatch X k p q S ∧ RedPatch X k p q T

theorem red_candidate {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k : C.Piece} (hs : 3 ≤ (activeVertices X k).card) (p q : ↥(fiber k)) :
    ∃ c, RedCandidate X k p q c := by
  by_contra! hn
  have hh : activeVertices X k ⊆ {p.val,q.val} := by
    intro i hi
    obtain ⟨hm,ha⟩ := mem_filter.mp hi
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    exact hn ⟨i,hm⟩ ⟨fun he => h.1 (congrArg Subtype.val he),
      fun he => h.2 (congrArg Subtype.val he),ha⟩
  have h := (card_le_card hh).trans (card_insert_le _ _)
  rw [card_singleton] at h
  omega

end Poly.Layout.Physical
