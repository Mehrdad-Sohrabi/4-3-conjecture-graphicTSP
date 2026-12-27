import Poly.MatchGrid

/-! # Canonical pair minimum cuts are laminar

Orient every set away from a fixed root. A unit star at the root, after
scaling capacities, rules out ties between nested sides.
-/
namespace Poly.Matching.Cuts
open Finset
variable {V : Type} [DecidableEq V] {r : V} {f : Finset V → ℚ}
  {A B S : Finset V} {u v x y : V}

def Splits (A : Finset V) (u v : V) :=
  u ∈ A ∧ v ∉ A ∨ v ∈ A ∧ u ∉ A

structure Best (r : V) (f : Finset V → ℚ) (A : Finset V) (u v : V) : Prop where
  root : r ∉ A
  split : Splits A u v
  least : ∀ B, r ∉ B → Splits B u v → f A ≤ f B

structure Canonical (f : Finset V → ℚ) : Prop where
  submod : ∀ A B, f (A ∩ B) + f (A ∪ B) ≤ f A + f B
  posimod : ∀ A B, (A ∩ B).Nonempty → f (A \ B) + f (B \ A) < f A + f B
  distinct : ∀ A B, A ⊂ B → f A ≠ f B

def Nested (A B : Finset V) := A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

omit [DecidableEq V] in
theorem Best.rev (h : Best r f A u v) : Best r f A v u :=
  ⟨h.root,h.split.symm,fun B hb hs => h.least B hb hs.symm⟩

theorem nested_ordered (hf : Canonical f) (ha : Best r f A u v)
    (hb : Best r f B x y) (h : f A ≤ f B)
    (hu : u ∈ A) (hv : v ∉ A) (hx : x ∈ B) (hy : y ∉ B) : Nested A B := by
  unfold Nested
  by_contra! hn
  obtain ⟨hab,hba,hd⟩ := hn
  obtain ⟨w,hw,hw'⟩ := not_disjoint_iff.mp hd
  have hi : r ∉ A ∩ B := fun hr => ha.root (mem_inter.mp hr).1
  have hj : r ∉ A ∪ B := by simp [ha.root,hb.root]
  have hl : r ∉ A \ B := by simp [ha.root]
  have hk : r ∉ B \ A := by simp [hb.root]
  have h₁ := hf.posimod A B ⟨w,mem_inter.mpr ⟨hw,hw'⟩⟩
  have h₂ := hf.submod A B
  have hd₁ := hf.distinct (A ∩ B) A
    ⟨inter_subset_left,fun h => hab (h.trans inter_subset_right)⟩
  have hd₂ := hf.distinct (A ∩ B) B
    ⟨inter_subset_right,fun h => hba (h.trans inter_subset_left)⟩
  by_cases hx' : x ∈ A
  · have hb' := hb.least _ hi (.inl ⟨mem_inter.mpr ⟨hx',hx⟩,by simp [hy]⟩)
    have hb'' := lt_of_le_of_ne hb' hd₂.symm
    by_cases hy' : y ∈ A
    · by_cases hv' : v ∈ B
      · have h₃ := hb.least _ hl (.inr ⟨by simp [hy',hy],by simp [hx]⟩)
        have h₄ := ha.least _ hk (.inr ⟨by simp [hv',hv],by simp [hu]⟩)
        linarith
      have h₃ := ha.least _ hj (.inl ⟨by simp [hu],by simp [hv,hv']⟩)
      linarith
    have h₃ := hb.least _ hj (.inl ⟨by simp [hx],by simp [hy,hy']⟩)
    linarith
  have h₃ := hb.least _ hk (.inl ⟨by simp [hx',hx],by simp [hy]⟩)
  by_cases hy' : y ∈ A
  · have h₄ := hb.least _ hl (.inr ⟨by simp [hy',hy],by simp [hx]⟩)
    linarith
  by_cases hu' : u ∈ B
  · have h₄ := ha.least _ hi (.inl ⟨by simp [hu,hu'],by simp [hv]⟩)
    have h₅ := hb.least _ hj (.inl ⟨by simp [hx],by simp [hy,hy']⟩)
    linarith [lt_of_le_of_ne h₄ hd₁.symm]
  have h₄ := ha.least _ hl (.inl ⟨by simp [hu,hu'],by simp [hv]⟩)
  linarith

def Candidate (r : V) (f : Finset V → ℚ) (A : Finset V) := ∃ u v, Best r f A u v

omit [DecidableEq V] in
theorem Candidate.witness (h : Candidate r f A) :
    ∃ u v, Best r f A u v ∧ u ∈ A ∧ v ∉ A := by
  obtain ⟨u,v,h⟩ := h
  rcases h.split with h'|h'
  · exact ⟨u,v,h,h'⟩
  exact ⟨v,u,h.rev,h'⟩

theorem nested (hf : Canonical f) (ha : Candidate r f A) (hb : Candidate r f B) :
    Nested A B := by
  obtain ⟨u,v,h₁,hu,hv⟩ := ha.witness
  obtain ⟨x,y,h₂,hx,hy⟩ := hb.witness
  rcases le_total (f A) (f B) with h|h
  · exact nested_ordered hf h₁ h₂ h hu hv hx hy
  rcases nested_ordered hf h₂ h₁ h hx hy hu hv with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  exact .inr (.inr h.symm)

end Poly.Matching.Cuts
