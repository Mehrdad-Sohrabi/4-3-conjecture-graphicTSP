import Gap.Source
import Gap.SourceSplit

/-!
# Expand an auxiliary vertex and split all pairs

The old incidences attach at specified physical sites. At an internal
pair the incoming edge is on the other side of the stem. At a source
pair the needed route goes outside, using the witness of effectiveness.
-/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Links Circle.Stem
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c : V} {A B : E → V} {f : V → ℕ}

structure Exterior (X V D : Type) [DecidableEq X] where
  a : D → X
  b : D → X
  z : X
  site : D → V
  loopless : ∀ e, a e ≠ b e
  safe : noBridge a b

namespace Exterior
variable (L : Exterior X V D)

def Effective (i : V) : Prop :=
  ∃ e d x y, L.site e = i ∧ L.site d ≠ i ∧
    Touch L.a L.b L.z e x ∧ Touch L.a L.b L.z d y ∧ Outside L.a L.b L.z x y

def attach (a : D → X) (e : D) : X ⊕ V :=
  if a e = L.z then inr (L.site e) else inl (a e)

def tail (A : E → V) : D ⊕ E → X ⊕ V :=
  Sum.elim (L.attach L.a) (fun e => inr (A e))

def head (B : E → V) : D ⊕ E → X ⊕ V :=
  Sum.elim (L.attach L.b) (fun e => inr (B e))

end Exterior

def marked (A : E → V) : X ⊕ V → D ⊕ E → Bool
  | inr i,inr e => decide (A e = i)
  | _,_ => false

def pairs (A : E → V) : Finset (X ⊕ V) :=
  (univ.filter fun i => (exits A i).card = 2).image inr

omit [Fintype X] [Fintype V] in
theorem marked_set (L : Exterior X V D) (A B : E → V) (i : V) :
    (inc (L.tail A) (L.head B) (inr i)).filter (fun e => marked A (inr i : X ⊕ V) e) =
      (exits A i).image inr := by
  ext e
  unfold inc
  rw [mem_filter,mem_filter]
  cases e <;> simp [marked,exits,Exterior.tail,Exterior.head]
  exact Or.inl

namespace Plan
variable {L : Exterior X V D} (h : Plan G c p A B f)
include h

omit [Fintype V] [Fintype X] [Fintype D] in
theorem expanded_loopless (L : Exterior X V D) :
    ∀ e, L.tail A e ≠ L.head B e := by
  rintro (e|e)
  · have := L.loopless e
    simp only [Exterior.tail,Exterior.head,Sum.elim_inl,Exterior.attach]
    split_ifs <;> grind
  exact fun he => h.loopless _ (inr.inj he)

omit [Fintype D] in
theorem expanded_safe (L : Exterior X V D) : noBridge (L.tail A) (L.head B) := by
  intro S e he he'
  let T := univ.filter fun i : V => (inr i : X ⊕ V) ∈ S
  have ht (i) : i ∈ T ↔ (inr i : X ⊕ V) ∈ S := by simp [T]
  cases e with
  | inr d =>
    obtain ⟨j,hj,hj'⟩ := h.safe T d ((ht _).mpr he) (fun h => he' ((ht _).mp h))
    exact ⟨inr j,fun h => hj (inr.inj h),by simpa only [ht,Exterior.tail,Exterior.head,Sum.elim_inr] using hj'⟩
  | inl d =>
    by_cases hex : ∃ j, (A j ∈ T ↔ B j ∉ T)
    · obtain ⟨j,hj⟩ := hex
      exact ⟨inr j,by simp,by simpa only [ht,Exterior.tail,Exterior.head,Sum.elim_inr] using hj⟩
    have same (i : V) : i ∈ T ↔ p ∈ T := by
      induction i using WellFounded.induction (measure f).wf with
      | h i ih =>
        by_cases hi : i = p
        · rw [hi]
        obtain ⟨j,rfl⟩ := h.down i hi
        have ha : A j ∈ T ↔ B j ∈ T := by by_contra he; exact hex ⟨j,by tauto⟩
        exact ha.trans (ih _ (h.desc j))
    let R := univ.filter fun i => (if i = L.z then inr p else inl i) ∈ S
    have old (a : D → X) (j : D) : L.attach a j ∈ S ↔ a j ∈ R := by
      simp only [R,mem_filter,mem_univ,true_and,Exterior.attach]
      split
      · simpa only [ht] using same (L.site j)
      · rfl
    obtain ⟨j,hj,hj'⟩ := L.safe R d ((old _ _).mp he) (fun h => he' ((old _ _).mpr h))
    refine ⟨inl j,fun h => hj (inl.inj h),?_⟩
    change L.attach L.a j ∈ S ↔ L.attach L.b j ∉ S
    rwa [old,old]

omit [Fintype X] [Fintype D] in
theorem inside (L : Exterior X V D) (i j k : V) (hj : j ≠ i) (hk : k ≠ i) :
    Outside (L.tail A) (L.head B) (inr i) (inr j) (inr k) := by
  intro S hS
  apply Separation.two_iff.mp h.nonsep.noCut i (fun x => inr x ∈ S) _ j k hj hk
  intro e ha hb
  exact hS (inr e) (fun h => ha (inr.inj h)) (fun h => hb (inr.inj h))

omit [Fintype D] in
private theorem at_source (hc : L.Effective c) (e : E) (he : A e = c) :
    Safe (L.tail A) (L.head B) (inr c) (marked (X:=X) A (inr c)) := by
  obtain ⟨d,g,x,y,hd,hg,hx,hy,ho⟩ := hc
  have touch (d : D) (x : X) (ht : Touch L.a L.b L.z d x) :
      Touch (L.tail A) (L.head B) (inr (L.site d)) (inl d) (inl x) := by
    have := L.loopless d
    unfold Touch at ht
    simp only [Exterior.tail,Exterior.head,Sum.elim_inl,Touch,Exterior.attach]
    split_ifs <;> grind
  have hxd := touch d x hx
  rw [hd] at hxd
  refine ⟨inr e,inl d,inr (B e),inl x,by simp [marked,he],rfl,Or.inl ⟨congrArg inr he,rfl⟩,
    hxd,?_⟩
  intro S hS
  have h₁ := h.inside L c (B e) (L.site g) (fun h' => h.loopless e (he.trans h'.symm)) hg S hS
  have h₂ : inr (L.site g) ∈ S ↔ inl y ∈ S := by
    rcases touch g y hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simpa only [h₁,h₂] using hS (inl g) (by rw [h₁];simpa) (by rw [h₂];simp)
    · simpa only [h₁,h₂] using (hS (inl g) (by rw [h₂];simp) (by rw [h₁];simpa)).symm
  have h₃ : inl x ∈ S ↔ inl y ∈ S := by
    let R := univ.filter fun j : X => inl j ∈ S
    have ht (j : X) : j ∈ R ↔ inl j ∈ S := by simp [R]
    rw [← ht,← ht]
    apply ho
    intro l ha hb
    rw [ht,ht]
    simpa [Exterior.tail,Exterior.head,Exterior.attach,ha,hb] using
      hS (inl l) (by simp [Exterior.tail,Exterior.attach,ha])
        (by simp [Exterior.head,Exterior.attach,hb])
  exact h₁.trans (h₂.trans h₃.symm)

omit [Fintype D] in
theorem split_safe (hc : L.Effective c) :
    ∀ i ∈ pairs (X:=X) A, Safe (L.tail A) (L.head B) i (marked A i) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hd := (mem_filter.mp hi).2
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (exits A i).card by omega)
  have he' := (mem_filter.mp he).2
  by_cases hi' : i = c
  · rw [hi']; exact h.at_source hc e (he'.trans hi')
  have hip : i ≠ p := by rintro rfl; rw [h.sink,card_empty] at hd; contradiction
  obtain ⟨d,hd'⟩ := h.up i hi' hip
  have ht : A d ≠ i := fun h' => h.loopless _ (h'.trans hd'.symm)
  exact ⟨inr e,inr d,inr (B e),inr (A d),by simp [marked,he'],by simp [marked,ht],
    Or.inl ⟨congrArg inr he',rfl⟩,Or.inr ⟨congrArg inr hd',rfl⟩,
    h.inside L i _ _ (fun h' => h.loopless _ (he'.trans h'.symm)) ht⟩

end Plan
end Gap.Source
