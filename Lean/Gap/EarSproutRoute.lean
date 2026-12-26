import Gap.EarCourse

/-! # Adding an arm with one free end to an existing tree frame -/
noncomputable section
namespace Gap.Ear.Sprout
open Finset Links Separation
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E}
  {K D U A : Finset V} {B : Finset E} {i x y : V} {f : V → V}

def End (K U : Finset V) (i v : V) := (v ∈ U ∧ v ≠ i) ∨ v ∉ K

inductive Path (L : Ends V E) (K D U : Finset V) (i : V) :
    V → Finset V → Finset E → Prop
  | done {x : V} (h : End K U i x) : Path L K D U i x ∅ ∅
  | cons {x y : V} {e : E} {A : Finset V} {B : Finset E}
      (hx : x ∈ D) (hu : x ∉ U) (hn : x ∉ A)
      (he : L.joins e x y) (tail : Path L K D U i y A B) :
      Path L K D U i x (insert x A) (insert e B)

variable (p : Path L K D U i x A B)

namespace Path
include p

lemma part (v) (hv : v ∈ A) : v ∈ D ∧ v ∉ U ∧ ∃ C F, Path L K D U i v C F := by
  induction p with
  | done => simp at hv
  | cons hx hu hn he t ih =>
    rcases mem_insert.mp hv with rfl|h
    · exact ⟨hx,hu,_,_,.cons hx hu hn he t⟩
    exact ih h

lemma start : x ∈ A ∨ End K U i x := by
  cases p with
  | done h => exact .inr h
  | cons => exact .inl (mem_insert_self _ _)

lemma outside (hi : i ∈ U) (hK : U ⊆ K) : x ≠ i := by
  rcases p.start with h|⟨_,h⟩|h
  · exact (ne_of_mem_of_not_mem hi (p.part _ h).2.1).symm
  · exact h
  exact (ne_of_mem_of_not_mem (hK hi) h).symm

lemma touches (e) (he : e ∈ B) :
    ∃ a ∈ A, ∃ b, (b ∈ A ∨ End K U i b) ∧ L.joins e a b := by
  induction p with
  | done => simp at he
  | cons hx hu hn h t ih =>
    rcases mem_insert.mp he with rfl|h'
    · exact ⟨_,mem_insert_self _ _,_,t.start.imp_left (mem_insert_of_mem),h⟩
    obtain ⟨a,ha,b,hb,h'⟩ := ih h'
    exact ⟨a,mem_insert_of_mem ha,b,hb.imp_left (mem_insert_of_mem),h'⟩

lemma fresh (hx : x' ∈ D) (hD : D ⊆ K) (hu : x' ∉ U)
    (hn : x' ∉ A) {e} (hj : L.joins e x' y) : e ∉ B := by
  intro h
  obtain ⟨a,ha,b,hb,h⟩ := p.touches e h
  have hx' : x' ≠ a := (ne_of_mem_of_not_mem ha hn).symm
  have hne : x' ≠ b := by
    rcases hb with hh|⟨hh,_⟩|hh
    · exact (ne_of_mem_of_not_mem hh hn).symm
    · exact (ne_of_mem_of_not_mem hh hu).symm
    exact ne_of_mem_of_not_mem (hD hx) hh
  unfold Ends.joins at h hj
  grind

lemma constant (hD : D ⊆ K) (c : V → Prop) (d : E)
    (ht : ∀ v, End K U i v → c v) (hc : ∀ e ∈ B, e ≠ d → Same L c e) :
    (d ∉ B → c x) ∧ (c x → ∀ v ∈ A, c v) := by
  induction p with
  | done h => exact ⟨fun _ => ht _ h,by simp⟩
  | @cons x y e A B hx hu hn hj t ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun z hz => hc z (mem_insert_of_mem hz))
    have he (hne : e ≠ d) := (same_iff hj c).mp (hc _ (mem_insert_self _ _) hne)
    constructor
    · intro h
      exact (he (fun he => h (he ▸ mem_insert_self e B))).mpr
        (h₁ (fun hi => h (mem_insert_of_mem hi)))
    intro h v hv
    rcases mem_insert.mp hv with rfl|h'
    · exact h
    refine h₂ ?_ v h'
    by_cases hh : e = d
    · subst d
      exact h₁ (t.fresh hx hD hu hn hj)
    exact (he hh).mp h

end Path

lemma supply (h : Block L K D f) (hU : U ⊆ D) (hi : i ∈ U)
    (hx : x ∈ D ∨ x ∉ K) (hne : x ≠ i) :
    ∃ A B, Path L K D U i x A B := by
  let S := D.filter fun y => y ≠ i ∧ ¬ (∃ A B, Path L K D U i y A B)
  have hget (y) (hy : y ∈ D ∨ y ∉ K) (hne : y ≠ i) (hh : y ∉ S) :
      ∃ A B, Path L K D U i y A B := by
    rcases hy with hy|hy
    · by_contra hn
      exact hh (mem_filter.mpr ⟨hy,hne,hn⟩)
    exact ⟨_,_,.done (.inr hy)⟩
  apply hget _ hx hne
  intro hh
  obtain ⟨v,hv,y,hy,hy',hy'',_,e,hj⟩ := h.escape i (hU hi) S (filter_subset _ _)
    ⟨x,hh⟩ (by simp [S])
  obtain ⟨A,B,p⟩ := hget y hy'' hy' hy
  obtain ⟨hv,hv',hn⟩ := mem_filter.mp hv
  have hu : v ∉ U := fun hm => hn ⟨_,_,.done (.inl ⟨hm,hv'⟩)⟩
  have hne : v ∉ A := fun hm => hn (p.part _ hm).2.2
  exact hn ⟨_,_,.cons hv hu hne hj p⟩

end Gap.Ear.Sprout

