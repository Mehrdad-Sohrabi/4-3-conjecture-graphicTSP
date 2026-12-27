import Gap.SourceCollapse

/-! Two sinks. The physical labels keep the two terminals distinct
even when their neighbors coincide. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots
open scoped Classical

variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D}

structure Dual (G : SimpleGraph V) (c p a : V) (A B : E → V) (f : V → ℕ) : Prop where
  region : Region G p a
  source : Inner p a c
  host : ∀ e, G.Adj (A e) (B e)
  desc : ∀ e, f (B e) < f (A e)
  tails : ∀ e, Inner p a (A e)
  complete : ∀ i j, (Inner p a i ∨ Inner p a j) → G.Adj i j →
    ∃ e, (A e = i ∧ B e = j) ∨ (A e = j ∧ B e = i)
  down : ∀ i, Inner p a i → ∃ e, A e = i
  up : ∀ i, i ≠ c → Inner p a i → ∃ e, B e = i
  bound : ∀ i, Inner p a i → (exits A i).card ≤ 2

theorem Region.orient (h : Region G p a) (hc : Inner p a c) (hdeg : (neigh G c).card = 2) :
    ∃ (E : Type) (_ : Fintype E) (A B : E → V) (f : V → ℕ), Dual G c p a A B f := by
  obtain ⟨f,ht,hl,hu,hinj⟩ := h.order hc
  let E := {e : V × V // G.Adj e.1 e.2 ∧ f e.2 < f e.1}
  let A : E → V := fun e => e.val.1
  let B : E → V := fun e => e.val.2
  refine ⟨E,inferInstance,A,B,f,h,hc,fun e => e.property.1,fun e => e.property.2,?_,?_,?_,?_,?_⟩
  · intro e
    have hd : f (B e) < f (A e) := e.property.2
    exact ⟨fun he => hd.not_ge (he.symm ▸ (ht _).1),fun he => hd.not_ge (he.symm ▸ (ht _).2)⟩
  · intro i j hi he
    have hn : f i ≠ f j := hi.elim (fun h => hinj i j h he.ne)
      (fun h => (hinj j i h he.ne.symm).symm)
    rcases lt_or_gt_of_ne hn with hv|hv
    · exact ⟨⟨(j,i),he.symm,hv⟩,.inr ⟨rfl,rfl⟩⟩
    exact ⟨⟨(i,j),he,hv⟩,.inl ⟨rfl,rfl⟩⟩
  · intro i hi
    obtain ⟨j,hj,hr⟩ := hl i hi
    exact ⟨⟨(i,j),hj,hr⟩,rfl⟩
  · intro i hi hh
    obtain ⟨j,hj,hr⟩ := hu i hi hh
    exact ⟨⟨(j,i),hj.symm,hr⟩,rfl⟩
  intro i hi
  have hsub : (exits A i).image B ⊆ neigh G i := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    rw [← (mem_filter.mp he).2]
    exact mem_neigh.mpr e.property.1
  have hin : Set.InjOn B (exits A i) := by
    intro e he d hd heq
    exact Subtype.ext (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) heq)
  rw [← card_image_of_injOn hin]
  by_cases he : i = c
  · subst i; exact (card_le_card hsub).trans hdeg.le
  obtain ⟨j,hj,hr⟩ := hu i he hi
  have hlt : ((exits A i).image B).card < (neigh G i).card := by
    apply card_lt_card
    refine ⟨hsub,fun hs => ?_⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hs (mem_neigh.mpr hj))
    rw [← (mem_filter.mp he).2] at hr
    exact hr.not_ge e.property.2.le
  have := hlt.trans_le (h.cubic i)
  omega

/-- An outside route from one exit to the other. -/
def Exterior.Linked (L : Exterior X V D) (p a : V) : Prop :=
  ∃ e d x y, L.site e = p ∧ L.site d = a ∧ Touch L.a L.b L.z e x ∧
    Touch L.a L.b L.z d y ∧ Outside L.a L.b L.z x y

omit [Fintype V] [Fintype E] [Fintype D] in
theorem Exterior.Linked.same (h : L.Linked p a) (S : Finset (X ⊕ V))
    (P : X ⊕ V → Prop) (hp : P (inr p)) (ha : P (inr a)) (hl : ∀ x, P (inl x))
    (hs : ∀ e, P (L.attach L.a e) → P (L.attach L.b e) →
      (L.attach L.a e ∈ S ↔ L.attach L.b e ∈ S)) :
    inr p ∈ S ↔ inr a ∈ S := by
  obtain ⟨e,d,x,y,rfl,rfl,hx,hy,ho⟩ := h
  have touch (j : D) (x : X) (ht : Touch L.a L.b L.z j x) (hj : P (inr (L.site j))) :
      inr (L.site j) ∈ S ↔ inl x ∈ S := by
    have := L.loopless j
    have h' := hs j
    unfold Touch at ht
    unfold Exterior.attach at h'
    specialize hl x
    split_ifs at h' <;> grind
  refine (touch _ _ hx hp).trans (Iff.trans ?_ (touch _ _ hy ha).symm)
  let R := univ.filter fun j : X => inl j ∈ S
  have ht (j : X) : j ∈ R ↔ inl j ∈ S := by simp [R]
  rw [← ht,← ht]
  apply ho
  intro l ha hb
  rw [ht,ht]
  simpa [Exterior.attach,ha,hb] using hs l (by simp [Exterior.attach,ha,hl])
    (by simp [Exterior.attach,hb,hl])

namespace Dual
variable (h : Dual G c p a A B f)
include h

theorem loopless (e : E) : A e ≠ B e := (h.host e).ne

theorem second (T : Finset V) (hp : p ∈ T ↔ a ∈ T) (d : E) (ha : A d ∈ T) (hb : B d ∉ T) :
    ∃ e, e ≠ d ∧ (A e ∈ T ↔ B e ∉ T) := by
  have hl : 2 ≤ Shore.d G T := by
    by_cases ht : p ∈ T
    · rw [← Shore.flip]
      exact h.region.cuts _ ⟨_,mem_compl.mpr hb⟩ (by simp [ht]) (by simp [hp.mp ht])
    exact h.region.cuts _ ⟨_,ha⟩ ht (mt hp.mpr ht)
  by_contra! hn
  have hz : Shore.d (Lines.breakAt G (A d) (B d)) T = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    have hj' := mem_compl.mp hj
    apply ite_eq_right
    rintro ⟨he,h₁,h₂⟩
    have h' : Inner p a i ∨ Inner p a j := by unfold Inner; grind
    obtain ⟨e,he'⟩ := h.complete _ _ h' he
    have hne : e ≠ d := by grind
    specialize hn e hne
    grind
  have ht := Shore.break_eq (h.host d) T
  split at ht <;> omega

end Dual
end Gap.Source
