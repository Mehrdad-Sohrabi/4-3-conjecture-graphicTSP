import Gap.PivotChange

/-! # Two exits on a cycle without another active site -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {X : Wiring M G} {k : Member M} {x y v : V} {A : X.Wire → V}

structure Pivot (X : Wiring M G) (k : Member M) where
  e : X.Wire
  d : X.Wire
  eq : X.outs k = {e,d}
  ne : X.a e ≠ X.a d
  through : X.Through k
  two : ∀ v ∈ fiber k, (X.insideAt k v).card = 2
  inactive : ∀ v ∈ fiber k, v ≠ X.a e → v ≠ X.a d → ¬X.Active k v

namespace Pivot
variable (L : X.Pivot k)

lemma diff : L.e ≠ L.d := fun h => L.ne (congrArg X.a h)
lemma first : L.e ∈ X.outs k := by rw [L.eq];simp
lemma last : L.d ∈ X.outs k := by rw [L.eq];simp
lemma left : X.a L.e ∈ fiber k := (mem_filter.mp L.first).2.1
lemma right : X.a L.d ∈ fiber k := (mem_filter.mp L.last).2.1
include L in
lemma size : (X.outs k).card = 2 := by rw [L.eq,card_pair L.diff]

def active (A : X.Wire → V) :=
  Safe A X.b (X.a L.d) (fun e => decide (e ∈ X.insideAt k (X.a L.d)))

def request (A : X.Wire → V) (v : V) :=
  if v = X.a L.e then X.outs k else
  if v = X.a L.d ∧ L.active A then X.insideAt k (X.a L.d) else ∅

def Moved (A : X.Wire → V) := ∀ e ∈ X.outs k, A e = X.a L.e

lemma legal (h : X.Redirect A) (hc : Subcubic M) (hm : L.Moved A) :
    Bundle (L.request A) A X.b := by
  intro v hv
  by_cases hv' : v = X.a L.e
  · subst v
    simp only [request,ite_true]
    exact ⟨fun e he => mem_filter.mpr ⟨mem_univ _,.inl (hm _ he)⟩,
      h.both_safe hc L.left L.through hm⟩
  by_cases hq : v = X.a L.d ∧ L.active A
  · simp only [request,ite_eq_right hv',ite_eq_left hq]
    rw [hq.1]
    exact ⟨by rw [← h.inner_eq];exact filter_subset _ _,hq.2⟩
  simp [request,hv',hq] at hv

lemma quiet (h : X.Redirect A) (hc : Subcubic M) (hm : L.Moved A) (v) (hv : v ∈ fiber k)
    (he : v ≠ X.a L.e) (hd : v ≠ X.a L.d) :
    ¬ Safe A X.b v (fun e => decide (e ∈ Missing.inner A X.b (fiber k) v)) := by
  rw [h.inner_eq]
  intro hs
  apply L.inactive v hv he hd
  apply h.lower_safe hc _ hs
  intro e
  by_cases h₁ : part M (X.a e) = k
  · by_cases h₂ : X.b e ∈ fiber k
    · rw [h.fixed _ (h₁.trans (mem_fiber.mp h₂).symm)]
    have hh : e ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,mem_fiber.mpr h₁,h₂⟩
    rw [hm e hh]
    rw [L.eq,mem_insert,mem_singleton] at hh
    grind
  have := h.same e
  have := mem_fiber.mp hv
  grind

end Pivot
end Gap.Ear.Wiring
