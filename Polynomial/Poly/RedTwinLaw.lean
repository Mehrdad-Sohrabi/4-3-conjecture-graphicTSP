import Poly.RedTwinOrder
import Poly.RedTwinMachine

/-! # The implemented pair lottery hits an actual source exit in every row -/
namespace Poly.Unlock.RedTwin
open GraphicTSP Finset Poly.Outer Poly.Coupling.Source Poly.Unlock.Order
open Gap Gap.Links Gap.Labelled Gap.Separation Gap.Terminal Gap.Replacement Gap.Circle.Stem
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {L : Ends V E} {J : MGraph} {s t : V}
    {f : V → ℕ} {a b : E → V} {R : E → Bool}

lemma read_requests (x v : ℕ) (j : Slots) :
    (requests x j).getD v [] = if v = x then [j.1,j.2] else [] := by
  unfold requests
  by_cases hv : v < x+1
  · rw [List.getD_eq_getElem _ _ (by simpa using hv),List.getElem_map,List.getElem_range]
  rw [List.getD_eq_default _ _ (by simp;omega),ite_eq_right (show v ≠ x by omega)]

def ticket (s : V) (j k : E) (v : V) : Finset (Option E) :=
  if v = s then {some j,some k} else ∅

theorem Rotor.safe (h : Rotor G L s t f a b R) {j k : E} (hj : a j = s) (hk : a k = s) :
    Missing.Bundle (ticket s j k) (aug L.a t) (aug L.b s) := by
  intro v hv
  have he : v = s := by by_contra he; simp [ticket,he] at hv
  subst v
  constructor
  · rw [← h.incidence]
    intro e he
    simp [ticket] at he
    rcases he with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,Or.inl hj⟩
    exact mem_filter.mpr ⟨mem_univ _,Or.inl hk⟩
  refine ⟨some j,Option.none,b j,t,by simp [ticket],by simp [ticket],?_,Or.inr ⟨rfl,rfl⟩,h.outside j⟩
  have hh := h.ends j
  rw [hj] at hh
  unfold Ends.joins at hh
  exact hh.imp id And.symm

variable (d : Encoding L.a L.b J)

def slots (s t : V) (j k : E) : Slots :=
  (((Order.extend d t s).idx (some j)).val,((Order.extend d t s).idx (some k)).val)

lemma slot_request (s t : V) (j k : E) :
    Requests (Order.extend d t s) (requests (d.name s) (slots d s t j k)) (ticket s j k) := by
  constructor
  intro v i
  change i ∈ (requests (d.name s) (slots d s t j k)).getD (d.name v) [] ↔ _
  rw [read_requests]
  by_cases hv : v = s
  · subst v
    simp [ticket,slots,eq_comm]
  simp [ticket,hv,d.name.injective.ne hv]

lemma slots_mem (s t : V) (j k : E) : slots d s t j k ∈ pairs (base d s t) :=
  List.mem_flatMap.mpr ⟨_,List.mem_range.mpr ((Order.extend d t s).idx (some j)).isLt,
    List.mem_map.mpr ⟨_,List.mem_range.mpr ((Order.extend d t s).idx (some k)).isLt,rfl⟩⟩

theorem lottery (h : Basis G L s t) (ho : Rotor G L s t f a b R) :
    ∃ (z : Slots) (P : V → Finset (Option E)), z ∈ pairs (base d s t) ∧
      Bundled (Order.extend d t s) P (Outer.joint (query (base d s t,z))) ∧
      (P s).card = 2 ∧ ∀ e ∈ P s, ∃ j, e = some j ∧ a j = s := by
  obtain ⟨j,k,l,hjk,_,_,hh⟩ := card_eq_three.mp ho.cubic
  have hj : a j = s := (mem_filter.mp (show j ∈ exits a s by simp [hh])).2
  have hk : a k = s := (mem_filter.mp (show k ∈ exits a s by simp [hh])).2
  have hl : ∀ e, aug L.a t e ≠ aug L.b s e := by
    rintro (_|e)
    · exact h.different.symm
    exact h.loopless e
  refine ⟨_,ticket s j k,slots_mem d s t j k,
    (slot_request d s t j k).bundle hl (ho.safe hj hk) ho.bridge,by simp [ticket,hjk],?_⟩
  intro e he
  simp [ticket] at he
  rcases he with rfl|rfl <;> exact ⟨_,rfl,by assumption⟩

structure Ledger (G : SimpleGraph V) (s t : V) (a b : E → V) (R : E → Bool)
    (I : Type) [Fintype I] (w : I → ℝ) (C : I → E → Bool) (D : I → Bool) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  unit : ∑ i, w i = 1
  single : ∀ e, Patches.Earning w (fun i => C i e)
  target : Patches.Earning w D
  valid : ∀ i, Physical G (matrix a b (copies R (C i)))
  odd : ∀ i z, Odd (deg (matrix a b (copies R (C i))) z) ↔ D i = true ∧ (z = s ∨ z = t)

theorem Rotor.ledger (h : Rotor G L s t f a b R)
    {P : V → Finset (Option E)} {p : Coupling.Law (List Bool)}
    (hp : Bundled (Order.extend d t s) P p) (hc : (P s).card = 2)
    (ha : ∀ e ∈ P s, ∃ j, e = some j ∧ a j = s) :
    let C := (Order.extend d t s).row p
    Ledger G s t a b R (Kernel.Idx p) (Kernel.weight p) (fun i e => C i (some e))
      (fun i => C i Option.none) := by
  let C := (Order.extend d t s).row p
  have hr (i : Kernel.Idx p) := RedTwin.realize a b s t h.adj f h.descend R h.covered (C i)
    (by
      obtain ⟨e,he,hh⟩ := hp.hits i s hc
      obtain ⟨j,rfl,hj⟩ := ha e he
      exact ⟨j,hj,hh⟩)
    (fun v => by rw [h.incidence];exact hp.valid i v)
  refine ⟨hp.accounts.pos,hp.accounts.prob,fun e => hp.accounts.marginal (some e),
    hp.accounts.marginal Option.none,?_,?_⟩
  · intro i
    cases hh : C i Option.none with
    | false =>
      have hs := (hr i).1 hh
      exact ⟨hs.symm,hs.supp,hs.conn⟩
    | true =>
      have hs := (hr i).2 hh
      exact ⟨hs.symm,hs.supp,hs.conn⟩
  · intro i z
    change _ ↔ C i Option.none = true ∧ _
    cases hh : C i Option.none with
    | false =>
      simp only [Bool.false_eq_true,false_and,iff_false]
      exact Nat.not_odd_iff_even.mpr (((hr i).1 hh).even z)
    | true =>
      simp only [true_and]
      exact ((hr i).2 hh).odd z

end Poly.Unlock.RedTwin
