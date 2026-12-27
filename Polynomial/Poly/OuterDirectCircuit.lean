import Poly.OuterDirectCycleBits
import Poly.OuterDirectMixed
import Poly.OuterDirectCopies

/-! # Local rules for the switched program

For ordinary circuits one program handles roots, arbitrary reservations,
a retained pair, or a pair that is saturated at a cubic incidence.
No choice of the doubled edges has to be transmitted to the program.
-/
namespace Poly.Outer.Direct
open Finset Gap Gap.Accounts Gap.Assembly Gap.Missing Gap.Labelled Gap.Ear Gap.Contraction
open scoped Classical

section General
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : SimpleGraph V} {a b : E → V} {R S : Finset V} {P : V → Finset E}
  {D : E → Finset E} {rank : V → ℕ} {c : ℝ}

theorem Rule.keep (h : Rule G a b S R rank c P) (he : ∀ e, a e ∈ S → D e = ∅) :
    Modified G a b S R rank c P (swap D) :=
  h.modified (fun _ e hv => by simp [swap,he e hv])

def SwitchAt (a b : E → V) (S : Finset V) (D : E → Finset E) :=
  ∀ e, a e ∈ S → D e = if b e ∈ S then internals a b S else ∅

omit [Fintype V] in
theorem SwitchAt.reflects [DecidableEq E] (hd : SwitchAt a b S D) (hl : ∀ e, a e ≠ b e)
    {C : E → Bool} {W : E → ℕ} (r : E → Bool)
    (hw : ∀ e ∈ internals a b S,
      Even (W e + if swap (fun _ => internals a b S) C e then 1 else 0)) :
    Reflects a b S (swap D C) (matrix a b (cycleCount a b S W r C)) := by
  refine matrix_reflects hl ?_
  intro e
  by_cases ha : a e ∈ S
  · by_cases hb : b e ∈ S
    · have h := hw e (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
      simp only [cycleCount,swap,hd e ha,internals,outgoing,mem_filter,mem_univ,ha,hb,
        true_and,not_true,ite_true,ite_false,add_zero] at h ⊢
      exact h
    have hs : swap D C e = C e := by simp [swap,hd e ha,hb]
    cases hx : C e <;> cases hy : r e <;>
      simp [cycleCount,internals,outgoing,ha,hb,copies,hs,hx,hy]
  simp [cycleCount,internals,outgoing,ha]

omit [Fintype V] in
theorem retained {I : Type} [Fintype I] {p : I → ℝ} {B : I → E → Bool}
    (hw : Law a b p B) (i : I) (hi : 0 < p i)
    {v : V} (hd : (inc a b v).card = 3) {U : Finset E}
    (hs : U ⊆ inc a b v) (h2 : 2 ≤ U.card) :
    ∃ e ∈ U, B i e = true := by
  have he := hw.saturated i hi v hd
  by_contra! hn
  let A := (inc a b v).filter fun e => B i e = true
  have hh : Disjoint U A := disjoint_left.mpr fun e h h' => by
    have := (mem_filter.mp h').2
    simp [hn e h] at this
  have hu := card_le_card (union_subset hs (show A ⊆ inc a b v from filter_subset _ _))
  rw [card_union_of_disjoint hh,hd,show A.card = 2 from he] at hu
  omega

/-- Alternatives for ensuring a positive exit, tested only on an
unrooted member. The last alternative uses saturation from the global law. -/
def Escape (a b : E → V) (S : Finset V) (P : V → Finset E) (r : E → Bool) :=
  (∃ e ∈ outgoing a b S, r e = true) ∨
  (∃ v ∈ S, (P v).card = 2 ∧ P v ⊆ outgoing a b S) ∨
  ∃ v, (inc a b v).card = 3 ∧ ∃ U ⊆ inc a b v, U ⊆ outgoing a b S ∧ 2 ≤ U.card

omit [Fintype V] in
theorem Escape.used {I : Type} [Fintype I] {p : I → ℝ} {B : I → E → Bool} {r : E → Bool}
    (h : Escape a b S P r) (hw : Law a b p B) (i : I) (hi : 0 < p i)
    (he : Equipped P S p B) : ∃ e ∈ outgoing a b S, 0 < copies r (B i) e := by
  rcases h with ⟨e,he,hr⟩|⟨v,hv,hp,hs⟩|⟨v,hd,U,hu,hs,h2⟩
  · exact ⟨e,he,by cases hx : B i e <;> simp [copies,hx,hr]⟩
  · obtain ⟨e,he,hb⟩ := he.1 i v hv hp
    exact ⟨e,hs he,by simp [copies,hb]⟩
  obtain ⟨e,he,hb⟩ := retained hw i hi hd hu h2
  exact ⟨e,hs he,by simp [copies,hb]⟩

end General

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  {X : Wiring C.packing G} {k : C.Piece} {P : V → Finset X.Wire}
  {R : Finset V} {D : X.Wire → Finset X.Wire}

theorem circuit (hd : SwitchAt X.a X.b (fiber k) D) (ho : X.Down k)
    (hi : ∀ v ∈ fiber k, (X.insideAt k v).card = 2) (hn : 4 ≤ (fiber k).card)
    (r : X.Wire → Bool) (he : Disjoint (fiber k) R → Escape X.a X.b (fiber k) P r) :
    Modified G X.a X.b (fiber k) R X.level
      (4 * (((fiber k).card : ℝ) - 1) + ∑ e ∈ X.outs k, price r e) P (swap D) := by
  intro I inst p B hw hp hh
  have hc : (X.J k).card = (fiber k).card := internal_count (fun e => (X.physical e).ne) hi
  obtain ⟨U,hU,hpar,hcost⟩ := circuit_bits (J:=X.J k) (by rw [hc]; exact hn)
    p B hw.pos hw.prob (fun e _ => hw.marginal e)
  have hx (i : I) (h : Disjoint (fiber k) R) : ∃ e ∈ X.outs k, 0 < copies r (B i) e :=
    (he h).used hw i (hp i) hh
  refine ⟨fun i => matrix X.a X.b (cycleCount X.a X.b (fiber k) (U i) r (B i)),
    fun i => Wiring.toggle_local (X:=X) (k:=k) (r:=r) ho (hU i) hi (hx i),
    fun i => hd.reflects (C:=B i) (W:=U i) (fun e => (X.physical e).ne) r (hpar i),?_⟩
  rw [cycle_price (hw.restrict (fiber k)) U r]
  rw [hc] at hcost
  exact add_le_add_left hcost _

theorem circuit_pair (hd : SwitchAt X.a X.b (fiber k) D) (ho : X.Down k)
    (hi : ∀ v ∈ fiber k, (X.insideAt k v).card = 2) (hn : 4 ≤ (fiber k).card)
    (hx : (X.outs k).card = 2)
    (he : Escape X.a X.b (fiber k) P (fun _ => false)) :
    Modified G X.a X.b (fiber k) ∅ X.level (4 * ((fiber k).card : ℝ)) P (swap D) := by
  apply Modified.mono (circuit hd ho hi hn (fun _ => false) (fun _ => he))
  simp [price,hx]
  linarith

end Poly.Outer.Direct
