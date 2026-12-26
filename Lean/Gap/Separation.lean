import Gap.Order
import Gap.Parity
import Gap.Links
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Nonseparable labelled multigraphs and vertex splitting

Lemma 5.2. Labels distinguish parallel edges. The two copies of a vertex
are the old vertex and an extra vertex, joined by a new label. Connectivity
after deletion is tested by colorings of the remaining vertices.
-/

namespace Gap.Separation
open Finset Links Labelled

variable {V E : Type} {L : Ends V E}

/-- The underlying simple graph forgets labels and orientations. -/
def graph (L : Ends V E) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∃ e, L.joins e i j
  symm := ⟨fun _ _ ⟨hn,e,he⟩ => ⟨hn.symm,e,he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj (hl : ∀ e, L.a e ≠ L.b e) (e : E) :
    (graph L).Adj (L.a e) (L.b e) :=
  ⟨hl e, e, Or.inl ⟨rfl, rfl⟩⟩

variable [Fintype V] [DecidableEq V]

/-- Connected with no cut vertex. In the two-vertex case this condition
alone allows a single edge, so bridgelessness is stated separately. -/
structure Nonseparable (L : Ends V E) : Prop where
  loopless : ∀ e, L.a e ≠ L.b e
  connected : (graph L).Connected
  noCut : TwoConnected (graph L)

theorem two_iff :
    TwoConnected (graph L) ↔
    ∀ r (c : V → Prop), (∀ e, L.a e ≠ r → L.b e ≠ r → (c (L.a e) ↔ c (L.b e))) →
      ∀ i j, i ≠ r → j ≠ r → (c i ↔ c j) := by
  classical
  constructor
  · intro h r c hc
    suffices step : ∀ i j, i ≠ r → j ≠ r → c i → c j from
      fun i j hi hj => ⟨step i j hi hj, step j i hj hi⟩
    intro i j hi hj hci
    by_contra hcj
    let S := univ.filter (fun k => k ≠ r ∧ c k)
    obtain ⟨u,hu,v,hv,hvr,_,e,he⟩ := h r S (by simp [S])
      ⟨i,by simp [S,hi,hci]⟩ ⟨j,by simp [S,hcj],hj⟩
    obtain ⟨hur,hcu⟩ := (mem_filter.mp hu).2
    apply hv
    refine mem_filter.mpr ⟨mem_univ _,hvr,?_⟩
    specialize hc e
    unfold Ends.joins at he
    grind
  · intro h r S hr hs ho
    by_contra! hno
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj,hjr⟩ := ho
    apply hj
    refine (h r (· ∈ S) ?_ i j (by grind) hjr).mp hi
    intro e ha hb
    constructor
    · intro ha'
      by_contra hb'
      exact hno _ ha' _ hb' hb ⟨by grind,e,Or.inl ⟨rfl,rfl⟩⟩
    · intro hb'
      by_contra ha'
      exact hno _ hb' _ ha' ha ⟨by grind,e,Or.inr ⟨rfl,rfl⟩⟩

/-- For at least three vertices the cut-vertex test by itself suffices. -/
theorem of_two (hl : ∀ e, L.a e ≠ L.b e) (h : TwoConnected (graph L))
    (hn : 3 ≤ Fintype.card V) :
    Nonseparable L ∧ noBridge L.a L.b := by
  classical
  refine ⟨⟨hl,?_,h⟩,?_⟩
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine ⟨?_⟩
    intro i j
    by_cases he : i = j
    · exact he ▸ SimpleGraph.Reachable.refl _
    obtain ⟨r,hri,hrj⟩ := third_vertex hn he
    have hc : ∀ e, L.a e ≠ r → L.b e ≠ r →
        ((graph L).Reachable i (L.a e) ↔ (graph L).Reachable i (L.b e)) :=
      fun e _ _ => ⟨fun a => a.trans (adj hl e).reachable,
        fun b => b.trans (adj hl e).symm.reachable⟩
    exact (two_iff.mp h r _ hc i j hri.symm hrj.symm).mp (SimpleGraph.Reachable.refl _)
  · intro S e ha hb
    obtain ⟨u,hu,v,hv,⟨_,d,hd⟩,hne⟩ := h.bridgeless hn S _ _ ha hb (adj hl e)
    unfold Ends.joins at hd
    exact ⟨d,by grind,by grind⟩

/-- Send the incidences marked true at z to the fresh copy. -/
def move (z : V) (side : E → Bool) (e : E) (v : V) : Option V :=
  if v = z ∧ side e then none else some v

/-- The label none joins the two copies of z. -/
def split (L : Ends V E) (z : V) (side : E → Bool) : Ends (Option V) (Option E) where
  a
    | none => some z
    | some e => move z side e (L.a e)
  b
    | none => none
    | some e => move z side e (L.b e)

variable {z : V} {side : E → Bool}

/-- Both lists of incidences at z are nonempty. -/
def Proper (L : Ends V E) (z : V) (side : E → Bool) : Prop :=
  ∀ k : Bool, ∃ e, side e = k ∧ (L.a e = z ∨ L.b e = z)

omit [Fintype V] in
@[simp] theorem project_move (z : V) (side : E → Bool) (e : E) (v : V) :
    (move z side e v).getD z = v := by
  unfold move
  split_ifs <;> simp_all

omit [Fintype V] in
theorem split_loopless (hl : ∀ e, L.a e ≠ L.b e) :
    ∀ e, (split L z side).a e ≠ (split L z side).b e := by
  rintro (_|e)
  · simp [split]
  · intro he
    exact hl e (by simpa [split] using congrArg (fun x => x.getD z) he)

omit [Fintype V] in
private theorem outside_neighbor (hl : ∀ e, L.a e ≠ L.b e)
    (hp : Proper L z side) (u : Option V) (hu : u.getD z = z) :
    ∃ v : V, v ≠ z ∧ ∃ e, (split L z side).joins e u (some v) := by
  obtain ⟨e,hk,he⟩ := hp u.isNone
  have hez : move z side e z = u := by
    cases u <;> simp_all [move]
  specialize hl e
  rcases he with ha|hb
  · have hb : L.b e ≠ z := by grind
    exact ⟨L.b e,hb,some e,Or.inl ⟨by simp [split,ha,hez],by simp [split,move,hb]⟩⟩
  · have ha : L.a e ≠ z := by grind
    exact ⟨L.a e,ha,some e,Or.inr ⟨by simp [split,move,ha],by simp [split,hb,hez]⟩⟩

theorem split_two (h : Nonseparable L) (hp : Proper L z side) :
    TwoConnected (graph (split L z side)) := by
  rw [two_iff]
  intro r c hc
  -- Away from the deleted vertex's projection, both representatives agree.
  have agree (u : Option V) (hu : u.getD z ≠ r.getD z) :
      u ≠ r ∧ (c u ↔ c (some (u.getD z))) := by
    refine ⟨by grind,?_⟩
    cases u with
    | some v => exact Iff.rfl
    | none =>
      have h₁ : some z ≠ r := by rintro rfl; exact hu rfl
      have h₂ : none ≠ r := by rintro rfl; exact hu rfl
      exact (hc none h₁ h₂).symm
  have old (e : E) (ha : L.a e ≠ r.getD z) (hb : L.b e ≠ r.getD z) :
      c (some (L.a e)) ↔ c (some (L.b e)) := by
    have h₁ := agree (move z side e (L.a e)) (by simpa)
    have h₂ := agree (move z side e (L.b e)) (by simpa)
    rw [project_move] at h₁ h₂
    exact h₁.2.symm.trans ((hc (some e) h₁.1 h₂.1).trans h₂.2)
  have rep (u : Option V) (hu : u ≠ r) :
      ∃ v, v ≠ r.getD z ∧ (c u ↔ c (some v)) := by
    by_cases hne : u.getD z ≠ r.getD z
    · exact ⟨_,hne,(agree u hne).2⟩
    have hz : u.getD z = z := by cases u <;> cases r <;> simp_all
    have hr : r.getD z = z := by grind
    obtain ⟨v,hv,e,he⟩ := outside_neighbor h.loopless hp u hz
    have hv' : some v ≠ r := by rintro rfl; exact hv hr
    refine ⟨v,by grind,?_⟩
    specialize hc e
    unfold Ends.joins at he
    grind
  intro i j hi hj
  obtain ⟨u,hu,hi'⟩ := rep i hi
  obtain ⟨v,hv,hj'⟩ := rep j hj
  exact hi'.trans ((two_iff.mp h.noCut _ (fun x => c (some x)) old u v hu hv).trans hj'.symm)

/-- Lemma 5.2, splitting. Both conclusions hold even if the original
graph had a bridge, since a proper split excludes the one-edge case. -/
theorem split_preserves (h : Nonseparable L) (hp : Proper L z side) :
    Nonseparable (split L z side) ∧ noBridge (split L z side).a (split L z side).b := by
  obtain ⟨e,_⟩ := hp true
  have hn : 1 < Fintype.card V :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨L.a e,L.b e,h.loopless e⟩
  exact of_two (split_loopless h.loopless) (split_two h hp)
    (by rw [Fintype.card_option]; omega)

end Gap.Separation
