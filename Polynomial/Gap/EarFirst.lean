import Gap.EarTurn

/-!
# Two sides of the first ear in a labelled block

The turn labels are actual incidence labels of the unsplit graph.
Every consecutive step of the route is supported by an original label,
and its two root contacts lie on the specified opposite sides.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E P : Type} [DecidableEq V] {L : Ends V E} {z q : V} {side : E → Bool}

abbrev Incident (L : Ends V E) (q : V) := {e : E // L.a e = q ∨ L.b e = q}

def far (L : Ends V E) (z : V) (side : E → Bool) (q : V) (e : E) :=
  let H := split L z side
  if H.a (some e) = some q then H.b (some e) else H.a (some e)

lemma at_q (hq : q ≠ z) (e : E) :
    ((split L z side).a (some e) = some q ∨ (split L z side).b (some e) = some q) ↔
      (L.a e = q ∨ L.b e = q) := by
  simp only [split,move]
  split_ifs <;> grind

lemma far_end (hq : q ≠ z) {e} (he : L.a e = q ∨ L.b e = q) :
    (split L z side).joins (some e) (some q) (far L z side q e) := by
  have h := (at_q (L:=L) (side:=side) hq e).mpr he
  unfold Ends.joins far
  dsimp only
  split <;> tauto

lemma far_unique (hl : ∀ e, L.a e ≠ L.b e) (_hq : q ≠ z)
    {v e} (hj : (split L z side).joins (some e) (some q) v) :
    far L z side q e = v := by
  have hh := split_loopless (z:=z) (side:=side) hl (some e)
  unfold far
  dsimp only
  unfold Ends.joins at hj
  split <;> grind

abbrev real (L : Ends V E) (z : V) (side : E → Bool) :=
  without (graph (split L z side)) (some z) none

lemma real_label {i j} (h : (real L z side).Adj i j) :
    ∃ e, (split L z side).joins (some e) i j := by
  obtain ⟨⟨_,_|e,he⟩,h1,h2⟩ := h
  · simp only [Ends.joins,split] at he
    grind
  exact ⟨e,he⟩

lemma first_label {i} (h : (real L z side).Adj (some z) i) :
    ∃ e, side e = false ∧ (L.a e = z ∨ L.b e = z) ∧
      (split L z side).joins (some e) (some z) i := by
  obtain ⟨e,he⟩ := real_label h
  refine ⟨e,?_,?_,he⟩ <;> simp only [Ends.joins,split,move] at he <;> split_ifs at he <;> grind

lemma last_label {i} (h : (real L z side).Adj i none) :
    ∃ e, side e = true ∧ (L.a e = z ∨ L.b e = z) ∧
      (split L z side).joins (some e) i none := by
  obtain ⟨e,he⟩ := real_label h
  refine ⟨e,?_,?_,he⟩ <;> simp only [Ends.joins,split,move] at he <;> split_ifs at he <;> grind

omit [DecidableEq V] in
lemma allowed_connected {allow : E → E → Prop} (ha : Allowed L q allow) :
    Connected (fun i j : Incident L q => allow i.val j.val) := by
  rintro p ⟨i,hi⟩ ⟨j,hj⟩
  let f (e : E) := if h : L.a e = q ∨ L.b e = q then decide (p ⟨e,h⟩) else false
  have he (v : Incident L q) : f v.val = decide (p v) := by simp [f,v.property]
  have hf : Proper L q f := by
    rintro (_|_)
    · exact ⟨j.val,by rw [he]; simp [hj],j.property⟩
    · exact ⟨i.val,by rw [he]; simp [hi],i.property⟩
  obtain ⟨a,b,ha,hb,h1,h2,h3⟩ := ha f hf
  refine ⟨⟨a,h1⟩,⟨b,h2⟩,?_,?_,h3⟩
  · exact of_decide_eq_true ((he ⟨a,h1⟩).symm.trans ha)
  exact of_decide_eq_false ((he ⟨b,h2⟩).symm.trans hb)

variable [Fintype V]

theorem first (h : Nonseparable L) (hs : Proper L z side) (hq : q ≠ z)
    {allow : E → E → Prop} (ha : Allowed L q allow) :
    ∃ (i j : E) (l m : List (Option V)), i ≠ j ∧ allow i j ∧
      (split L z side).joins (some i) (some q) (far L z side q i) ∧
      (split L z side).joins (some j) (some q) (far L z side q j) ∧
      Turn (graph (split L z side)) (some z) none (some q)
        (far L z side q i) (far L z side q j) l m := by
  let H := split L z side
  let u (i : Incident L q) := far L z side q i.val
  have hl := split_loopless (z:=z) (side:=side) h.loopless
  have lab (i : Incident L q) : (graph H).Adj (some q) (u i) := by
    have he := far_end (side:=side) hq i.property
    refine ⟨?_,some i.val,he⟩
    have h' := hl (some i.val)
    change H.joins (some i.val) (some q) (u i) at he
    change H.a (some i.val) ≠ H.b (some i.val) at h'
    unfold Ends.joins at he
    grind
  have all (v) (hv : (graph H).Adj (some q) v) : ∃ i, u i = v := by
    obtain ⟨_,_|e,he⟩ := hv
    · simp [H,Ends.joins,split,hq.symm] at he
    have hi := (at_q (L:=L) (side:=side) hq e).mp
      (he.imp (fun h => h.1) (fun h => h.2))
    exact ⟨⟨e,hi⟩,far_unique h.loopless hq he⟩
  obtain ⟨i,j,l,m,ha,ht⟩ := turn (split_preserves h hs).1.noCut (Option.some_ne_none z)
    (mt Option.some.inj hq.symm) (by simp) lab all (allowed_connected ha)
  refine ⟨i.val,j.val,l,m,?_,ha,far_end hq i.property,far_end hq j.property,ht⟩
  intro he
  have hij : i = j := Subtype.ext he
  subst j
  exact ht.disjoint ht.left.first ht.right.first

theorem first_ports [DecidableEq P] [Fintype E]
    (h : Nonseparable L) (hs : Proper L z side) (hq : q ≠ z)
    (port : E → P) {allow : P → P → Prop}
    (hn : 2 ≤ ((inc L.a L.b q).image port).card)
    (hc : PortConnected ((inc L.a L.b q).image port) allow) :
    ∃ (i j : E) (l m : List (Option V)), i ≠ j ∧ (port i ≠ port j ∧ allow (port i) (port j)) ∧
      (split L z side).joins (some i) (some q) (far L z side q i) ∧
      (split L z side).joins (some j) (some q) (far L z side q j) ∧
      Turn (graph (split L z side)) (some z) none (some q)
        (far L z side q i) (far L z side q j) l m :=
  first h hs hq (hc.allowed rfl hn)

end Gap.Ear
