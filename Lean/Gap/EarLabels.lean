import Gap.EarAttach

/-!
# Selecting the original labels of the two sides

The center keeps both its prescribed labels. No label is repeated,
even for a two-edge ear with parallel incidences at the unsplit root.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation
open scoped Classical
variable {V E : Type} {G : SimpleGraph V} {s t q x y : V} {l m : List V}

lemma Route.nonempty (p : Route G x s l) : 0 < l.length :=
  List.length_pos_iff.mpr (by intro e; have := p.first; simp [e] at this)

lemma Route.zero (p : Route G x s l) (q : V) : dst q l ⟨0,p.nonempty⟩ = x := by
  cases p <;> rfl

lemma Turn.targets (h : Turn G s t q x y l m) : Function.Injective (target q l m) := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (h.nodup₁.get_inj_iff.mp he)
  · have hm : dst q l i = dst q m j := he
    exact (h.disjoint (dst_mem q l i) (hm.symm ▸ dst_mem q m j)).elim
  · have hm : dst q m i = dst q l j := he
    exact (h.disjoint (dst_mem q l j) (hm ▸ dst_mem q m i)).elim
  · exact congrArg Sum.inr (h.nodup₂.get_inj_iff.mp he)

lemma Turn.center (h : Turn G s t q x y l m) (e : Arc l m) :
    source q l m e = q ↔
      e = .inl ⟨0,h.left.nonempty⟩ ∨ e = .inr ⟨0,h.right.nonempty⟩ := by
  constructor
  · cases e with
    | inl i =>
      intro he
      have hh : i.castSucc = 0 := point_inj h.nodup₁ h.avoids₁ he
      exact .inl (congrArg Sum.inl (Fin.ext (congrArg (@Fin.val (l.length+1)) hh)))
    | inr i =>
      intro he
      have hh : i.castSucc = 0 := point_inj h.nodup₂ h.avoids₂ he
      exact .inr (congrArg Sum.inr (Fin.ext (congrArg (@Fin.val (m.length+1)) hh)))
  · rintro (rfl|rfl) <;> rfl

variable [DecidableEq V]

lemma Turn.label_inj (h : Turn G s t q x y l m) {H : Ends V E}
    {label : Arc l m → E} (hj : ∀ e, H.joins (label e) (source q l m e) (target q l m e)) :
    Function.Injective label := by
  intro i j he
  apply h.targets
  have hi := hj i
  rw [he] at hi
  have hj := hj j
  have hd := h.order.2.2 i
  have hd' := h.order.2.2 j
  unfold Ends.joins at hi hj
  grind

section
variable {L : Ends V E} {z : V} {side : E → Bool} {u : Option V}
    {a b : E} {p r : List (Option V)}

lemma arm_labels (h : Route (real L z side) u (some z) p ∨ Route (real L z side) u none p)
    (ha : (split L z side).joins (some a) (some q) u)
    (hq : q ≠ z) (hl : ∀ e, L.a e ≠ L.b e) :
    ∃ label : Fin p.length → E, (∀ i, i.val = 0 → label i = a) ∧
      ∀ i, (split L z side).joins (some (label i)) (src (some q) p i) (dst (some q) p i) := by
  have hqn : some q ≠ u := by
    have hn := split_loopless (z:=z) (side:=side) hl (some a)
    unfold Ends.joins at ha
    grind
  have he : (real L z side).Adj (some q) u :=
    ⟨⟨hqn,some a,ha⟩,fun h => hq (Option.some.inj h.1),fun h => Option.some_ne_none _ h.1⟩
  have hh (i : Fin p.length) : ∃ d, (i.val = 0 → d = a) ∧
      (split L z side).joins (some d) (src (some q) p i) (dst (some q) p i) := by
    rcases i with ⟨i,hi⟩
    by_cases hn : i = 0
    · subst i
      have hd : dst (some q) p ⟨0,hi⟩ = u := h.elim (fun h => h.zero _) (fun h => h.zero _)
      exact ⟨a,fun _ => rfl,by rw [hd]; exact ha⟩
    have hr := h.elim (fun h => arm_edge he h ⟨i,hi⟩) (fun h => arm_edge he h ⟨i,hi⟩)
    obtain ⟨d,hd⟩ := real_label hr
    exact ⟨d,fun h => (hn h).elim,hd⟩
  choose label hz hj using hh
  exact ⟨label,hz,hj⟩

lemma labels (hl : ∀ e, L.a e ≠ L.b e) (hq : q ≠ z)
    (ha : (split L z side).joins (some a) (some q) (far L z side q a))
    (hb : (split L z side).joins (some b) (some q) (far L z side q b))
    (h : Turn (graph (split L z side)) (some z) none (some q)
        (far L z side q a) (far L z side q b) p r) :
    ∃ label : Arc p r → E, Function.Injective label ∧
      label (.inl ⟨0,h.left.nonempty⟩) = a ∧ label (.inr ⟨0,h.right.nonempty⟩) = b ∧
      ∀ i, (split L z side).joins (some (label i)) (source (some q) p r i)
        (target (some q) p r i) := by
  obtain ⟨d,hd,hj⟩ := arm_labels (.inl h.left) ha hq hl
  obtain ⟨k,hk,hj'⟩ := arm_labels (.inr h.right) hb hq hl
  let label := Sum.elim d k
  have he (i : Arc p r) : (split L z side).joins (some (label i)) (source (some q) p r i)
      (target (some q) p r i) := by
    cases i with
    | inl i => exact hj i
    | inr i => exact hj' i
  exact ⟨label,fun _ _ hh => h.label_inj (label:=some ∘ label) he (congrArg some hh),
    hd _ rfl,hk _ rfl,he⟩

end
end Gap.Ear
