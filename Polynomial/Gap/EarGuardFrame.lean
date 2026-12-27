import Gap.EarGuardRail

/-! # Pruned frames retaining each prescribed physical edge -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} {P : Plan L K D side A F r}

abbrev Twig (P : Plan L K D side A F r) := P.B.KeptV (need A)
abbrev Plan.dummy (P : Plan L K D side A F r) : Twig P := ⟨P.u,P.kept_copy⟩
abbrev Plan.T (P : Plan L K D side A F r) := P.B.pruned (need A)

structure Guarded (Z : Rail L F) (R : Rims L) [Fintype W] [Fintype J] (Y : Frame P W J) where
  loaded : Loaded Z P
  t : Twig P → Option ℕ
  dummy : t P.dummy = none
  held : ∀ (i : J) (d : Live L K D), (pair L K D side).joins (some d) (Y.tail i) (Y.head i) →
    Z.label (fold r (Y.tail i)) (fold r (Y.head i)) = some d.val → Y.label i = some d
  site : ∀ v : Twig P, ∀ i : Y.Index, Y.tail i.val = v.val → Y.head i.val = (P.T.parent v).val →
    t v = some (((R (fold r (Y.head i.val))).port (Y.edge i)).val)
  guard : P.T.Guard t P.dummy Subtype.val Y.tail Y.head

theorem protect [Fintype V] (Z : Rail L F) (R : Rims L)
    (hd : Block L K D f) (hk : Cohesive (graph L) K) (hl : ∀ e, L.a e ≠ L.b e)
    (hs : Request L K side) (hP : Loaded Z P) :
    ∃ (W J : Type) (_ : Fintype W) (_ : Fintype J) (Y : Frame P W J), Nonempty (Guarded Z R Y) := by
  have hc := split_preserves (hd.nonseparable hk hl hs) (hd.proper hs)
  obtain ⟨z,_,_⟩ := P.below
  have : Nonempty ↥D := ⟨z⟩
  have hn : 3 ≤ Fintype.card (Pt D) := by
    unfold Pt
    rw [Fintype.card_option,Fintype.card_option]
    have : 0 < Fintype.card ↥D := Fintype.card_pos
    omega
  have : Nontrivial (P.B.KeptV (need A)) :=
    ⟨⟨⟨P.u,P.kept_copy⟩,⟨P.B.root,.inl rfl⟩,fun h => P.apart (congrArg Subtype.val h)⟩⟩
  let H := pair L K D side
  have choice (x y : Pt D) : ∃ e, ((graph H).Adj x y → H.joins e x y) ∧
      ∀ d : Live L K D, H.joins (some d) x y →
        Z.label (fold r x) (fold r y) = some d.val → e = some d := by
    by_cases h : ∃ d : Live L K D, H.joins (some d) x y ∧ Z.label (fold r x) (fold r y) = some d.val
    · obtain ⟨d,hj,he⟩ := h
      exact ⟨_,fun _ => hj,fun c _ hc => congrArg some (Subtype.ext (Option.some.inj (he.symm.trans hc)))⟩
    by_cases ha : (graph H).Adj x y
    · obtain ⟨d,hd⟩ := ha.2
      exact ⟨_,fun _ => hd,fun d hd he => (h ⟨d,hd,he⟩).elim⟩
    exact ⟨none,fun hh => (ha hh).elim,fun d hd he => (h ⟨d,hd,he⟩).elim⟩
  choose label hj he using choice
  let mark (y x : Pt D) := (label x y).map (fun d => ((R (fold r y)).port d.val).val)
  obtain ⟨W,J,instW,instJ,M,hb,hguard,ht⟩ :=
    P.B.construct_guard (need A) _ mark ⟨P.u,P.kept_copy⟩ P.parent
      P.copy_child hc.1.noCut hn (fun i _ => P.adj i)
  let Y : Frame P W J := ⟨hl,M,hb,ht,fun e => label (M.p (M.a e)) (M.p (M.b e)),
    fun e => hj _ _ (M.physical e)⟩
  refine ⟨_,_,instW,instJ,Y,⟨⟨hP,fun v => mark (P.B.parent v.val) v.val,?_,fun i => he _ _,?_,hguard⟩⟩⟩
  · obtain ⟨i,ha,hb⟩ := M.tree _ P.kept_copy P.apart
    have h := (Y.dummy i).mpr ha
    change label (M.p (M.a i)) (M.p (M.b i)) = none at h
    rw [ha,hb] at h
    change mark (P.B.parent P.u) P.u = none
    unfold mark; rw [h];rfl
  intro v i ha hb
  change Y.head i.val = P.B.parent v.val at hb
  unfold mark; rw [← hb,← ha]
  change (Y.label i.val).map (fun d => ((R (fold r (Y.head i.val))).port d.val).val) = _
  rw [Y.eq_live];rfl

end Gap.Ear.Layer
