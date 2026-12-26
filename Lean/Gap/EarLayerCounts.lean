import Gap.EarLayerSolid

/-! # Internal tree members have a bypass whenever they need two exits -/
noncomputable section
namespace Gap.Ear.Layer.Frame
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} [Fintype W] [Fintype J] {P : Plan L K D side A F r} (Y : Frame P W J)


lemma below (i : ↥D) (hi : i.val ∈ Y.used) :
    ∃ e : Y.Index, Y.start e = i.val := by
  obtain ⟨u,hu⟩ := Y.M.of_visited ((Y.in_used i).mp hi)
  obtain ⟨e,he⟩ := Y.M.goes u (by rw [hu];exact (P.node_ne i).1)
  have h' : Y.tail e = node i := (congrArg Y.M.p he).trans hu
  let d : Y.Index := ⟨e,mt (Y.dummy e).mp (h' ▸ (P.node_ne i).2)⟩
  exact ⟨d,congrArg Subtype.val (Option.some.inj (Option.some.inj ((Y.start_node d).symm.trans h')))⟩

lemma tail_eq {e : Y.Index} {i : ↥D} (h : Y.start e = i.val) :
    Y.tail e.val = node i :=
  (Y.start_node _).trans (congrArg node (Subtype.ext h))

lemma start_eq {e : Y.Index} {i : ↥D} (h : Y.tail e.val = node i) :
    Y.start e = i.val :=
  congrArg Subtype.val (Option.some.inj (Option.some.inj ((Y.start_node e).symm.trans h)))

lemma pair_kept (e d : Y.Index) (hn : e ≠ d) (i : ↥D) (he : Y.start e = i.val)
    (hd : Y.start d = i.val) : P.B.Kept (need A) (node i) := by
  by_contra hh
  have hx : ¬P.B.Kept (need A) (Y.tail e.val) := by rwa [Y.tail_eq he]
  exact hn (Subtype.ext ((Y.M.remote _ hx).unique rfl
    (Y.M.injective ((Y.tail_eq hd).trans (Y.tail_eq he).symm))))

lemma two (e d j : Y.Index) (i : ↥D) (he : Y.start e = i.val) (hd : Y.start d = i.val)
    (hj : Y.start j = i.val) (hne : e ≠ d) (hne' : e ≠ j) : d = j := by
  have hk := Y.pair_kept e d hne i he hd
  have hm : P.B.Kept (need A) (Y.tail e.val) := by rwa [Y.tail_eq he]
  exact Subtype.ext (Y.M.trunk _ hm (Y.M.tail_ne e.val) e.val d.val j.val rfl
    (Y.M.injective ((Y.tail_eq hd).trans (Y.tail_eq he).symm))
    (Y.M.injective ((Y.tail_eq hj).trans (Y.tail_eq he).symm))
    (mt Subtype.ext hne) (mt Subtype.ext hne'))

variable [Fintype V]

def costly (L : Ends V E) (F : SimpleGraph V) (A : V → Prop) (i : V) :=
  ¬ A i ∨ Contraction.Noncut (graph L) i ∧ 2 ≤ (neigh F i).card

lemma child (i : ↥D) (hk : P.B.Kept (need A) (node i)) (hp : costly L F A i.val) :
    (P.B.pruned (need A)).hasChild ⟨node i,hk⟩ := by
  by_contra h
  obtain ⟨j,hj,hA⟩ := P.B.kept_leaf (need A) ⟨node i,hk⟩
    (fun he => (P.node_ne i).1 (congrArg Subtype.val he)) h
  have heq : i = j := Option.some.inj (Option.some.inj hj)
  subst j
  obtain ⟨hn,hd⟩ := hp.resolve_left (not_not.mpr hA)
  have he (x) (hx : x ∈ neigh F i.val) : fold r (P.B.parent (node i)) = x := by
    have ha := mem_neigh.mp hx
    obtain ⟨w,hw,hk',h₁|h₂⟩ := P.kept i hn x ha
    · rw [h₁,hw]
    exact (h ⟨⟨w,hk'⟩,fun h' => ha.ne ((congrArg (fold r) (congrArg Subtype.val h'.symm)).trans hw),
      Subtype.ext h₂⟩).elim
  have hle : (neigh F i.val).card ≤ 1 :=
    card_le_one.mpr (fun u hu v hv => (he _ hu).symm.trans (he _ hv))
  omega

end Gap.Ear.Layer.Frame
