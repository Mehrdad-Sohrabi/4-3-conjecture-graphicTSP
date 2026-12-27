import Gap.EarLayerLabels

/-! # Routes between requested boundary labels survive contraction -/
noncomputable section
namespace Gap.Ear.Layer.Frame
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} [Fintype W] [Fintype J] {P : Plan L K D side A F r} (Y : Frame P W J)


lemma start_node (e : Y.Index) :
    Y.tail e.val = node ⟨_,Y.start_mem e⟩ :=
  (Y.levels e).1.symm.trans (Y.pos_mem e (Y.start_mem e))

lemma stop_node (e : Y.Index) (h : Y.stop e ∈ K) :
    Y.head e.val = node ⟨_,Y.stop_mem e h⟩ :=
  (Y.levels e).2.symm.trans (Y.pos_mem e (Y.stop_mem e h))

lemma dummy_same (e : J) (he : Y.label e = none) (y : V) :
    fold y (Y.tail e) = fold y (Y.head e) := by
  have h := (Y.dummy e).mp he
  have hh : Y.head e = P.B.root := Y.top _ h
  rw [h,hh]
  rcases P.copies with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> rfl

lemma head_color (hD : D ⊆ K) (c : V → Prop) (y : V) (hy : y ∉ K)
    (ho : ∀ i ∉ K, ∀ j ∉ K, c i ↔ c j) (e : Y.Index) :
    c (fold y (Y.head e.val)) ↔ c (Y.stop e) := by
  by_cases hm : Y.stop e ∈ K
  · rw [Y.stop_node e hm]; rfl
  have hs : Y.stop e ∉ D := mt (fun h => hD h) hm
  rw [fold,← (Y.levels e).2,Y.pos_view,view_none.mpr hs]
  exact ho _ hy _ hm

def opt (e : J) := (Y.label e).map Subtype.val

lemma opt_inj : Function.Injective Y.opt := by
  intro e d h
  apply Y.injective
  unfold opt at h
  cases h₁ : Y.label e <;> cases h₂ : Y.label d <;> simp [h₁,h₂] at h ⊢
  exact Subtype.ext h

lemma opt_some (e : Y.Index) : Y.opt e.val = some (Y.edge e) := by rw [opt,Y.eq_live];rfl

lemma solid (hD : D ⊆ K) : Solid L K Y.used Y.labels := by
  intro c d ho hc x hx y hy
  let g (p : Pt D) := c (fold y p)
  have hh (e : J) (he : Y.opt e ≠ some d) : g (Y.tail e) ↔ g (Y.head e) := by
    by_cases hm : Y.label e = none
    · unfold g; rw [Y.dummy_same _ hm]
    let i : Y.Index := ⟨e,hm⟩
    have hn : Y.edge i ≠ d := fun h => he ((Y.opt_some i).trans (congrArg some h))
    change c (fold y (Y.tail i.val)) ↔ c (fold y (Y.head i.val))
    rw [Y.start_node,Y.head_color hD c y hy ho i]
    exact (same_iff (Y.joins_edge i) c).mp (hc _ (Y.edge_mem _) hn)
  have hg := Y.M.agrees g (pass Y.M.safe Y.opt_inj (g ∘ Y.M.p) (some d) hh)
  obtain ⟨w,hw⟩ := Y.M.of_visited ((Y.in_used ⟨_,Y.used_sub hx⟩).mp hx)
  have he := hg w
  rw [hw] at he
  rcases P.copies with ⟨ha,_⟩|⟨ha,_⟩ <;> rw [ha] at he <;> exact he

def reaches (x : V) :=
  ∃ e : Y.Index, Y.stop e ∉ K ∧ side (Y.edge e) = true ∧
    ∀ c : V → Prop, (∀ a ∈ Y.labels, L.a a ∈ K → L.b a ∈ K → Same L c a) →
      (c (Y.start e) ↔ c x)

def paint : Pt D → Prop
  | none => True
  | some none => False
  | some (some i) => Y.reaches i.val

lemma route (hD : D ⊆ K) : RouteOut L K side Y.labels := by
  by_contra hn
  have both (e : Y.Index) : Y.paint (Y.tail e.val) ↔ Y.paint (Y.head e.val) := by
    rw [Y.start_node]
    by_cases hx : Y.stop e ∈ K
    · rw [Y.stop_node e hx]
      change Y.reaches (Y.start e) ↔ Y.reaches (Y.stop e)
      have h (c : V → Prop) (hc : ∀ a ∈ Y.labels, L.a a ∈ K → L.b a ∈ K → Same L c a) :
          c (Y.start e) ↔ c (Y.stop e) := by
        have hj := Y.joins_edge e
        have hs := hD (Y.start_mem e)
        apply (same_iff hj c).mp
        unfold Ends.joins at hj
        exact hc _ (Y.edge_mem _) (by grind) (by grind)
      constructor
      · rintro ⟨d,hd,h₁,h₂⟩
        exact ⟨d,hd,h₁,fun c hc => (h₂ c hc).trans (h c hc)⟩
      rintro ⟨d,hd,h₁,h₂⟩
      exact ⟨d,hd,h₁,fun c hc => (h₂ c hc).trans (h c hc).symm⟩
    rw [← (Y.levels e).2,Y.pos_out e (mt (fun h => hD h) hx)]
    split
    · rename_i ht
      exact iff_of_true ⟨e,hx,ht,fun _ _ => Iff.rfl⟩ trivial
    rename_i ht
    apply iff_of_false _ id
    rintro ⟨d,hd,h₁,h₂⟩
    exact hn ⟨_,Y.edge_mem d,_,Y.edge_mem e,h₁,Bool.eq_false_iff.mpr ht,
      _,hD (Y.start_mem d),_,hD (Y.start_mem e),_,hd,_,hx,Y.joins_edge _,Y.joins_edge _,h₂⟩
  have hh := pass Y.M.safe Y.injective (Y.paint ∘ Y.M.p) none
    (fun e he => both ⟨e,he⟩)
  obtain ⟨e,he,hb⟩ := Y.M.tree _ P.kept_copy P.apart
  have h : Y.paint (Y.M.p (Y.M.a e)) ↔ Y.paint (Y.M.p (Y.M.b e)) := hh e
  rw [he,hb,P.parent] at h
  rcases P.copies with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb,leftRoot,rightRoot,paint] at h

end Gap.Ear.Layer.Frame
