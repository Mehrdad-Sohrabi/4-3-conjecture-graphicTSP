import Gap.EarLayerCounts

/-! # Bypassing a tree member after projecting the two root copies -/
noncomputable section
namespace Gap.Ear.Layer.Frame
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} [Fintype W] [Fintype J] {P : Plan L K D side A F r} (Y : Frame P W J)

variable [Fintype V] {T : Finset V} {H : Finset E}

omit [Fintype V] in
lemma branch (k : P.B.KeptV (need A)) (hk : k.val ≠ P.B.root) (hk' : k.val ≠ P.u) :
    ∃ e : Y.Index, Y.tail e.val = k.val ∧ Y.head e.val = P.B.parent k.val := by
  obtain ⟨e,he,he'⟩ := Y.M.tree _ k.property hk
  have hn : Y.tail e ≠ P.u := fun h => hk' (he.symm.trans h)
  exact ⟨⟨e,mt (Y.dummy e).mp hn⟩,he,he'⟩

lemma early (hk : Private (graph L) Tᶜ K) (hD : D ⊆ K)
    (e : Y.Index) (he : Y.stop e ∉ K) : Y.stop e ∉ T := by
  have ha := hD (Y.start_mem e)
  exact mem_compl.mp ((hk.closed _ ha _ ⟨ne_of_mem_of_not_mem ha he,Y.edge e,Y.joins_edge _⟩).resolve_right he)

lemma bypass_pair (hk : Private (graph L) Tᶜ K) (hD : D ⊆ K)
    (hp : Prior L T H) (hy : ∃ y, y ∉ T) (hs : Y.labels ⊆ H)
    (i : ↥D) (hi : P.B.Kept (need A) (node i)) (hc : costly L F A i.val) :
    ∃ e d : Y.Index, Y.start e = i.val ∧ Y.stop d = i.val ∧
      ∀ c : V → Prop, (∀ a ∈ H, L.a a ≠ i.val → L.b a ≠ i.val → Same L c a) →
        (c (Y.stop e) ↔ c (Y.start d)) := by
  let k : P.B.KeptV (need A) := ⟨node i,hi⟩
  have hn := P.node_ne i
  obtain ⟨w,hw,hp',hb⟩ := Y.bypass k (fun h => hn.1 (congrArg Subtype.val h))
    (child (P:=P) i hi hc)
  have hw' : P.B.parent w.val = node i := congrArg Subtype.val hp'
  have hw₁ : w.val ≠ P.B.root := by
    intro h
    rw [h,P.B.fixed] at hw'
    exact hn.1 hw'.symm
  have hw₂ : w.val ≠ P.u := by
    intro h
    rw [h,P.parent] at hw'
    exact hn.1 hw'.symm
  obtain ⟨e,he,he'⟩ := Y.branch k hn.1 hn.2
  obtain ⟨d,hd,hd'⟩ := Y.branch w hw₁ hw₂
  have hs' : Y.stop d = i.val := by
    have h := (Y.pos_view d (Y.stop d)).symm
    rw [(Y.levels d).2,hd',hw'] at h
    exact (view_some (q:=i)).mp h
  refine ⟨e,d,Y.start_eq he,hs',?_⟩
  intro c h
  obtain ⟨y,hy⟩ := hy
  have ho := hp _ (hk.sub_compl (hD i.property)) c h
  have hhead (j : Y.Index) : c (fold y (Y.head j.val)) ↔ c (Y.stop j) := by
    by_cases hj : Y.stop j ∈ K
    · rw [Y.stop_node _ hj]; rfl
    rw [fold,← (Y.levels j).2,Y.pos_view,view_none.mpr (mt (fun h => hD h) hj)]
    exact ho _ hy _ (Y.early hk hD j hj)
  have htail (j : Y.Index) : c (fold y (Y.tail j.val)) ↔ c (Y.start j) := by
    rw [Y.start_node];rfl
  refine (hhead e).symm.trans (Iff.trans ?_ (htail d))
  rw [he',hd]
  apply hb (c ∘ fold y)
  intro j ha hbj
  change c (fold y (Y.tail j)) ↔ c (fold y (Y.head j))
  by_cases hj : Y.label j = none
  · rw [Y.dummy_same _ hj]
  let u : Y.Index := ⟨j,hj⟩
  have ha' : Y.start u ≠ i.val := fun he => ha (Y.tail_eq he)
  have hb' : Y.stop u ≠ i.val := by
    intro he
    have ht := (Y.levels u).2
    rw [he,Y.pos_mem u i.property] at ht
    exact hbj ht.symm
  refine (htail u).trans (Iff.trans ?_ (hhead u).symm)
  apply (same_iff (Y.joins_edge u) c).mp
  have hjn := Y.joins_edge u
  unfold Ends.joins at hjn
  exact h _ (hs (Y.edge_mem _)) (by grind) (by grind)

end Gap.Ear.Layer.Frame
