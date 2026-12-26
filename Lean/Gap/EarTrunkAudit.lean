import Gap.EarTrunkPlan

/-! # Bypassing a tree member after projecting the two root copies -/
noncomputable section
namespace Gap.Ear.Layer.Frame
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} [Fintype W] [Fintype J] {P : Plan L K D side A F r} (Y : Frame P W J)

variable [Fintype V] {T : Finset V} {H : Finset E}

lemma bypass_child (hk : Private (graph L) Tᶜ K) (hD : D ⊆ K)
    (hp : Prior L T H) (hy : ∃ y, y ∉ T) (hs : Y.labels ⊆ H)
    (i : ↥D) (hi : P.B.Kept (need A) (node i)) (hc : P.T.hasChild ⟨node i,hi⟩) :
    ∃ e d : Y.Index, Y.start e = i.val ∧ Y.stop d = i.val ∧
      ∀ c : V → Prop, (∀ a ∈ H, L.a a ≠ i.val → L.b a ≠ i.val → Same L c a) →
        (c (Y.stop e) ↔ c (Y.start d)) := by
  let k : P.B.KeptV (need A) := ⟨node i,hi⟩
  have hn := P.node_ne i
  obtain ⟨w,hw,hp',hb⟩ := Y.bypass k (fun h => hn.1 (congrArg Subtype.val h))
    hc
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

namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K T D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} {P : Plan L K D side A F r} {R : Rims L} {H : Finset E}
  [Fintype W] [Fintype J] {Y : Frame P W J} {k v : Twig P} {Z : Rail L F} {g : V → ℕ}

def Around (L : Ends V E) (H : Finset E) (g : V → ℕ) (x : V) :=
  ∃ e ∈ H, ∃ d ∈ H, ∃ y z, L.joins e x y ∧ L.joins d z x ∧ g y < g x ∧ g x < g z ∧
    ∀ c : V → Prop, (∀ a ∈ H, L.a a ≠ x → L.b a ≠ x → Same L c a) → (c y ↔ c z)

def Detail (_Z : Rail L F) (o : V) (H : Finset E) (g : V → ℕ) (i : V) :=
  Around L H g i ∨ ∀ j, F.Adj i j → faces L o i j →
    g j < g i ∧ ∀ k, F.Adj i k → faces L o i k → j = k

namespace Guarded
variable [Fintype V] (M : Guarded Z R Y) (B : Page Y R T H)
  (hd : ∀ i, g (Y.stop i) < g (Y.start i))

include M B hd in
lemma audit {o} (ho : o ∉ T) (h : Block L K D f) (hF : F ≤ graph L)
    (i : ↥D) (hi : A i.val) : Detail Z o H g i.val := by
  let u : Twig P := ⟨node i,P.B.keep _ _ ⟨i,rfl,hi⟩⟩
  by_cases hc : P.T.hasChild u
  · left
    obtain ⟨e,d,he,hd',hw⟩ := Y.bypass_child B.unvisited B.included B.earlier B.outside B.sub i u.property hc
    exact ⟨Y.edge e,B.sub (Y.edge_mem _),Y.edge d,B.sub (Y.edge_mem _),_,_,
      by rw [← he];exact Y.joins_edge e,by rw [← hd'];exact Y.joins_edge d,
      by rw [← he];exact hd e,by rw [← hd'];exact hd d,hw⟩
  have hpar (j) (hj : F.Adj i.val j) (hf : faces L o i.val j) :
      fold r (P.B.parent (node i)) = j := by
    obtain ⟨d,w,_,_,_,hw,hk,hp⟩ := M.loaded.holds i j
      (faces_in B.unvisited h ho i j (hF hj) hf) hj
    rcases hp with hp|hp
    · rw [hp,hw]
    exact (hc ⟨⟨w,hk⟩,fun he => hj.ne ((congrArg (fold r) (congrArg Subtype.val he.symm)).trans hw),
      Subtype.ext hp⟩).elim
  right
  intro j hj hf
  have hq := hpar _ hj hf
  refine ⟨?_,fun k hk hf => hq.symm.trans (hpar _ hk hf)⟩
  obtain ⟨e,he,he'⟩ := Y.branch u (P.node_ne i).1 (P.node_ne i).2
  have heq : fold r (Y.head e.val) = j := (congrArg (fold r) he').trans hq
  have hstop : Y.stop e = j := by
    by_cases ha : Y.stop e ∈ K
    · exact (Page.same e ha).symm.trans heq
    have hr := heq.symm.trans (B.old e ha)
    exact (B.outside_eq ⟨_,h.sub i.property,_,B.root,hr ▸ hj⟩ e ha).trans hr.symm
  rw [← hstop,← Y.start_eq (i:=i) he]
  exact hd _

end Guarded
end Gap.Ear.Layer
