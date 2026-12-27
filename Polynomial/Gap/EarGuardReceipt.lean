import Gap.EarGuardBoundary

/-! # Both endpoints of every installed forest edge are accounted for -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K T D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} {P : Plan L K D side A F r} {R : Rims L} {H : Finset E}
  [Fintype W] [Fintype J] {Y : Frame P W J} {k v : Twig P} {Z : Rail L F} {g : V → ℕ}

def Earned (R : Rims L) (H : Finset E) (g : V → ℕ) (x : V) (e : E) :=
  Effective H (R x) ((R x).port e) ∨
    ∃ d ∈ H, ∃ y, L.joins d x y ∧ g y < g x ∧ (R x).port d = (R x).port e

def Recorded (Z : Rail L F) (R : Rims L) (H : Finset E) (g : V → ℕ) (x y : V) :=
  ∃ e ∈ H, Z.label x y = some e ∧ Earned R H g x e ∧ Earned R H g y e

omit [DecidableEq V] in
lemma Recorded.symm {x y : V} (h : Recorded Z R H g x y) : Recorded Z R H g y x := by
  obtain ⟨e,he,hz,hx,hy⟩ := h
  exact ⟨e,he,(Z.symm _ _).trans hz,hy,hx⟩

namespace Guarded
variable [Fintype V] (M : Guarded Z R Y) (B : Page Y R T H)
  (hd : ∀ i, g (Y.stop i) < g (Y.start i))

include M B hd

lemma child_earned (i : Y.Index) (he : F.Adj (Y.start i) (Y.stop i))
    (ht : Y.tail i.val = v.val) (hg : Y.head i.val = (P.T.parent v).val) :
    Earned R H g (Y.stop i) (Y.edge i) := by
  let k := P.T.parent v
  have hv : v ≠ k := fun h => (Y.M.physical i.val).ne
    (ht.trans ((congrArg Subtype.val h).trans hg.symm))
  have hm := M.site v i ht hg
  rw [B.corner i he] at hm
  have hs : P.T.Site M.t k (some (((R (Y.stop i)).port (Y.edge i)).val)) v := ⟨hv,rfl,hm⟩
  have hc : ∃ b, Canvas Y R H k (Y.stop i) ((R (Y.stop i)).port (Y.edge i)) b := by
    by_cases hi : Y.stop i ∈ K
    · obtain ⟨y,hy⟩ := B.outside
      exact ⟨_,B.local_canvas i hg hi hy⟩
    exact ⟨_,B.boundary_canvas i he hg hi⟩
  obtain ⟨_,hc⟩ := hc
  rcases M.receipt hc B.root_out hs with ⟨e,ha,hb⟩|hh
  · exact .inr ⟨_,B.sub (Y.edge_mem e),_,by rw [← ha];exact Y.joins_edge e,
      by rw [← ha];exact hd e,hb⟩
  exact .inl hh

lemma record (v : Twig P) (w : Twig P) (hp : P.T.parent v = w) (he : F.Adj (fold r v.val) (fold r w.val))
    (d : Live L K D) (hz : Z.label (fold r v.val) (fold r w.val) = some d.val)
    (hj : (pair L K D side).joins (some d) v.val w.val) :
    Recorded Z R H g (fold r v.val) (fold r w.val) := by
  have hn : v.val ≠ P.B.root := by
    intro h
    have hh : P.B.parent v.val = w.val := congrArg Subtype.val hp
    rw [h,P.B.fixed] at hh
    exact he.ne (congrArg (fold r) (h.trans hh))
  obtain ⟨e,ha,hb⟩ := Y.M.tree _ v.property hn
  have ht : Y.tail e = v.val := ha
  have hh : Y.head e = w.val := hb.trans (congrArg Subtype.val hp)
  have h₀ := M.held e d (by rw [ht,hh];exact hj) (by rw [ht,hh];exact hz)
  let i : Y.Index := ⟨e,by simp [h₀]⟩
  have hi : Y.edge i = d.val := congrArg Subtype.val (Option.some.inj ((Y.eq_live i).symm.trans h₀))
  have hx : Y.start i = fold r v.val := by rw [← ht]; exact
    (show fold r (Y.tail i.val) = Y.start i by rw [Y.start_node];rfl).symm
  have hy : Y.stop i = fold r w.val := by
    by_cases h : Y.stop i ∈ K
    · exact (Page.same i h).symm.trans (congrArg (fold r) hh)
    have hr := (congrArg (fold r) hh.symm).trans (B.old i h)
    have hc : Cross F K := ⟨_,B.first i,_,B.root,by rw [hx]; rwa [hr] at he⟩
    exact (B.outside_eq hc i h).trans hr.symm
  have hh' : Y.head i.val = (P.T.parent v).val := hh.trans (congrArg Subtype.val hp.symm)
  rw [← hx,← hy] at he hz ⊢
  refine ⟨_,B.sub (Y.edge_mem i),hz.trans (congrArg some hi.symm),.inr ?_,M.child_earned B hd i he ht hh'⟩
  exact ⟨_,B.sub (Y.edge_mem i),_,Y.joins_edge i,hd i,rfl⟩

lemma visible (x : ↥D) (y : V) (hy : y ∈ D ∨ y ∉ K) (he : F.Adj x.val y)
    (hm : A x.val) : Recorded Z R H g x.val y := by
  obtain ⟨d,w,hz,_,hj,hw,hk,hp⟩ := M.loaded.holds x y hy he
  let u : Twig P := ⟨node x,P.B.keep _ _ ⟨x,rfl,hm⟩⟩
  let v : Twig P := ⟨w,hk⟩
  rw [← hw] at he hz ⊢
  rcases hp with h|h
  · exact M.record B hd u v (Subtype.ext h) he d hz hj
  exact (M.record B hd v u (Subtype.ext h) he.symm d ((Z.symm _ _).trans hz) hj.symm).symm

end Guarded
end Gap.Ear.Layer
