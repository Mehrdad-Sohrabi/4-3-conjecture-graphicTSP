import Gap.EarGuardColor

/-! # Reading the color witness at a vertex or a split parent -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K T D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} {P : Plan L K D side A F r} {R : Rims L} {H : Finset E}
  [Fintype W] [Fintype J] {Y : Frame P W J} {k v : Twig P} {Z : Rail L F}

def Cross (F : SimpleGraph V) (K : Finset V) := ∃ i ∈ K, ∃ j ∉ K, F.Adj i j

def Respects (R : Rims L) (K : Finset V) (r : V) (side : E → Bool) :=
  ∀ e, boundary L K e → ∀ d, boundary L K d → (R r).port e = (R r).port d → side e = side d

variable [Fintype V]
structure Page (Y : Frame P W J) (R : Rims L) (T : Finset V) (H : Finset E) : Prop where
  sub : Y.labels ⊆ H
  unvisited : Private (graph L) Tᶜ K
  included : D ⊆ K
  earlier : Prior L T H
  outside : ∃ y, y ∉ T
  root : r ∉ K
  sides : Cross F K → SingleRoot (graph L) K r ∧ Respects R K r side

namespace Page
variable (A₀ : Page Y R T H)
include A₀

lemma root_out : r ∉ D := fun h => A₀.root (A₀.included h)

lemma first (i : Y.Index) : Y.start i ∈ K := A₀.included (Y.start_mem i)

lemma outside_eq (hc : Cross F K) (i : Y.Index) (hi : Y.stop i ∉ K) : Y.stop i = r :=
  (A₀.sides hc).1.2 _ (A₀.first i) _ hi ⟨ne_of_mem_of_not_mem (A₀.first _) hi,_,Y.joins_edge i⟩

omit A₀ [Fintype V] in
lemma same (i : Y.Index) (hj : Y.stop i ∈ K) :
    fold r (Y.head i.val) = Y.stop i := by rw [Y.stop_node i hj];rfl

lemma old (i : Y.Index) (hj : Y.stop i ∉ K) :
    fold r (Y.head i.val) = r := by
  rw [fold,← (Y.levels i).2,Y.pos_view,view_none.mpr (mt (fun h => A₀.included h) hj)]
  rfl

lemma corner (i : Y.Index) (he : F.Adj (Y.start i) (Y.stop i)) :
    fold r (Y.head i.val) = Y.stop i := by
  by_cases hi : Y.stop i ∈ K
  · exact same i hi
  exact (A₀.old i hi).trans (A₀.outside_eq ⟨_,A₀.first i,_,hi,he⟩ i hi).symm


lemma boundary_canvas (i : Y.Index) (he : F.Adj (Y.start i) (Y.stop i))
    (hk : Y.head i.val = k.val) (hi : Y.stop i ∉ K) :
    Canvas Y R H k (Y.stop i) ((R (Y.stop i)).port (Y.edge i)) True := by
  have hc : Cross F K := ⟨_,A₀.first i,_,hi,he⟩
  have hir := A₀.outside_eq hc i hi
  have hd (j : Y.Index) (hj : Y.stop j ∉ K) : (Y.head j.val).getD none = none := by
    rw [← (Y.levels j).2,Y.pos_view,view_none.mpr (mt (fun h => A₀.included h) hj)]
  refine ⟨A₀.sub,hk ▸ A₀.corner i he,?_,?_,?_,?_⟩
  · intro j hj
    have hh : Y.stop j ∉ K := by
      intro h
      have hu := hd i hi
      rw [hk,← hj,Y.stop_node j h] at hu
      contradiction
    exact (A₀.outside_eq hc j hh).trans hir.symm
  · intro j hj hj'
    have h : Y.stop j ∉ K := hj'.symm ▸ hi
    refine ⟨fun hport => ?_,?_⟩
    · rw [hir] at hport
      have hs := (A₀.sides hc).2 _ ⟨_,A₀.first j,_,h,Y.joins_edge _⟩
        _ ⟨_,A₀.first i,_,hi,Y.joins_edge _⟩ hport
      apply hj
      rw [← hk,← (Y.levels j).2,← (Y.levels i).2,
        Y.pos_out j (mt (fun h => A₀.included h) h),Y.pos_out i (mt (fun h => A₀.included h) hi),hs]
    rw [shade,hd j h]; trivial
  · intro j hj
    have h : Y.stop j ∈ K := by_contra fun hn => hj ((A₀.outside_eq hc j hn).trans hir.symm)
    rw [Y.stop_node j h];rfl
  intro x hx _ _
  have h : x.val.getD none = none := by
    rcases hx with rfl|rfl
    · change P.B.root.getD none = none
      rcases P.copies with ⟨ha,_⟩|⟨ha,_⟩ <;> rw [ha] <;> rfl
    change P.u.getD none = none
    rcases P.copies with ⟨_,ha⟩|⟨_,ha⟩ <;> rw [ha] <;> rfl
  rw [shade,h];trivial

lemma local_canvas (i : Y.Index) (hk : Y.head i.val = k.val) (hi : Y.stop i ∈ K)
    {y : V} (hy : y ∉ T) :
    Canvas Y R H k (Y.stop i) ((R (Y.stop i)).port (Y.edge i))
      (Shown R H (Y.stop i) ((R (Y.stop i)).port (Y.edge i)) y) := by
  have hn : Y.stop i ≠ r := ne_of_mem_of_not_mem hi A₀.root
  have hh : fold r k.val = Y.stop i := hk ▸ same i hi
  refine ⟨A₀.sub,hh,?_,?_,?_,?_⟩
  · intro j hj
    have hf : fold r (Y.head j.val) = Y.stop i := hj.symm ▸ hh
    by_cases h : Y.stop j ∈ K
    · exact (same j h).symm.trans hf
    exact (hn (hf.symm.trans (A₀.old _ h))).elim
  · intro j hj hj'
    apply False.elim
    apply hj
    have h := Y.stop_node j (hj'.symm ▸ hi)
    exact h.trans ((congrArg node (Subtype.ext hj')).trans ((Y.stop_node i hi).symm.trans hk))
  · intro j _
    by_cases h : Y.stop j ∈ K
    · rw [Y.stop_node j h];rfl
    rw [shade,← (Y.levels j).2,Y.pos_view,view_none.mpr (mt (fun h => A₀.included h) h)]
    exact Shown.move (fun c he => A₀.earlier _ (A₀.unvisited.sub_compl hi) c he _ hy _
      (Y.early A₀.unvisited A₀.included j h))
  intro _ _ _ hx
  exfalso
  apply hn
  rw [← hh]
  rcases hx with rfl|rfl
  · change fold r P.B.root = r
    rcases P.copies with ⟨ha,_⟩|⟨ha,_⟩ <;> rw [ha] <;> rfl
  change fold r P.u = r
  rcases P.copies with ⟨_,ha⟩|⟨_,ha⟩ <;> rw [ha] <;> rfl

end Page
end Gap.Ear.Layer
