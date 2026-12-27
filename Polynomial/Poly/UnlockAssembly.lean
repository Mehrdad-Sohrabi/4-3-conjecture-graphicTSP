import Poly.UnlockPaint
import Poly.UnlockExchange
import Poly.UnlockCore

/-! # Both strict states occur among the computed outputs -/
namespace Poly.Unlock.Seam
open GraphicTSP Poly.Trim Poly.Block Poly.Repair
open Gap Gap.Slots Gap.Replacement Gap.Shore Sum Finset
open scoped Classical
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {f : Fin n ≃ V} {S : Finset V} {O I : List ℕ}
    (o : Located f Sᶜ O) (i : Located f S I)
    {G : SimpleGraph V} {s t a b : Fin O.length} {u v : Fin I.length}

lemma cross_mem {l : List Order.Row} {z y : Order.Row} (g : Order.Row → Rows)
    (hz : z ∈ l) (hy : y ∈ l) : (g z,g y) ∈ crossPairs (l.map g) :=
  List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,hz,rfl⟩,
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,hy,rfl⟩,rfl⟩⟩

theorem assembled (h : Replacement.Cut (G.comap (bind o i)) a b u v)
    (hg : ConnectedOn G univ 2) (hd : Subcubic G) (hst : s ≠ t)
    (hs : (neigh G (bind o i (inl s))).card ≤ 2)
    {B : Trim.Pair} (hi : Good ((G.comap (bind o i)).comap inr) u v B) :
    let X := (G.comap (bind o i)).comap inl
    let d : Data := ((((O,I),(a.val,b.val),u.val,v.val),ofSimpleGraph X),B)
    ∃ z ∈ crossPairs ((Order.roll (route X s t a b)).map (expand d)),
      Table f G (bind o i (inl s)) (bind o i (inl t)) z := by
  let X := (G.comap (bind o i)).comap inl
  let d : Data := ((((O,I),(a.val,b.val),u.val,v.val),ofSimpleGraph X),B)
  have hk := two_comap (bind o i) (nonseparable hg hd)
  obtain ⟨z,hz,y,hy,ht,ho,hb⟩ := selected h hk hst
    (fun j => (deg_comap (bind o i) G (inl j)).trans (hd _))
    ((deg_comap (bind o i) G (inl s)).trans hs) hi
  refine ⟨_,cross_mem (expand d) hz hy,?_⟩
  change Table f G _ _ (expand d z, expand d y)
  unfold d
  simp only [Table,expand_eq o i]
  exact exchange (bind o i) ht ho hb

lemma pos_eq {l : List ℕ} (h : Located f S l) (x y : ↥S) :
    pos l (coords f x.val,coords f y.val) = ((h.chart.symm x).val,(h.chart.symm y).val) := by
  simp only [pos,h.index]

lemma cone {a b : ↥(Sᶜ)} {u v : ↥S} (huv : u ≠ v)
    (hl : G.Adj a.val u.val) (hr : G.Adj b.val v.val)
    (hcut : ∀ x ∉ S, ∀ y ∈ S, G.Adj x y →
      (x = a.val ∧ y = u.val) ∨ (x = b.val ∧ y = v.val)) :
    Replacement.Cut (G.comap (bind o i)) (o.chart.symm a) (o.chart.symm b)
      (i.chart.symm u) (i.chart.symm v) := by
  refine ⟨?_,?_,?_,i.chart.symm.injective.ne huv⟩
  · simpa [bind_out,bind_in] using hl
  · simpa [bind_out,bind_in] using hr
  intro x y h
  have hh := hcut _ (mem_compl.mp (o.chart x).property) _ (i.chart y).property h
  simp only [Equiv.eq_symm_apply]
  exact hh.imp (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
    (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)

end Poly.Unlock.Seam
