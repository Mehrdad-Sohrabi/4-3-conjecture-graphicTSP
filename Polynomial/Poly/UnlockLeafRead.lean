import Poly.UnlockLeafBlend
import Poly.UnlockLeafLaw
import Poly.UnlockLeafFind

/-! # Recovering a shared-terminal table in the original numbering -/
namespace Poly.Unlock.Bud
open GraphicTSP Finset Gap Gap.Shore Gap.Slots Gap.Source Gap.Source.Leaf Gap.Replacement Gap.Blocks
open Poly.Unlock.Seam Poly.Block Poly.Trim Poly.Repair
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {r a c x : V} {Y : Finset V} {f : Fin n ≃ V} {I O : List ℕ}

lemma slip_read (h : Located f Y I) (B : Rows) (u v : V) :
    slip I B (coords f u) (coords f v) = Blocks.extend (back h.chart B) u v := by
  simp only [slip,Bool.and_eq_true,List.contains_iff_mem,h.match',Blocks.extend]
  by_cases hu : u ∈ Y
  · by_cases hv : v ∈ Y
    · simp only [hu,hv,and_self,ite_true,dite_true,back,tourMatrix]
      rw [h.index ⟨u,hu⟩,h.index ⟨v,hv⟩]
    simp [hv]
  simp [hu]

lemma read (o : Located f Yᶜ O) (i : Located f (insert r Y) I) (B : Trim.Pair)
    (X : SimpleGraph (Fin O.length)) (c x : V) (z : Order.Row) :
    back f (Bud.expand ((((O,I),(coords f r,coords f c),coords f x,n),ofSimpleGraph X),B) z) =
      inserted o.chart i.chart B X c x z := by
  have hc (x : V) : coords f x = (f.symm x).val := rfl
  have he (x y : V) : coords f x = coords f y ↔ x = y := by simp [coords,Fin.val_inj]
  funext u v
  simp only [Bud.expand,Bud.paint,back,read_fill,← hc,inserted,glue,link,Pi.add_apply,he]
  rw [slip_read o,slip_read i]
  unfold chooseState
  split <;> rfl

variable {A : Rows}
lemma offers (hA : Codes A (G.comap f)) (hg : TwoConnected G) (hd : Subcubic G)
    (h : Leaf G r c x Y) (ha : a ∉ Y) (hne : r ≠ a)
    (hp : Prepared (part G (insert r Y)) (port r Y) h.tip) (d : V)
    (i : Located f (insert r Y) (within (argument A f d c r x)))
    (o : Located f Yᶜ (beyond (argument A f d c r x))) :
    ∃ z ∈ Bud.proposals (argument A f d c r x,coords f r,coords f a), Table f G r a z := by
  let P := argument A f d c r x
  let q : ↥Yᶜ := ⟨a,mem_compl.mpr ha⟩
  let X := (part G Yᶜ).comap o.chart
  have hx : Codes (induced A (beyond P)) X := o.codes hA
  have hi : Codes (induced A (within P)) ((part G (insert r Y)).comap i.chart) := i.codes hA
  have h₁ : pos (beyond P) (P.2.2.1,P.2.1.2) =
      ((o.chart.symm h.top).val,(o.chart.symm h.start).val) := pos_eq o h.top h.start
  have h₂ : pos (within P) P.2.2 =
      ((i.chart.symm (port r Y)).val,(i.chart.symm h.tip).val) := pos_eq i (port r Y) h.tip
  have h₃ : pos (beyond P) (coords f r,coords f a) =
      ((o.chart.symm h.top).val,(o.chart.symm q).val) := pos_eq o h.top q
  have h₄ : Bud.physical P = ofSimpleGraph X := graph_eq hx
  have hb : Table i.chart (part G (insert r Y)) (port r Y) h.tip (inner (rhs P)) := by
    apply table_names
    change Good _ _ _ (inner (induced A (within P),pos (within P) P.2.2))
    rw [h₂];exact inside_good hi (Prepared.names i.chart hp)
  obtain ⟨z,hz,y,hy,ht,ho,hp'⟩ := leaves h o.chart i.chart _ hg hd ha hne hb
  let D : Seam.Data := ((((beyond P,within P),(coords f r,coords f c),coords f x,n),
    ofSimpleGraph X),inner (rhs P))
  have hd' : Bud.data P = D := by
    simp only [Bud.data,h₄,D,Bud.frame]
    rw [show P.1.length = n from hA.1]
    rfl
  change ∃ z ∈ Bud.proposals (P,coords f r,coords f a),Table f G r a z
  simp only [Bud.proposals,Bud.ask,hd',h₁,h₃,h₄]
  refine ⟨_,cross_mem (Bud.expand D) hz hy,?_⟩
  have he (w : Order.Row) : back f (Bud.expand D w) =
      inserted o.chart i.chart (inner (rhs P)) X c x w := Bud.read o i _ _ _ _ w
  simp only [Table,he]
  exact ⟨ht,ho,hp'⟩

end Poly.Unlock.Bud
