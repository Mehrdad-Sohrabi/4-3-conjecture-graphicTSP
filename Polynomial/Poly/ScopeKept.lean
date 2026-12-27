import Poly.TrimLocal

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}
open Gap.Assembly
variable {h : Recorded d C} {hw : Written d C X w} {U D E : List ℕ} {z : ℝ}
theorem partial_count (hz : Outer.Pruned.Spec (encoding h hw) E P l)
    (hsu : ∀ e, ((encoding h hw).idx e).val ∈ D → ((encoding h hw).idx e).val ∈ E) (i : Idx l)
    {A : Finset X.Wire} {B : Finset (Kept h hw D)}
    (hh : ∀ e : Kept h hw D, e ∈ B ↔ e.val ∈ A) :
    (A.filter fun e => (encoding h hw).row l i e).card =
      (B.filter fun e => (encoding h hw).row l i e.val).card := by
  rw [← card_map (⟨Subtype.val,Subtype.val_injective⟩ : Kept h hw D ↪ X.Wire)]
  congr 1
  ext e
  rw [mem_filter,mem_map]
  constructor
  · rintro ⟨he,hb⟩
    have ha : ((encoding h hw).idx e).val ∉ D :=
      fun hn => by rw [hz.off i e (hsu e hn)] at hb; contradiction
    exact ⟨⟨e,ha⟩,mem_filter.mpr ⟨(hh _).mpr he,hb⟩,rfl⟩
  rintro ⟨f,hf,rfl⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp hf
  exact ⟨(hh f).mp ha,hb⟩

set_option maxHeartbeats 1200000 in
theorem live_direct (hz : Outer.Pruned.Spec (encoding h hw) E P l)
    (hsu : ∀ e, ((encoding h hw).idx e).val ∈ D → ((encoding h hw).idx e).val ∈ E)
    (heq : ∀ e, X.a e ∈ fiber k → ((encoding h hw).idx e).val ∈ E → ((encoding h hw).idx e).val ∈ D)
    (ha : ∀ i, ∀ e ∈ P i, ((encoding h hw).idx e).val ∉ D)
    (hu : name d C k ∉ U) {R : Finset (Fin n)} (hr : R ⊆ {v})
    (hm : Rule G (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val) (fiber k)
      R X.level z (Outer.Pruned.restrict (encoding h hw) D P)) :
    Hybrid.DirectPrice X v d U k (weight l) ((encoding h hw).row l) z := by
  let a := fun e : Kept h hw D => X.a e.val
  let b := fun e : Kept h hw D => X.b e.val
  let B := (encoding h hw).row l
  let F := fun i (e : Kept h hw D) => B i e.val
  let W := Outer.Pruned.restrict (encoding h hw) D P
  have hs : Accounts.SiteLaw a b (fiber k) (weight l) F := by
    refine ⟨fun i => (hz.positive i).le,hz.unit,?_,fun e h => hz.marginal e.val (fun he => e.property (heq _ h he))⟩
    intro i j
    have hh (e : Kept h hw D) : e ∈ inc a b j ↔ e.val ∈ inc X.a X.b j := by
      simp [Labelled.inc,a,b]
    rw [← partial_count hz hsu i hh,← (order_independent X).at_site]
    exact hz.even i j
  have he : Equipped W (fiber k) (weight l) F := by
    have hc := Outer.Pruned.cardinal (encoding h hw) ha
    constructor
    · intro i j _ hW
      obtain ⟨e,he,hb⟩ := hz.hits i j ((hc j).symm.trans hW)
      exact ⟨⟨e,ha j e he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,hb⟩
    intro j _ hW
    have hh (e : Kept h hw D) : e ∈ W j ↔ e.val ∈ P j := by simp [W,Outer.Pruned.restrict]
    have hf (i) : flag (W j) (F i) = flag (P j) (B i) := by
      unfold flag
      simp only [partial_count hz hsu i hh,F,B]
    simp only [hf]
    exact hz.frequencies j (card_pos.mp ((card_pos.mpr hW).trans_eq (hc j)))
  obtain ⟨M,hm,hr',hc⟩ := hm (weight l) F hs he
  refine ⟨R,hr,M,?_,?_,hc⟩
  · intro i
    refine ⟨(hm i).symm,(hm i).host,?_,(hm i).escape⟩
    intro j
    have hh (e : Kept h hw D) :
        e ∈ (inc a b j).filter (fun e => a e ∈ fiber k) ↔
        e.val ∈ (inc X.a X.b j).filter (fun e => X.a e ∈ fiber k) := by simp [Labelled.inc,a,b]
    have hc := partial_count hz hsu i hh
    simp only [filter_filter] at hc
    unfold Accounts.bill
    rw [hc]
    exact (hm i).parity j
  intro i
  refine Reflects.transfer (B:=B i) ?_ (fun e he => by simp [swap,family_off hu e he,B])
  intro j m
  let prop := fun x y : Fin n => x ∈ fiber k ∧ ((x = j ∧ y = m) ∨ (x = m ∧ y = j))
  have hh (e : Kept h hw D) :
      e ∈ univ.filter (fun e => prop (a e) (b e)) ↔
      e.val ∈ univ.filter (fun e => prop (X.a e) (X.b e)) := by simp [a,b]
  have hh' := partial_count hz hsu i hh
  simp only [filter_filter,prop,and_assoc,and_comm,and_left_comm] at hh'
  have ht := hr' i j m
  unfold charged at ht ⊢
  simp only [F,B,and_assoc,and_comm,and_left_comm] at ht ⊢
  rw [hh']
  exact ht

end Poly.Layout.Physical.Remote
