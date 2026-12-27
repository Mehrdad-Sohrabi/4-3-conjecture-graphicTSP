import Poly.EarPayCollect
import Poly.DispatchTheorem

/-! # The computed layout balances all ordinary nonroot members -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.Input Finset Gap.Ear Gap.Ear.Wiring
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {o : C.Piece} {f : Method}

def ArmAllocation (d : Record) (C : Cover G) (r : C.Piece) (out : Solution) :=
  ∃ X : Wiring C.packing G, Written d C X out ∧
    X.outs r = ∅ ∧ (∀ i, i ≠ r → X.Outlet i) ∧ X.ForestActive ∧ (∀ k, X.LinkedExits k) ∧
    EarPay.Balanced X ({r} : Finset C.Piece)ᶜ

theorem arm_allocation (h : Trim.Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) {r : C.Piece} (hf : Handles f d C r) :
    ArmAllocation d C r (wiring f (job d C r)) := by
  let j := job d C r
  let a := init j
  have hn₀ : partSet d C a.1 = ({r} : Finset C.Piece)ᶜ := by
    ext i
    change i ∈ partSet d C (avoid (pieces d) (name d C r)) ↔ _
    rw [partSet,in_decode,(host_read h).avoiding,mem_compl,mem_singleton]
  have hp : Earlier C.exterior ({r}ᶜ) ∅ := by
    refine ⟨⟨r,by simp⟩,by simp,?_,?_⟩
    · intro c hc i hi m hm
      simp only [mem_compl,not_not,mem_singleton] at hi hm
      rw [hi,hm]
    intro _ e
    exact (notMem_empty _ e.property).elim
  have hact : Active d C r a.1 := by
    refine ⟨List.filter_sublist.subset,?_,?_,?_⟩
    · exact mt ((host_read h).avoiding r r).mp (not_not.mpr rfl)
    · rw [hn₀];exact hp.prior (empty_subset _)
    rw [hn₀];exact Layer.Parents.first (V:=C.Piece) _ _ r
  obtain ⟨F,bs,hbs,hF⟩ := unfold_all (l:=pieces d) (a:=a) h hg hn hf hact
    List.filter_sublist.length_le
  have hrep : replay f j = bs := hbs
  rw [hn₀,← hrep] at hF
  have H := hp.bridgeless hF.run.solid (empty_subset F) Subset.rfl
  let height := fun i => clock f j (replay f j) (name d C i)
  obtain ⟨ht,hlog,hd⟩ := hF.order F (hp.prior (empty_subset F)) Subset.rfl height 0
    (fun i hi => (hF.inactive i hi).le) (fun _ _ => (Nat.zero_add _).symm)
  let X := placed C F H height
  have hw : Written d C X (wiring f j) := by
    refine ⟨hF.printed,?_⟩
    intro i
    have hlt : name d C i < order d := by
      rw [order_eq h]
      exact (pieces_valid h).2 _ (name_mem h i)
    change height i = ((List.range (order d)).map (clock f j (replay f j))).getD (name d C i) 0
    simp [List.getD_eq_getElem?_getD,hlt,height]
  have h₀ : X.outs r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨d,_,hd⟩ := X.outgoing_label _ he
    have hx : part C.packing (X.stop d) ≠ r := fun h => X.unequal d (hd.trans h.symm)
    exact (X.lower d).not_gt (ht.above _ (by simp [hx]) _ (by simp [hd]))
  have hc : X.Control ({r}ᶜ) X.labels := ⟨Subset.rfl,fun d _ => d.property⟩
  have hl (k j) (he : (Contraction.prescribed C.packing).Adj k j) :
      Layer.Recorded C.rail C.mixed X.labels X.rank k j := by
    by_cases h : k = r
    · subst k
      exact (hlog j (by simp [he.ne.symm]) _ he.symm).symm
    exact hlog k (by simp [h]) _ he
  let J : Finset C.Piece := {r}ᶜ
  have ht' : @Sprout.Ordered C.Piece (Edge C.packing G) _
      (Contraction.core C.packing).instFintypeConnectedComponent _ C.exterior
      (canExtend C) (Contraction.prescribed C.packing) (rooted C r) C.mixed X.labels X.rank J
      (book d C a.2.1) X.labels := by
    convert ht using 1
    all_goals rfl
  have hh := EarPay.ordered_balanced r ht' hc (hp.prior (empty_subset F)) hp.root hd hl
  exact ⟨X,hw,h₀,fun i hi => X.ordered_settled_outlet r ht' hc i (by simp [J,hi]),
    X.logged_active hl,
    X.linked_exits (r:=r) (fun i hi => X.ordered_settled_outlet r ht' hc i (by simp [J,hi])) h₀,
    hh⟩


theorem layout_arm_allocation (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (o : C.Piece) :
    ArmAllocation d C o (layout (job d C o)) := by
  apply arm_allocation (f:=combine (marked Mark.enlarged Mark.levels)) (r:=o) h hg hn
  apply combined h hg hn
  apply marked_correct h hg hn
  intro hint x r s q W J iw ij P Y hf he hc
  exact Mark.extension h hf he hc

end Poly.Layout.Dispatch

