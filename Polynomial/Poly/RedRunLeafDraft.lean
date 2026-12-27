import Poly.RedRunLeafTime

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {p q c x : ↥(fiber k)} {s : Weave.Trio}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay Gap.Source Gap.Slots Gap.Shore

open Mandate.Staged

structure LeafWork (X : Wiring C.packing G) (r k : C.Piece)
    (F : Fin n → ℕ) (P : Fin n → Finset X.Wire) (A B : X.Wire → Fin n) : Prop where
  flip : Flip X.a X.b A B (fiber k)
  rank : ∀ e, A e ∈ fiber k → B e ∈ fiber k → F (B e) < F (A e)
  nonempty : ∀ v ∈ fiber k, exits A v ≠ ∅
  best : ∀ v ∈ fiber k, Mandate.Best X.a X.b v (exits A v) (P v)
  price : 2 * (Mandate.bill (fiber k) A P : ℝ) ≤ limit r k + 2

theorem LeafWork.draft {F : Fin n → ℕ} {A B : X.Wire → Fin n}
    (b : LeafWork X r k F P A B) (ho : Downward X) (hn : (fiber k).Nonempty) :
    Mandate.Draft G X.a X.b (fiber k) X.level false (limit r k + 2) P := by
  obtain ⟨t,ht⟩ := hn
  refine ⟨?_,t,ht,A,B,F,b.flip,b.rank,fun i h _ => b.nonempty i h,b.best,b.price,X.physical,ho k⟩
  intro v hv hne
  obtain ⟨h₂,hsub,hb⟩ := (b.best v hv).sound hne
  exact ⟨h₂,hsub.trans (Mandate.Tape.inc_sub b.flip v),hb⟩

theorem leaf_draft (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hk : k ≠ r) {z : Quadruple}
    (hz : z ∈ leafOffers (job d C r) w (name d C k)) :
    let F := fun i : Fin n => leafRank (job d C r) w (name d C k) z i.val
    ∃ P, Outer.Requests (encoding h hw) (leafTickets (job d C r) w (name d C k) z) P ∧
      ∃ A B, LeafWork X r k F P A B := by
  let D := tape h hw
  let H := graph (graphInput G,d) w.1
  let s := row (fibers d) (name d C k)
  let p := Mandate.instanceFor H s (physicalRanks d w) false
  let m := allowance d (name d C k) + 1
  let R := (List.range H.verts.length).map (Mandate.Staged.exitsAt p z)
  let U (v : Fin n) := univ.filter fun e => D.pos e ∈ row R v.val
  have he : H.verts.length = n := by unfold H;rw [D.verts];simp
  have hy (v : Fin n) : D.Lists (row R v.val) (U v) := by
    intro j
    constructor
    · intro hj
      have hp : j ∈ Outer.indices H := by
        unfold R at hj
        rw [he,row_range] at hj
        exact (List.mem_filter.mp hj).1
      obtain ⟨e,rfl⟩ := (D.positions _).mp hp
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    rintro ⟨e,he',rfl⟩
    exact (mem_filter.mp he').2
  obtain ⟨P,hP,_⟩ := D.registers hy
  have hp (v : Fin n) : D.Lists (Mandate.choose H v.val
      (Mandate.Staged.exitsAt p z v.val)) (P v) := by
    have hq := hP v
    unfold R at hq
    rw [Mandate.requests,he,row_range,row_range] at hq
    exact hq
  have hf := fits h hw ho k
  change z ∈ offers (Mandate.instanceFor H s (physicalRanks d w) false) m at hz
  have hu := (List.mem_filter.mp hz).2
  rw [Bool.and_eq_true] at hu
  obtain ⟨hu,hc⟩ := hu
  obtain ⟨ht,hi⟩ := (usable_iff hf).mp hu
  let f := fun v : Fin n => Mandate.Staged.weight H s z v.val
  obtain ⟨A,B,hfl,hd⟩ := Mandate.Staged.direct D f hi
  refine ⟨P,⟨fun v => hP v⟩,A,B,hfl,hd,?_,?_,?_⟩
  · intro i hi
    exact mt (D.empty_iff (Mandate.Staged.exits_read D (q:=false) hf hfl hd hi)).mpr (ht i hi)
  · intro v hv
    exact D.selected (Mandate.Staged.exits_read D hf hfl hd hv) (hp v)
  have hu := of_decide_eq_true hc
  rw [Mandate.Staged.total_eq D hf hfl hd (fun v _=>hp v)] at hu
  have hl : s.length = (fiber k).card := by
    obtain ⟨hv,he⟩ := cell h k
    exact hv.card.symm.trans (congrArg Finset.card he)
  have hc : limit r k + 2 = 2 * ((2 * s.length + m : ℕ) : ℝ) := by
    simp [limit,hk,Wiring.base,hl,m,allowance_eq h]
    ring
  rw [hc]
  gcongr

end Poly.Layout.Physical.Remote
