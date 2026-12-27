import Poly.OrderDraft
import Poly.RedRunStageSpec
open Poly.Weave

/-! # Correctness of the computed exits -/
namespace Poly.Layout.Mandate.Staged
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}

open Poly.Outer.Direct
variable {S R H : Finset (Fin n)} {P : Fin n → Finset E} {A B : E → Fin n}
    {M : SimpleGraph (Fin n)} {rank : Fin n → ℕ}

variable {w : List ℕ} {q : Bool} {z : Quadruple}
variable (D : Tape a b G)
variable {c : ℕ}

theorem selected_draft (h : Fits a b S rank s w)
    (hh : ∀ e, M.Adj (a e) (b e)) (hs : S.Nonempty)
    (hz : z ∈ offers (instanceFor G s w false) c)
    (hp : ∀ v ∈ S, D.Lists (choose G v.val (exitsAt (instanceFor G s w false) z v.val)) (P v)) :
    Draft M a b S rank false (2 * ((2 * s.length + c : ℕ) : ℝ)) P := by
  have hu := (List.mem_filter.mp hz).2
  rw [Bool.and_eq_true] at hu
  obtain ⟨hu,hc⟩ := hu
  obtain ⟨ht,hi⟩ := (usable_iff h).mp hu
  let f := fun v : Fin n => weight G s z v.val
  obtain ⟨A,B,hf,hd⟩ := direct D f hi
  have hb (v) (hv : v ∈ S) : Best a b v (exits A v) (P v) :=
    D.selected (exits_read D h hf hd hv) (hp v hv)
  constructor
  · intro v hv hne
    obtain ⟨h₂,hsub,hb⟩ := (hb v hv).sound hne
    exact ⟨h₂,hsub.trans (Tape.inc_sub hf v),hb⟩
  obtain ⟨t,ht'⟩ := hs
  refine ⟨t,ht',?_⟩
  have he (i) (hi : i ∈ S) : exits A i ≠ ∅ :=
    mt (D.empty_iff (exits_read D (q:=false) h hf hd hi)).mpr (ht i hi)
  refine ⟨A,B,f,hf,hd,fun i hi _ => he i hi,hb,?_,hh,h.down⟩
  have hu := of_decide_eq_true hc
  rw [total_eq D h hf hd hp] at hu
  gcongr

end Poly.Layout.Mandate.Staged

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

variable {h : Recorded d C} {hw : Written d C X w} {A : List ℕ}
open Mandate.Staged

theorem stage_draft_with (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (r k : C.Piece) (A : List ℕ) (b : ℕ) :
    ∃ P, Outer.Requests (encoding h hw) (stageTicketsWith (job d C r) w (name d C k) A b) P ∧
      (∀ i, ∀ e ∈ P i, ((encoding h hw).idx e).val ∉ A) ∧
      (canStageWith (job d C r) w (name d C k) A b = true →
       Mandate.Draft G (fun e : Kept h hw A => X.a e.val) (fun e => X.b e.val)
         (fiber k) X.level (decide (k = r)) (limit r k + 2 * b) (Outer.Pruned.restrict (encoding h hw) A P)) := by
  let D := liveTape h hw A
  let H := Outer.Pruned.shrink (graph (graphInput G,d) w.1) A
  let p := Mandate.instanceFor H (row (fibers d) (name d C k)) (physicalRanks d w) false
  let c := allowance d (name d C k) + b
  let R := choices p c
  have hr : R = (List.range H.verts.length).map (Mandate.Staged.exitsAt p (picked p c)) := rfl
  let U (v : Fin n) := univ.filter fun e => D.pos e ∈ row R v.val
  have he : H.verts.length = n := by unfold H;rw [D.verts];simp
  have hy (v : Fin n) : D.Lists (row R v.val) (U v) := by
    intro j
    constructor
    · intro hj
      have hp : j ∈ Outer.indices H := by
        rw [hr,he,row_range] at hj
        exact (List.mem_filter.mp hj).1
      obtain ⟨e,rfl⟩ := (D.positions _).mp hp
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    rintro ⟨e,he',rfl⟩
    exact (mem_filter.mp he').2
  obtain ⟨P,hP,_⟩ := D.registers hy
  let F := (⟨Subtype.val,Subtype.val_injective⟩ : Kept h hw A ↪ X.Wire)
  let Q := fun i => (P i).map F
  have heq : Outer.Pruned.restrict (encoding h hw) A Q = P := by
    funext i
    ext e
    simp [Outer.Pruned.restrict,Q,F]
  refine ⟨Q,⟨?_⟩,?_,?_⟩
  · intro i j
    change j ∈ row (stageTicketsWith (job d C r) w (name d C k) A b) i.val ↔ _
    let g := graph (graphInput G,d) w.1
    have hh : row (stageTicketsWith (job d C r) w (name d C k) A b) i.val =
        (row (Mandate.requests H R) i.val).map fun t => (Outer.Pruned.keep g A).getD t 0 := by
      change ((Mandate.requests H R).map _).getD i.val [] = _
      simp [row,List.getD_eq_getElem?_getD,List.getElem?_map]
      cases (Mandate.requests H R)[i.val]? <;> rfl
    rw [hh,List.mem_map]
    constructor
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨e,he,rfl⟩ := (hP i m).mp hm
      exact ⟨e.val,mem_map.mpr ⟨e,he,rfl⟩,(Outer.Pruned.slot_read (encoding h hw) A e).symm⟩
    rintro ⟨e,he,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_map.mp he
    exact ⟨_,(hP i _).mpr ⟨y,hy,rfl⟩,Outer.Pruned.slot_read (encoding h hw) A y⟩
  · intro i e he
    obtain ⟨y,hy,rfl⟩ := mem_map.mp he
    exact y.property
  rw [heq]
  intro hx
  change (name d C k != name d C r && !(offers p c).isEmpty) = true at hx
  rw [Bool.and_eq_true,bne_iff_ne,(name_inj h).ne_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff] at hx
  have hz : picked p c ∈ offers p c :=
    head_witness _ (List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr hx.2))
  have hf := liveFits h hw ho k A
  have hn : (fiber k).Nonempty := by
    obtain ⟨i,hi,_⟩ := List.mem_flatMap.mp (List.mem_filter.mp hz).1
    obtain ⟨u,hu,_⟩ := (hf.names _).mp hi
    exact ⟨u,hu⟩
  have hl : (row (fibers d) (name d C k)).length = (fiber k).card := by
    obtain ⟨hv,he⟩ := cell h k
    exact hv.card.symm.trans (congrArg Finset.card he)
  have hc : limit r k + 2 * b = 2 * ((2 * (row (fibers d) (name d C k)).length + c : ℕ) : ℝ) := by
    simp [limit,hx.1,base,hl,c,allowance_eq h]
    ring
  rw [hc,decide_eq_false hx.1]
  apply Mandate.Staged.selected_draft D hf (fun e => X.physical e.val) hn hz
  intro v _
  have hq := hP v
  rw [Mandate.requests,he,row_range,hr,he,row_range] at hq
  exact hq

theorem stage_draft (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (r k : C.Piece) (A : List ℕ) :
    ∃ P, Outer.Requests (encoding h hw) (stageTickets (job d C r) w (name d C k) A) P ∧
      (∀ i, ∀ e ∈ P i, ((encoding h hw).idx e).val ∉ A) ∧
      (canStage (job d C r) w (name d C k) A = true →
       Mandate.Draft G (fun e : Kept h hw A => X.a e.val) (fun e => X.b e.val)
         (fiber k) X.level (decide (k = r)) (limit r k) (Outer.Pruned.restrict (encoding h hw) A P)) := by
  simpa only [stageTickets,canStage,Nat.cast_zero,mul_zero,add_zero] using stage_draft_with h hw ho r k A 0

end Poly.Layout.Physical.Remote
