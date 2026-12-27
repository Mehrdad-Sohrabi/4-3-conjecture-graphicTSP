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

variable {h : Recorded d C} {hw : Written d C X w} {A : List ℕ}

theorem local_ticket_spec (h : Recorded d C) (hw : Written d C X w) (r : C.Piece) (A : List ℕ) :
    ∃ P, Outer.Requests (encoding h hw) (localTickets (job d C r) w A) P ∧
      (∀ i, ∀ e ∈ P i, ((encoding h hw).idx e).val ∉ A) ∧
      ∀ k, Mandate.Emits (liveTape h hw A) (fiber k) (row (fibers d) (name d C k))
        (physicalRanks d w) (decide (k = r)) (Outer.Pruned.restrict (encoding h hw) A P) := by
  let D := liveTape h hw A
  let H := Outer.Pruned.shrink (graph (graphInput G,d) w.1) A
  let u := physicalRanks d w
  let R := batch H d u (name d C r)
  let U (v : Fin n) := univ.filter fun e => D.pos e ∈ row R v.val
  have he : H.verts.length = n := by unfold H;rw [D.verts];simp
  have hy (v : Fin n) : D.Lists (row R v.val) (U v) := by
    intro j
    constructor
    · intro hj
      have hp : j ∈ Outer.indices H := by
        unfold R at hj
        rw [batch,he,row_range] at hj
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
    change j ∈ row (localTickets (job d C r) w A) i.val ↔ _
    let g := graph (graphInput G,d) w.1
    have hh : row (localTickets (job d C r) w A) i.val =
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
  intro k v hv
  have hv' : C.owner v = k := mem_fiber.mp hv
  have hk : (name d C k == name d C r) = decide (k = r) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,(name_inj h).eq_iff]
  have hq := hP v
  unfold R at hq
  rw [Mandate.requests,he,row_range,batch,he,row_range,site,← name_owner h,hv',hk] at hq
  exact hq

noncomputable def docket (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) (A : List ℕ) :=
  Mandate.instanceFor (Outer.Pruned.shrink (graph (graphInput G,d) w.1) A) (row (fibers d) (name d C k))
    (physicalRanks d w) (decide (k = r))

def ScopePass (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) (A : List ℕ) :=
  let p := docket d C w r k A
  Mandate.least p ∈ Mandate.poles p ∧ 2 * (Mandate.total p (Mandate.least p) : ℝ) ≤ limit r k

theorem trim_cost (h : Recorded d C) (A : List ℕ) :
    enough (docket d C w r k A) (C.allowance k) ↔ ScopePass d C w r k A := by
  let p := docket d C w r k A
  have hn : (Mandate.poles p).isEmpty = false ↔ Mandate.least p ∈ Mandate.poles p := by
    rw [List.isEmpty_eq_false_iff]
    constructor
    · intro he
      obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr he)
      exact (Mandate.least_spec hz).1
    exact fun h => List.ne_nil_of_mem h
  have hl : p.2.1.length = (fiber k).card := by
    obtain ⟨hv,he⟩ := cell h k
    exact hv.card.symm.trans (congrArg Finset.card he)
  unfold enough ScopePass
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  rw [hn,and_congr_right_iff]
  intro _
  change Mandate.total p (Mandate.least p) + (if decide (k = r) then 2 else 0) ≤
    2 * p.2.1.length + C.allowance k ↔ 2 * (Mandate.total p (Mandate.least p) : ℝ) ≤ limit r k
  rw [hl,← Nat.cast_le (α:=ℝ)]
  by_cases he : k = r <;> simp [limit,base,he] <;> constructor <;> intro hh <;> linarith


end Poly.Layout.Physical.Remote
