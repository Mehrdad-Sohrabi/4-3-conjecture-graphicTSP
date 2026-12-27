import Poly.MarkRep

/-! # Testing the local condition which permits an arm -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}

variable {W J : Type} [Fintype W] [Fintype J] {P : Dispatch.PlanFor hint d C o r q.1}
  {Y : Ear.Layer.Frame P W J} {e : Edge C.packing G}

open Gap.Ear.Sprout
variable {K D U A : Finset C.Piece} {F B : Finset (Edge C.packing G)}
    {g k : C.Piece → ℕ} {l m : Table} {y : C.Piece}


def railAt (d : Record) (i : ℕ) (z : Pair) :=
  !(plain d i) && (row (packing d) z.1).contains z.2

def allowed (d : Record) (b : Table) (i : ℕ) (z : Pair) :=
  b.any fun u => u.2.1 == i && railAt d i u.1 && stamp d i u.1 != stamp d i z &&
    b.any fun v => v.2.1 == i && u.1 != v.1 && stamp d i u.1 == stamp d i v.1

def clear (b l : Table) (i : ℕ) :=
  l.all fun v => v.2.2 != i && (v.2.1 != i || (b.map Prod.fst).contains v.1)

def eligible (d : Record) (q : Result) (l : Table) (z : Link) :=
  let b := startTable d q
  (starts b).contains z.2.1 && clear b l z.2.1 && !((b.map Prod.fst).contains z.1) &&
    allowed d b z.2.1 z.1 && (q.1.2.1.contains z.2.2 || !(q.1.1.contains z.2.2))

section
variable {α : Type} {E : α ↪ List Bool} {a : α → Record} {b : α → Result} {i : α → ℕ}
    {l m : α → Table} {z : α → Pair} {u : α → Link}

@[fun_prop] theorem railAt_time (hd : ComputableInPolyTime a E ERecord)
    (hi : ComputableInPolyTime i E encUnary) (hz : ComputableInPolyTime z E EP) :
    ComputableInPolyTime (fun t => railAt (a t) (i t) (z t)) E encBool := by
  have h := packing_time.comp hd
  unfold railAt
  fun_prop

@[fun_prop] theorem allowed_time (hd : ComputableInPolyTime a E ERecord)
    (hb : ComputableInPolyTime m E ET) (hi : ComputableInPolyTime i E encUnary)
    (hz : ComputableInPolyTime z E EP) :
    ComputableInPolyTime (fun t => allowed (a t) (m t) (i t) (z t)) E encBool := by
  unfold allowed
  fun_prop

@[fun_prop] theorem clear_time (hb : ComputableInPolyTime m E ET)
    (hl : ComputableInPolyTime l E ET) (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun t => clear (m t) (l t) (i t)) E encBool := by
  unfold clear
  fun_prop

@[fun_prop] theorem eligible_time (hd : ComputableInPolyTime a E ERecord)
    (hq : ComputableInPolyTime b E EX) (hl : ComputableInPolyTime l E ET)
    (hz : ComputableInPolyTime u E (encPair EP EP)) :
    ComputableInPolyTime (fun t => eligible (a t) (b t) (l t) (u t)) E encBool := by
  unfold eligible
  dsimp only
  fun_prop

end

noncomputable section

theorem site_eq {u v : Edge C.packing G} :
    stamp d (name d C i) (code u) = stamp d (name d C i) (code v) ↔
      (numbering d C i).port u = (numbering d C i).port v := by
  rw [←colour_inj.eq_iff,index_eq,index_eq]
  simp [Fin.val_inj]

theorem railAt_iff (h : Recorded d C) :
    railAt d (name d C i) (code e) ↔ Ear.Wiring.canExtend C i e := by
  simp only [railAt,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    List.contains_iff_mem,Ear.Wiring.canExtend]
  unfold code sorted
  split <;> simp only [(packing_codes h).2]
  all_goals simp [plain_iff h,SimpleGraph.adj_comm]

theorem any_base (h : Recorded d C) (hc : Encodes d q Y) (P : Link → Bool) :
    (startTable d q).any P ↔ ∃ u : Y.Index, P (record d C (Y.edge u) (Y.start u) (Y.stop u)) := by
  simp only [List.any_eq_true,base_mem h hc]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,hh⟩
    exact ⟨u,hh⟩
  rintro ⟨u,hh⟩
  exact ⟨_,⟨u,rfl⟩,hh⟩

theorem allowed_iff (h : Recorded d C) (hc : Encodes d q Y) :
    allowed d (startTable d q) (name d C i) (code e) ↔
      permit Y (numbering d C) (Ear.Wiring.canExtend C) i e := by
  simp only [allowed,any_base h hc,record,Bool.and_eq_true,beq_iff_eq,
    (name_inj h).eq_iff,bne_iff_ne,railAt_iff h,ne_eq,site_eq,code_inj.eq_iff,Y.edge_inj.eq_iff]
  unfold permit
  constructor
  · rintro ⟨u,⟨⟨hu,ha⟩,hne⟩,v,⟨hv,hne'⟩,he⟩
    exact ⟨u,v,hne',hu,hv,ha,he,hne⟩
  rintro ⟨u,v,hne,hu,hv,ha,he,hne'⟩
  exact ⟨u,⟨⟨hu,ha⟩,hne'⟩,v,⟨hv,hne⟩,he⟩

theorem base_keys (h : Recorded d C) (hc : Encodes d q Y) :
    code e ∈ (startTable d q).map Prod.fst ↔ e ∈ Y.labels := by
  constructor
  · intro he
    obtain ⟨z,hz,he⟩ := List.mem_map.mp he
    obtain ⟨u,rfl⟩ := (base_mem h hc).mp hz
    exact (code_inj he : Y.edge u = e) ▸ Y.edge_mem u
  intro he
  obtain ⟨u,rfl⟩ := Y.has_label he
  exact List.mem_map.mpr ⟨_,(base_mem h hc).mpr ⟨u,rfl⟩,rfl⟩

theorem base_starts (h : Recorded d C) (hc : Encodes d q Y) :
    name d C i ∈ starts (startTable d q) ↔ i ∈ Y.used := by
  constructor
  · intro he
    obtain ⟨z,hz,he⟩ := List.mem_map.mp he
    obtain ⟨u,rfl⟩ := (base_mem h hc).mp hz
    exact (name_inj h he : Y.start u = i) ▸ Y.start_used u
  intro hi
  obtain ⟨u,he⟩ := Y.below ⟨_,Y.used_sub hi⟩ hi
  exact List.mem_map.mpr ⟨_,(base_mem h hc).mpr ⟨u,rfl⟩,congrArg (name d C) he⟩

end
end Poly.Layout.Mark
