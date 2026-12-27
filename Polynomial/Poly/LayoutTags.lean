import Poly.LayoutExterior

/-! # Tags and fixed sites from cover data -/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Slots GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def plain (d : Record) (x : ℕ) := (row (fibers d) x).length == 1

def ordinary (d : Record) (x : ℕ) :=
  let s := row (fibers d) x
  s.all fun i =>
    let t := neighbors (List.range (order d)) d.2.2.1 i
    t.length == 2 && (t.all fun j => s.contains j) && !(d.1.1.2.contains i)

def corner (d : Record) (v : ℕ) :=
  !(neighbors (List.range (order d)) d.1.1.1.2 v).isEmpty

def fixed (d : Record) (x : ℕ) :=
  (row (fibers d) x).filter fun i =>
    corner d i && (neighbors (List.range (order d)) (interior d) i).length == 2 &&
      !(neighbors (List.range (order d)) d.2.2.1 i).isEmpty

def credit (d : Record) (i : ℕ) :=
  (if d.1.1.2.contains i then 1 else 0) +
    ((if d.2.2.2.1.contains i then 1 else 0) +
      Trim.vacancy (order d) d.1.1.1.2 d.2.2 i)

def allowance (d : Record) (x : ℕ) :=
  ((row (fibers d) x).map (credit d)).sum

variable {α : Type} {e : α ↪ List Bool} {a : α → Record} {x : α → ℕ}

@[fun_prop] theorem interior' (ha : ComputableInPolyTime a e ERecord) :
    ComputableInPolyTime (fun t => interior (a t)) e ER := interior_time.comp ha

@[fun_prop] theorem plain_time (ha : ComputableInPolyTime a e ERecord)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => plain (a t) (x t)) e encBool := by
  unfold plain
  fun_prop

set_option maxHeartbeats 400000 in
@[fun_prop] theorem ordinary_time (ha : ComputableInPolyTime a e ERecord)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => ordinary (a t) (x t)) e encBool := by
  have hm : ComputableInPolyTime (fun p : Record × ℕ => ordinary p.1 p.2)
      (encPair ERecord encUnary) encBool := by
    unfold ordinary ERecord EO Trim.EI Trim.EP EInfo ER EL
    dsimp only
    fun_prop
  exact hm.comp (g:=fun t => (a t,x t)) (ha.prod hx)

set_option maxHeartbeats 400000 in
@[fun_prop] theorem fixed_time (ha : ComputableInPolyTime a e ERecord)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => fixed (a t) (x t)) e EL := by
  have hm : ComputableInPolyTime (fun p : Record × ℕ => fixed p.1 p.2)
      (encPair ERecord encUnary) EL := by
    unfold fixed corner ERecord EO Trim.EI Trim.EP EInfo ER EL
    fun_prop
  exact hm.comp (g:=fun t => (a t,x t)) (ha.prod hx)

@[fun_prop] theorem credit_time (ha : ComputableInPolyTime a e ERecord)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => credit (a t) (x t)) e encUnary := by
  have hm : ComputableInPolyTime (fun p : Record × ℕ => credit p.1 p.2)
      (encPair ERecord encUnary) encUnary := by
    unfold credit Trim.vacancy ERecord EO Trim.EI Trim.EP EInfo ER EL
    fun_prop
  exact hm.comp (g:=fun t => (a t,x t)) (ha.prod hx)

@[fun_prop] theorem allowance_time (ha : ComputableInPolyTime a e ERecord)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun t => allowance (a t) (x t)) e encUnary := by
  unfold allowance
  apply GraphicTSP.Matching.sum'
  fun_prop

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

theorem all_valid {s : List ℕ} (hs : Valid n s) {f : ℕ → Bool} :
    s.all f ↔ ∀ v : Fin n, v.val ∈ s → f v.val := by
  rw [List.all_eq_true]
  exact ⟨fun h v => h _,fun h i hi => h ⟨i,hs.2 i hi⟩ hi⟩

theorem plain_iff (h : Recorded d C) (k : C.Piece) :
    plain d (name d C k) ↔ Contraction.Plain k := by
  obtain ⟨hv,hf⟩ := cell h k
  rw [plain,beq_iff_eq,← hv.card,hf]
  obtain ⟨i,hi⟩ := onto C.packing k
  constructor
  · intro he a b ha hb
    obtain ⟨x,hx⟩ := card_eq_one.mp he
    have hh (v) (e : part C.packing v = k) : v = x :=
      mem_singleton.mp (hx ▸ mem_fiber.mpr e)
    exact (hh a ha).trans (hh b hb).symm
  intro hp
  have hh : fiber k = {i} := by
    ext v
    rw [mem_fiber,mem_singleton]
    exact ⟨fun he => hp _ _ he hi,by rintro rfl;exact hi⟩
  rw [hh,card_singleton]

theorem ordinary_iff (h : Recorded d C) (k : C.Piece) :
    ordinary d (name d C k) ↔ C.Ordinary k := by
  obtain ⟨hv,hf⟩ := cell h k
  unfold ordinary
  dsimp only
  rw [all_valid hv]
  have hh (i : Fin n) : Valid n (neighbors (List.range n) d.2.2.1 i.val) :=
    (valid_range n).sub List.filter_sublist
  have hs (i : Fin n) :
      (neighbors (List.range n) d.2.2.1 i.val).all
        (fun j => (row (fibers d) (name d C k)).contains j) ↔ kept C.m i ⊆ fiber k := by
    rw [all_valid (hh i),← h.2.2.1,← neighbors_eq,← hf]
    simp [Finset.subset_iff]
  have hi (i : Fin n) : i.val ∈ row (fibers d) (name d C k) ↔ i ∈ fiber k := by
    rw [← mem_elems,hf]
  have hp (i : Fin n) : (!(d.1.1.2.contains i.val)) ↔ i ∉ C.P := by
    simp [h.1.2.2.1]
  simp only [hi,order_eq h,Bool.and_eq_true,neighbors_card,h.2.2.1,beq_iff_eq,hs,hp]
  constructor
  · intro ht
    have hc : Closed C.m (fiber k) := fun i hi' => (ht i hi').1
    have hd : Disjoint (fiber k) C.P := disjoint_left.mpr (fun i hi' => (ht i hi').2)
    exact ⟨hc,hd,C.ordinary _ hc hd⟩
  intro ht i hi'
  exact ⟨ht.1 i hi',disjoint_left.mp ht.2.1 hi'⟩

theorem corner_iff (h : Recorded d C) (i : Fin n) :
    corner d i.val ↔ C.Corner i := by
  rw [corner,order_eq h]
  simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff,← List.length_pos_iff,
    neighbors_card,h.1.2.1.eq,Finset.card_pos]
  rfl

theorem fixed_eq (h : Recorded d C) (k : C.Piece) :
    elems n (fixed d (name d C k)) = C.fixedSites k := by
  ext i
  have hi : i.val ∈ row (fibers d) (name d C k) ↔ i ∈ fiber k := by
    rw [← mem_elems,(cell h k).2]
  simp only [mem_elems,fixed,List.mem_filter,hi,Bool.and_eq_true,corner_iff h,order_eq h,
    neighbors_card,(interior_codes h).eq,beq_iff_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    ← List.length_pos_iff,h.2.2.1,Cover.fixedSites,mem_filter,Finset.card_pos,
    ← ne_empty_iff_nonempty,and_assoc]

theorem credit_eq (h : Recorded d C) (i : Fin n) : credit d i.val = C.coin i := by
  classical
  simp only [credit,Trim.vacancy,order_eq h,List.contains_iff_mem,neighbors_card,
    h.1.2.1.eq,h.2.2.1,Cover.coin,RingLines.vacancy,capacity,mem_compl,h.1.2.2.1,
    ← h.2.2.2.1,← h.2.2.2.2,mem_elems,List.isEmpty_iff_length_eq_zero,
    Finset.card_eq_zero,← ne_empty_iff_nonempty]
  split_ifs <;> first | rfl | contradiction

theorem allowance_eq (h : Recorded d C) (k : C.Piece) :
    allowance d (name d C k) = C.allowance k := by
  obtain ⟨hv,hf⟩ := cell h k
  let s := row (fibers d) (name d C k)
  have he : (fiber k).image Fin.val = s.toFinset := by
    ext x
    rw [← hf]
    simp only [mem_image,mem_elems,List.mem_toFinset]
    exact ⟨fun ⟨i,hi,e⟩ => e ▸ hi,fun hx => ⟨⟨x,hv.2 x hx⟩,hx,rfl⟩⟩
  rw [allowance,← List.sum_toFinset _ hv.1,he.symm,sum_image (Fin.val_injective.injOn)]
  exact sum_congr rfl (fun i _ => credit_eq h i)

end Poly.Layout
