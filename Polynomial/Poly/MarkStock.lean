import Poly.MarkRep

/-! # A polynomial domain of legal oriented labels

Clipping the state to the two orientations of each physical key gives
a space bound on every input, including those without graph semantics.
-/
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


def forward (d : Record) (z : Pair) : Link := (z,leader d z.1,leader d z.2)
def backward (d : Record) (z : Pair) : Link := (z,leader d z.2,leader d z.1)

def stock (p : Input) : Table :=
  (exterior p).map (forward p.2) ++ (exterior p).map (backward p.2)

def clip (s l : Table) := s.filter fun z => l.contains z

section
variable {α : Type} {E : α ↪ List Bool} {a : α → Record}
    {l m : α → Table} {z : α → Pair} {p : α → Input}

@[fun_prop] theorem forward_time (hd : ComputableInPolyTime a E ERecord)
    (hz : ComputableInPolyTime z E EP) :
    ComputableInPolyTime (fun t => forward (a t) (z t)) E (encPair EP EP) := by
  unfold forward EP
  fun_prop

@[fun_prop] theorem backward_time (hd : ComputableInPolyTime a E ERecord)
    (hz : ComputableInPolyTime z E EP) :
    ComputableInPolyTime (fun t => backward (a t) (z t)) E (encPair EP EP) := by
  unfold backward EP
  fun_prop

@[fun_prop] theorem stock_time (hp : ComputableInPolyTime p E EI) :
    ComputableInPolyTime (fun t => stock (p t)) E ET := by
  have hh := exterior_time.comp hp
  unfold stock ET
  fun_prop

@[fun_prop] theorem clip_time (hl : ComputableInPolyTime l E ET) (hm : ComputableInPolyTime m E ET) :
    ComputableInPolyTime (fun t => clip (l t) (m t)) E ET := by
  unfold clip ET
  fun_prop
end

open GraphicTSP.Input
noncomputable section

theorem stock_mem (h : Recorded d C) {z : Link} :
    z ∈ stock (graphInput G,d) ↔ ∃ u i j, C.exterior.joins u i j ∧ record d C u i j = z := by
  have eq (u : Edge C.packing G) (z : Link) :
      forward d (code u) = z ∨ backward d (code u) = z ↔
      ∃ i j, C.exterior.joins u i j ∧ record d C u i j = z := by
    have hj : (∃ i j, C.exterior.joins u i j ∧ record d C u i j = z) ↔
        record d C u (C.owner u.val.1) (C.owner u.val.2) = z ∨
        record d C u (C.owner u.val.2) (C.owner u.val.1) = z := by
      constructor
      · rintro ⟨i,j,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),rfl⟩
        · exact .inl rfl
        exact .inr rfl
      rintro (rfl|rfl)
      · exact ⟨_,_,.inl ⟨rfl,rfl⟩,rfl⟩
      exact ⟨_,_,.inr ⟨rfl,rfl⟩,rfl⟩
    rw [hj]
    unfold forward backward record code sorted
    split <;> simp only [name_owner h]; tauto
  simp only [stock,List.mem_append,List.mem_map,in_exterior h]
  constructor
  · rintro (⟨_,⟨u,rfl⟩,he⟩ | ⟨_,⟨u,rfl⟩,he⟩)
    · exact ⟨u,(eq _ _).mp (.inl he)⟩
    exact ⟨u,(eq _ _).mp (.inr he)⟩
  rintro ⟨u,hu⟩
  rcases (eq _ _).mpr hu with he|he
  · exact .inl ⟨_,⟨u,rfl⟩,he⟩
  exact .inr ⟨_,⟨u,rfl⟩,he⟩

theorem Represents.clipped (R : Represents d C F g l) (h : Recorded d C) :
    Represents d C F g (clip (stock (graphInput G,d)) l) := by
  intro z
  rw [clip,List.mem_filter,List.contains_iff_mem,←R z]
  apply and_iff_right_of_imp
  intro hz
  obtain ⟨u,_,i,j,hj,_,rfl⟩ := (R z).mp hz
  exact (stock_mem h).mpr ⟨u,i,j,hj,rfl⟩

end
end Poly.Layout.Mark
