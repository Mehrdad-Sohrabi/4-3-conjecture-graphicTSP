import Poly.MarkTrace

/-! # Translating directed tables into orders of the physical vertices -/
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


noncomputable section

def Represents (d : Record) (C : Cover G) (F : Finset (Edge C.packing G))
    (g : C.Piece → ℕ) (l : Table) :=
  ∀ z, z ∈ l ↔ ∃ e ∈ F, ∃ x y, C.exterior.joins e x y ∧ g y < g x ∧ record d C e x y = z

theorem join_eq (hj : C.exterior.joins e i j) (hk : C.exterior.joins e i x) : j = x := by
  unfold Ends.joins at *
  grind

theorem head_lt (hj : C.exterior.joins e i j) (hh : Leads C.exterior g e i) : g j < g i := by
  obtain ⟨x,hj',hh⟩ := hh
  exact join_eq hj' hj ▸ hh

theorem Represents.leads (R : Represents d C F g l) (h : Recorded d C) :
    record d C e i j ∈ l ↔ e ∈ F ∧ C.exterior.joins e i j ∧ g j < g i := by
  rw [R]
  constructor
  · rintro ⟨u,hu,a,b,hj,hl,he⟩
    obtain ⟨rfl,rfl,rfl⟩ := (record_eq h).mp he
    exact ⟨hu,hj,hl⟩
  exact fun ⟨hu,hj,hl⟩ => ⟨_,hu,_,_,hj,hl,rfl⟩

theorem Represents.relabel (R : Represents d C F g l)
    (ht : ∀ e ∈ F, ∃ v, Leads C.exterior g e v)
    (hh : ∀ e ∈ F, ∀ v, Leads C.exterior g e v → Leads C.exterior k e v) :
    Represents d C F k l := by
  intro z
  rw [R]
  constructor
  · rintro ⟨u,hu,a,b,hj,hl,rfl⟩
    exact ⟨u,hu,a,b,hj,head_lt hj (hh u hu a ⟨b,hj,hl⟩),rfl⟩
  rintro ⟨u,hu,a,b,hj,hl,rfl⟩
  obtain ⟨v,hv⟩ := ht _ hu
  obtain rfl := (hh u hu v hv).unique ⟨b,hj,hl⟩
  exact ⟨u,hu,_,b,hj,head_lt hj hv,rfl⟩

theorem Represents.add (R : Represents d C F g l) (S : Represents d C B g m) :
    Represents d C (F ∪ B) g (l ++ m) := by
  intro z
  rw [List.mem_append,R z,S z]
  simp only [mem_union]
  constructor
  · rintro (⟨e,he,hh⟩|⟨e,he,hh⟩)
    · exact ⟨_,.inl he,hh⟩
    exact ⟨_,.inr he,hh⟩
  rintro ⟨e,he|he,hh⟩
  · exact .inl ⟨_,he,hh⟩
  exact .inr ⟨_,he,hh⟩

theorem Represents.insert (R : Represents d C F g l) (hj : C.exterior.joins e i j)
    (hh : Leads C.exterior g e i)
    (hm : ∀ z, z ∈ m ↔ z = record d C e i j ∨ z ∈ l) :
    Represents d C (insert e F) g m := by
  intro z
  rw [hm,R]
  constructor
  · rintro (rfl|⟨e',he',hh'⟩)
    · exact ⟨e,mem_insert_self _ _,i,j,hj,head_lt hj hh,rfl⟩
    exact ⟨e',mem_insert_of_mem he',hh'⟩
  rintro ⟨u,hu,a,b,hj',hl,rfl⟩
  rcases mem_insert.mp hu with rfl|hu
  · obtain rfl := hh.unique ⟨b,hj',hl⟩
    obtain rfl := join_eq hj hj'
    exact .inl rfl
  exact .inr ⟨_,hu,_,_,hj',hl,rfl⟩

theorem Represents.starts (R : Represents d C F g l) (h : Recorded d C)
    (up : ∀ e ∈ F, ∃ v ∈ U, Leads C.exterior g e v)
    (ex : ∀ v ∈ U, ∃ e ∈ F, Leads C.exterior g e v) :
    name d C i ∈ Mark.starts l ↔ i ∈ U := by
  constructor
  · intro hm
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
    obtain ⟨u,hu,a,b,hj,hl,rfl⟩ := (R _).mp hz
    obtain ⟨v,hv,hv'⟩ := up _ hu
    obtain rfl := (name_inj h : Function.Injective _) (show name d C a = name d C i from he)
    exact hv'.unique ⟨_,hj,hl⟩ ▸ hv
  intro hi
  obtain ⟨u,hu,b,hj,hl⟩ := ex i hi
  exact List.mem_map.mpr ⟨_,(R.leads h).mpr ⟨hu,hj,hl⟩,rfl⟩

theorem base_repr (h : Recorded d C) (hc : Encodes d q Y)
    (hD : partSet d C q.1.2.1 ⊆ partSet d C q.1.1) :
    Represents d C Y.labels (depth Y) (startTable d q) := by
  intro z
  rw [base_mem h hc]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,Y.edge_mem u,_,_,Y.joins_edge u,descends Y hD u,rfl⟩
  rintro ⟨e,he,i,j,hj,hl,rfl⟩
  obtain ⟨u,rfl⟩ := Y.has_label he
  have hh : Leads C.exterior (depth Y) (Y.edge u) (Y.start u) :=
    ⟨_,Y.joins_edge u,descends Y hD u⟩
  obtain rfl := hh.unique ⟨_,hj,hl⟩
  obtain rfl := join_eq (Y.joins_edge u) hj
  exact ⟨_,rfl⟩

end
end Poly.Layout.Mark
