import Poly.MarkDetach

/-! # Following the directed parent map up to the first used member -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}


def starts (l : Table) := l.map fun z => z.2.1

def unused (q : Result) (l : Table) :=
  q.1.2.1.filter fun a => !(starts l).contains a

def guide (d : Record) (q : Result) (i : ℕ) : Rows :=
  (List.range (order d)).map fun x => [(onward d q i x).2.2]

def trace (d : Record) (q : Result) (l : Table) (i x : ℕ) :=
  (component (guide d q i) (unused q l) x).map (onward d q i)

section
variable {α : Type} {E : α ↪ List Bool} {a : α → Record} {b : α → Result} {i x : α → ℕ}
    {l : α → Table}

@[fun_prop] theorem starts_time (hl : ComputableInPolyTime l E ET) :
    ComputableInPolyTime (fun t => starts (l t)) E EL := by
  unfold starts EL
  fun_prop

@[fun_prop] theorem unused_time (hq : ComputableInPolyTime b E EX) (hl : ComputableInPolyTime l E ET) :
    ComputableInPolyTime (fun t => unused (b t) (l t)) E EL := by
  unfold unused EL
  fun_prop

@[fun_prop] theorem guide_time (hd : ComputableInPolyTime a E ERecord) (hq : ComputableInPolyTime b E EX)
    (hi : ComputableInPolyTime i E encUnary) :
    ComputableInPolyTime (fun t => guide (a t) (b t) (i t)) E ER := by
  unfold guide ER EL
  fun_prop

@[fun_prop] theorem trace_time (hd : ComputableInPolyTime a E ERecord) (hq : ComputableInPolyTime b E EX)
    (hl : ComputableInPolyTime l E ET) (hi : ComputableInPolyTime i E encUnary)
    (hx : ComputableInPolyTime x E encUnary) :
    ComputableInPolyTime (fun t => trace (a t) (b t) (l t) (i t) (x t)) E ET := by
  unfold trace ET
  fun_prop

end

theorem singleton_reach {A : Rows} {s : List ℕ} {x y z : ℕ}
    (hx : x ∈ s) (hr : row A x = [y]) :
    z ∈ component A s x ↔ z = x ∨ z ∈ component A s y := by
  constructor
  · exact fun h => Layout.sound (p:=((A,x),s)) (fun i => i = x ∨ i ∈ component A s y)
      (fun _ _ he => .inl he) (by
        rintro i hi j (rfl|hj) he
        · change i ∈ row A j at he
          rw [hr,List.mem_singleton] at he
          exact .inr (closed hi (.inl he))
        exact .inr (closed hi (.inr ⟨_,hj,he⟩))) _ h
  rintro (rfl|h)
  · exact comp_self hx
  exact Layout.sound (p:=((A,y),s)) (fun i => i ∈ component A s x)
    (fun _ hi he => closed hi (.inr ⟨_,comp_self hx,by simp [hr,he]⟩))
    (fun _ hi _ hj he => closed hi (.inr ⟨_,hj,he⟩)) _ h

theorem no_trace {l : Table} {i x : ℕ} (hn : x ∉ unused q l) (z : Link) :
    z ∉ trace d q l i x := by
  intro hm
  obtain ⟨y,hy,_⟩ := List.mem_map.mp hm
  exact Layout.sound (p:=((guide d q i,x),unused q l)) (fun _ => False)
    (fun _ hi he => hn (Eq.mp (congrArg (· ∈ unused q l) he) hi)) (fun _ _ _ h _ => h) _ hy

theorem name_bound (h : Recorded d C) (x : C.Piece) : name d C x < order d :=
  List.mem_range.mp (List.mem_filter.mp (name_mem h x)).1

theorem trace_step {l : Table} {i x y : ℕ} (hx : x ∈ unused q l) (hh : x < order d)
    (he : (onward d q i x).2.2 = y) (z : Link) :
    z ∈ trace d q l i x ↔ z = onward d q i x ∨ z ∈ trace d q l i y := by
  have hr : row (guide d q i) x = [y] := by
    rw [←he]
    exact row_range (fun a => [(onward d q i a).2.2]) (⟨x,hh⟩ : Fin (order d))
  simp only [trace,List.mem_map,singleton_reach hx hr]
  constructor
  · rintro ⟨k,(rfl|hk),rfl⟩
    · exact .inl rfl
    exact .inr ⟨_,hk,rfl⟩
  rintro (rfl|⟨k,hk,rfl⟩)
  · exact ⟨_,.inl rfl,rfl⟩
  exact ⟨_,.inr hk,rfl⟩

end Poly.Layout.Mark
