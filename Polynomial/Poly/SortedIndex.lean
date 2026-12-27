import Poly.SortedWires

/-! # Bijection between abstract wire labels and physical tape positions -/
namespace Poly.Layout.Physical
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.Input Finset Gap.Ear Dispatch
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution}

noncomputable section
def first (X : Wiring C.packing G) (e : X.Wire) :=
  if X.a e < X.b e then X.a e else X.b e
def second (X : Wiring C.packing G) (e : X.Wire) :=
  if X.a e < X.b e then X.b e else X.a e

theorem sides (X : Wiring C.packing G) (e : X.Wire) :
    (first X e = X.a e ∧ second X e = X.b e) ∨
    (first X e = X.b e ∧ second X e = X.a e) := by
  unfold first second
  split <;> simp

theorem ends (X : Wiring C.packing G) (e : X.Wire) :
    serial X e = ((first X e).val,(second X e).val) := by
  unfold serial sorted first second
  simp only [Fin.lt_def]
  split <;> rfl

def label (h : Recorded d C) (hw : Written d C X w) (e : X.Wire) :
    (graph (graphInput G,d) w.1).Edge :=
  ⟨_,List.idxOf_lt_length_of_mem ((mem_edges h hw).mpr ⟨e,rfl⟩)⟩

theorem read_label (h : Recorded d C) (hw : Written d C X w) (e : X.Wire) :
    (graph (graphInput G,d) w.1).ends (label h hw e) = serial X e :=
  List.getElem_idxOf _

theorem label_bijective (h : Recorded d C) (hw : Written d C X w) :
    Function.Bijective (label h hw) := by
  constructor
  · intro i j he
    apply serial_inj X
    rw [← read_label h hw i,← read_label h hw j,he]
  intro k
  let H := graph (graphInput G,d) w.1
  have hn : H.edges.Nodup := (nodup_edgesOfInput _).filter _
  obtain ⟨i,hi⟩ := (mem_edges h hw).mp (H.edges.get_mem k)
  refine ⟨i,hn.get_inj_iff.mp ?_⟩
  exact (read_label h hw i).trans hi

def encoding (h : Recorded d C) (hw : Written d C X w) :
    Outer.Encoding (first X) (second X) (graph (graphInput G,d) w.1) where
  name := ⟨Fin.val,Fin.val_injective⟩
  idx := Equiv.ofBijective (label h hw) (label_bijective h hw)
  nodup := List.nodup_range
  vertices := by
    intro i
    change i ∈ List.range (order d) ↔ ∃ v : Fin n, v.val = i
    rw [List.mem_range,order_eq h]
    exact ⟨fun hi => ⟨⟨_,hi⟩,rfl⟩,by rintro ⟨v,rfl⟩;exact v.isLt⟩
  ends := fun e => (read_label h hw e).trans (ends X e)

end
end Poly.Layout.Physical
