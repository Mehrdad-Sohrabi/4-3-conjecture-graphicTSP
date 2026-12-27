import Poly.MarkAugment
import Poly.DispatchEngine
import Mathlib.Data.Nat.Pairing

/-! # Port indices for the split tree

A doubled root can have children whose original contacts are at distinct
old members. The structural argument calls port functions even on such
nonincident labels. We therefore first use a total labelling by pairs,
and transfer the resulting receipt only on actual incident labels. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}

noncomputable section

def number (a : Pair) := Nat.pair a.1 a.2
def colour (a : Pair) : Option ℕ := if a = (0,0) then none else some (number a)

theorem colour_inj : Function.Injective colour := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  unfold colour number at he
  split_ifs at he <;> simp_all [Nat.pair_eq_pair]

def labelNum (d : Record) (C : Cover G) (i : C.Piece) (e : Edge C.packing G) :=
  number (stamp d (name d C i) (code e))

def numbering (d : Record) (C : Cover G) : Ear.Rims C.exterior :=
  fun i => ⟨univ.sup (labelNum d C i) + 4, by omega,
    fun e => ⟨labelNum d C i e,by
      have : labelNum d C i e ≤ univ.sup (labelNum d C i) := le_sup (mem_univ e)
      omega⟩,fun _ _ => True⟩

theorem nonzero (e : Edge C.packing G) :
    stamp d (name d C i) (code e) ≠ (0,0) := by
  have hc : code e ≠ (0,0) := by
    unfold code sorted
    split <;> intro he <;> obtain ⟨he₁,he₂⟩ := Prod.mk.inj he <;>
      exact e.property.1.ne (by apply Fin.ext; dsimp at *;omega)
  unfold stamp
  split
  · exact hc
  simp

theorem index_eq (e : Edge C.packing G) :
    colour (stamp d (name d C i) (code e)) = some (((numbering d C i).port e).val) :=
  ite_eq_right (nonzero _)

theorem actual (h : Recorded d C) {u v : Edge C.packing G}
    (hu : C.owner (C.contact j u) = j) (hv : C.owner (C.contact j v) = j) :
    (numbering d C j).port u = (numbering d C j).port v ↔
      (C.mixed j).port u = (C.mixed j).port v := by
  rw [←stamps h hu hv,←colour_inj.eq_iff,index_eq,index_eq]
  simp [Fin.val_inj]

theorem incident {u : Edge C.packing G} (hu : C.exterior.joins u i j) :
    C.owner (C.contact i u) = i := by
  change (C.owner u.val.1 = i ∧ C.owner u.val.2 = j) ∨
    (C.owner u.val.1 = j ∧ C.owner u.val.2 = i) at hu
  change C.owner (if C.owner u.val.1 = i then u.val.1 else u.val.2) = i
  split <;> tauto

theorem earnings {F : Finset (Edge C.packing G)} {g : C.Piece → ℕ} {e : Edge C.packing G}
    (h : Recorded d C) (hj : C.exterior.joins e i j)
    (he : Ear.Layer.Earned (numbering d C) F g i e) :
    Ear.Layer.Earned C.mixed F g i e := by
  have ht (u : ↥F) (v : C.Piece)
      (hu : Circle.Stem.Touch (Ear.startF C.exterior F) (Ear.stopF C.exterior F) i u v) :
      C.owner (C.contact i u.val) = i :=
    incident (j:=v) (by unfold Ends.joins; simp only [Circle.Stem.Touch,Ear.startF,Ear.stopF] at hu; tauto)
  rcases he with ⟨u,v,a,b,hu,hv,ha,hb,hh⟩ | ⟨u,hu,k,hk,hl,hp⟩
  · left
    refine ⟨u,v,a,b,?_,?_,ha,hb,hh⟩
    · exact decide_eq_true ((actual h (ht _ _ ha) (incident hj)).mp (of_decide_eq_true hu))
    exact decide_eq_false (mt (actual h (ht _ _ hb) (incident hj)).mpr (of_decide_eq_false hv))
  exact .inr ⟨u,hu,k,hk,hl,(actual h (incident hk) (incident hj)).mp hp⟩

theorem receipt {F : Finset (Edge C.packing G)} {g : C.Piece → ℕ}
    (h : Recorded d C) (he : Ear.Layer.Recorded C.rail (numbering d C) F g i j) :
    Ear.Layer.Recorded C.rail C.mixed F g i j := by
  obtain ⟨e,hm,hz,hi,hj⟩ := he
  have hh := (marked_rail hz).2
  exact ⟨e,hm,hz,earnings h hh hi,earnings h hh.symm hj⟩

theorem respects {K : Finset C.Piece} {side : Edge C.packing G → Bool}
    (h : Recorded d C) (ha : Ear.Attached C.exterior i K)
    (hr : Ear.Layer.Respects C.mixed K i side) :
    Ear.Layer.Respects (numbering d C) K i side := by
  intro e he f hf hg
  obtain ⟨_,_,hj⟩ := ha.contact he
  obtain ⟨_,_,hk⟩ := ha.contact hf
  exact hr _ he _ hf ((actual h (incident hj.symm) (incident hk.symm)).mp hg)

end
end Poly.Layout.Mark
