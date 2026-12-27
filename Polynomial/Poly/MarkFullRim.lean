import Poly.MarkStates
import Poly.WeaveFull
import Poly.UnlockPortal

/-! # Closed states in degree-two packing members -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section

open Poly.Weave Poly.Block Poly.Unlock Poly.Unlock.Register Gap.Slots

theorem ordinary_degree (ho : C.Ordinary k) (v : ↥(fiber k)) :
    (neigh (inside k) v).card = 2 := by
  have hq : C.owner v.val = k := mem_fiber.mp v.property
  have hn : ¬Contraction.Plain (C.owner v.val) := hq.symm ▸ not_plain ho
  have hne : ¬C.Corner v.val := fun hh =>
    C.cycle_avoids_ring ho.1 v.property ⟨_,rfl,hh⟩
  rw [member_degree,(C.noncorner hn hne).2,(C.noncorner hn hne).1]

theorem closed_rim (ho : C.Ordinary k) :
    Tour (inside k) (Shore.m (inside k)) ∧
      Gap.length (Shore.m (inside k)) = (fiber k).card := by
  have hd (v : ↥(fiber k)) : Gap.deg (Shore.m (inside k)) v = 2 := by
    rw [←ordinary_degree ho v,Gap.deg,neigh,card_filter]
    exact sum_congr rfl fun i _ => by simp [Shore.m]
  refine ⟨⟨fun i j => by simp [Shore.m,(inside k).adj_comm i j],
    fun i j h => by simp [Shore.m,h],fun i => by rw [hd]; decide,?_⟩,?_⟩
  · intro s hs hn
    obtain ⟨x,hx⟩ := hs
    obtain ⟨y,hy⟩ : ∃ y, y ∉ s := by
      by_contra! h
      exact hn (eq_univ_of_forall h)
    have hc := (member_twoConnected C.subcubic k).connected (by
      rw [Fintype.card_coe]; have := C.ordinary_size ho; omega) x y
    obtain ⟨i,hi,j,hj,he⟩ : ∃ i ∈ s, ∃ j ∉ s, (inside k).Adj i j := by
      by_contra! h
      apply hy
      clear hy
      rw [SimpleGraph.reachable_iff_reflTransGen] at hc
      induction hc with
      | refl => exact hx
      | tail _ he ih => exact by_contra fun h' => h _ ih _ h' he
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,hi,sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨j,mem_compl.mpr hj,by simp [Shore.m,he]⟩⟩
  simp [Gap.length,hd]
  <;> ring

end

open Poly.Weave Poly.Block Poly.Unlock Poly.Unlock.Register

def solid (A : Rows) : Rows :=
  (List.range A.length).map fun i =>
    (List.range A.length).map fun j => if (row A i).contains j then 1 else 0

def withRim (p : Rows × Station) : Station :=
  register p.2 (solid (question p).1,[])

theorem solid_time : ComputableInPolyTime solid ER ER := by
  unfold solid
  fun_prop

theorem withRim_time :
    ComputableInPolyTime withRim (encPair ER Weave.ES) Weave.ES :=
  register_time.comp ((snd _ _).prod ((solid_time.comp question_time.fst').prod (const [])))

variable {A : Rows} {u : Station}
theorem solid_read {V : Type} (e : Fin n ≃ V) {L : SimpleGraph V} (h : Codes A (L.comap e)) :
    back e (solid A) = Shore.m L := by
  funext i j
  have hm := h.2 (e.symm i) (e.symm j)
  simp only [SimpleGraph.comap_adj,Equiv.apply_symm_apply] at hm
  simp [back,tourMatrix,matrixEntry,solid,h.1,List.contains_iff_mem,hm,Shore.m]

theorem withRim_read (z : Inside M (fiber k) u.1.1)
    (hf : Full z C.packing) (hp : Codes A C.packing) (ho : C.Ordinary k) :
    ∃ w ∈ tables (withRim (A,u)), Saves n u.1.1 w (Shore.m (inside k)) := by
  let B := solid (question (A,u)).1
  have he : back (numbering z) B = Shore.m (inside k) :=
    solid_read _ ((locate_station z).codes
      (show Codes A (C.packing.comap (Equiv.refl (Fin n))) from hp))
  have ht : Tour (inside k) (back (numbering z) B) := by rw [he];exact (closed_rim ho).1
  refine ⟨encodeRow u.1.1 B,?_,?_⟩
  · simp [tables,withRim,register,B]
  rw [←he]
  exact restored z hf ht.symm ht.supp

end Poly.Layout.Mandate
