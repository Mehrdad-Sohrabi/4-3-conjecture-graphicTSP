import Poly.WeaveExposure
import Poly.WeaveAutomatic

namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling.Physical Gap.Labelled
variable {H : MGraph} {x : List ℕ} {σ : Type} {T : σ → ℕ → ℕ} {w : Witness σ}
variable {u : Station}

structure Permitted (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (base : Fin n)
    (h : Fin n → ℕ) (p : Common) (u : Station) : Prop where
  room : Inside G S u.1.1
  root : p.1 = base.val
  crossing : ∀ e ∈ p.2.2, e.1 ∈ u.1.1.verts → e.2 ∉ u.1.1.verts
  descends : Exits G S h (outgoing p u.1.1.verts)
  reserve : base ∈ S ∨ Exits G S h [u.2.1]

namespace Permitted
variable (z : Permitted G S base h p u)
include z

theorem paid : Exits G S h (pay p u) ∧ (base ∈ S ∨ pay p u ≠ []) := by
  unfold pay
  dsimp only
  split
  · rename_i he
    have hi := (Bool.and_eq_true _ _).mp he
    have ho : base ∉ S := by
      rw [← z.room.sites,mem_elems,← z.root]
      simpa using hi.2
    have hx := z.reserve.resolve_left ho
    exact ⟨fun e he => hx e (by simpa using he),.inr (by simp)⟩
  rename_i he
  refine ⟨z.descends,or_iff_not_imp_left.mpr ?_⟩
  intro hb hnil
  rw [← z.room.sites,mem_elems,← z.root] at hb
  simp [hnil,hb] at he

theorem parity (i : Fin n) (b : ℕ)
    (hi : i ∈ S → Even (b + exitsAt p.2.2 i.val)) :
    Even ((if i ∈ S then b else 0) + exitsAt (pay p u) i.val +
      load n p u.1.1.verts i) := by
  have he := exposure p.2.2 i.val u.1.1.verts z.crossing
  change exitsAt (outgoing p u.1.1.verts) i.val + load n p u.1.1.verts i = _ at he
  have heq : i.val ∈ u.1.1.verts ↔ i ∈ S := by rw [← z.room.sites,mem_elems]
  simp only [heq] at he
  have h₀ : Even ((if i ∈ S then b else 0) + exitsAt (outgoing p u.1.1.verts) i.val +
      load n p u.1.1.verts i) := by
    rw [add_assoc,he]
    split
    · exact hi (by assumption)
    simp
  unfold pay
  dsimp only
  by_cases hx : ((outgoing p u.1.1.verts).isEmpty && !u.1.1.verts.contains p.1) = true
  · rw [ite_eq_left hx]
    have hd := List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp hx).1
    rw [hd] at h₀
    simp only [exitsAt,List.map_nil,List.sum_nil,add_zero,List.map_cons,List.sum_cons] at h₀ ⊢
    rw [add_right_comm]
    exact h₀.add ⟨_,rfl⟩
  rwa [ite_eq_right hx]

theorem terminal (hw : Accept u.1.1 T w) (hm : w.2 ∈ tables u)
    (hp : ∀ i ∈ S, Even (T w.1 i.val + exitsAt p.2.2 i.val)) :
    Eligible G base h p S (offer n p u) (3 * ((w.2.sum : ℝ) + (pay p u).length)) := by
  obtain ⟨hd,hr⟩ := z.paid
  refine ⟨extend n u.1.1 w.2 (pay p u),List.mem_map.mpr ⟨w.2,hm,rfl⟩,
    augmented z.room hw hd hr (fun i => z.parity _ _ (hp i)),?_⟩
  rw [extension_price z.room hw hd]

end Permitted
end Poly.Weave
