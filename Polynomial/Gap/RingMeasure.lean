import Gap.RingLedger
import Gap.AccountsRimCut

/-! # Counting the directed cut of the induced simple graph via physical labels -/
namespace Gap.Ear.Wiring
attribute [local instance 2500] SetLike.instFintype
open Finset Labelled Missing Accounts Contraction
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : Wiring C.packing G) (k : C.Piece)

open Slots Shore
variable {Z : Finset V}

lemma cut_measure (hz : Z ⊆ fiber k) (U : Finset ↥Z) :
    d (Blocks.part C.packing Z) U =
      (crosses (H.a) (H.b) Z (U.image Subtype.val)).card := by
  let F := ((U ×ˢ Uᶜ).filter fun p => C.packing.Adj p.1.val p.2.val)
  have hF : d (Blocks.part C.packing Z) U = F.card := by
    rw [d,cut]
    unfold F
    rw [card_filter,sum_product]
    rfl
  rw [hF]
  symm
  let T := U.image Subtype.val
  let J := crosses (H.a) (H.b) Z T
  have hm (x : ↥Z) : x.val ∈ T ↔ x ∈ U := by simp [T]
  let A := H.a
  let B := H.b
  have lift (e) (he : e ∈ J) : ∃ p ∈ F, (A e = p.1.val ∧ B e = p.2.val) ∨
      (B e = p.1.val ∧ A e = p.2.val) := by
    obtain ⟨_,ha,hb,he'⟩ := mem_filter.mp he
    have hg := (H.interior k (e:=e) (hz ha) (hz hb)).1
    let i : ↥Z := ⟨A e,ha⟩
    let j : ↥Z := ⟨B e,hb⟩
    by_cases hi : i ∈ U
    · have hj := mt (hm j).mpr (he'.mp ((hm i).mpr hi))
      exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_compl.mpr hj⟩,hg⟩,.inl ⟨rfl,rfl⟩⟩
    have hj := (hm j).mp (not_not.mp (mt he'.mpr (mt (hm i).mp hi)))
    exact ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,mem_compl.mpr hi⟩,hg.symm⟩,.inr ⟨rfl,rfl⟩⟩
  choose p hp hpos using lift
  apply card_bij p hp
  · intro e he f hf h
    have hx := hpos e he
    rw [h] at hx
    have hy := hpos f hf
    apply H.unique_inner k (hz (mem_filter.mp he).2.1) (hz (mem_filter.mp he).2.2.1)
      (hz (mem_filter.mp hf).2.1) (hz (mem_filter.mp hf).2.2.1)
    change (A e = A f ∧ B e = B f) ∨ (A e = B f ∧ B e = A f)
    grind
  rintro ⟨i,j⟩ hij
  obtain ⟨hij,hg⟩ := mem_filter.mp hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have hi' := (hm i).mpr hi
  have hj' := mt (hm j).mp (mem_compl.mp hj)
  obtain ⟨e,he⟩ := H.kept (internal.mpr
    ⟨(show C.packing.Adj i.val j.val from hg),
      (mem_fiber.mp (hz i.property)).trans (mem_fiber.mp (hz j.property)).symm⟩)
  change (A e = i.val ∧ B e = j.val) ∨ (A e = j.val ∧ B e = i.val) at he
  have he' : e ∈ J := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change A e ∈ Z ∧ B e ∈ Z ∧ (A e ∈ T ↔ B e ∉ T)
    have := i.property
    have := j.property
    grind
  refine ⟨e,he',?_⟩
  have hx := hpos e he'
  have hy := (hm (p e he').1).mpr (mem_product.mp (mem_filter.mp (hp e he')).1).1
  exact Prod.ext (Subtype.ext (by grind)) (Subtype.ext (by grind))

lemma vertex_measure (hz : Z ⊆ fiber k) (x : ↥Z) :
    (neigh (Blocks.part C.packing Z) x).card =
      (Missing.inner (H.a) (H.b) Z x.val).card := by
  have hh := H.cut_measure k hz {x}
  rw [image_singleton,singleton_cross (fun e => (H.physical e).ne)] at hh
  rw [← hh,d,cut,sum_singleton,neigh,card_filter]
  rw [← sum_add_sum_compl {x} (fun y => if (Blocks.part C.packing Z).Adj x y then 1 else (0:ℕ))]
  simp [Shore.m]

end
end Gap.Ear.Wiring
