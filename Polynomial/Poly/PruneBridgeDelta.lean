import Poly.PruneBridgeLift

/-! # Counting each surviving crossing once in both encodings -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Poly.Weave
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

private theorem represented {S : Finset (Fin n)} {J : MGraph} {H : SimpleGraph ↥S}
    (z : Inside G S J) (hn : J.edges.Nodup) (hl : ∀ e, (J.ends e).1 < (J.ends e).2)
    (hj : ∀ x y : ↥S, H.Adj x y ↔
      (x.val.val,y.val.val) ∈ J.edges ∨ (y.val.val,x.val.val) ∈ J.edges)
    {U : Finset ℕ} {A : Finset ↥S} (ha : ∀ x : ↥S, x ∈ A ↔ x.val.val ∈ U) :
    (Cut.delta J U).card = Shore.d H A := by
  let a : J.Edge → ↥S := fun e => ⟨z.a e,z.mem_a e⟩
  let b : J.Edge → ↥S := fun e => ⟨z.b e,z.mem_b e⟩
  let F := fun e => if a e ∈ A then (a e,b e) else (b e,a e)
  let T := (A ×ˢ Aᶜ).filter fun p => H.Adj p.1 p.2
  have he : T.card = Shore.d H A := by
    rw [Shore.d,Gap.cut]
    unfold T
    rw [card_filter,sum_product]
    rfl
  have hh (e) : H.Adj (a e) (b e) := (hj _ _).mpr (.inl (J.edges.get_mem e))
  rw [← he]
  refine card_bij (fun e _ => F e) ?_ ?_ ?_
  · intro e he
    have hu : ¬(a e ∈ A ↔ b e ∈ A) := by rw [ha,ha];exact (Cut.boundary e).mp he
    by_cases hx : a e ∈ A
    · have hy : b e ∉ A := by tauto
      simp [F,T,hx,hy,hh]
    have hy : b e ∈ A := by tauto
    simp [F,T,hx,hy,(hh e).symm]
  · intro e _ j _ hij
    change F e = F j at hij
    have hx : (a e).val.val < (b e).val.val := hl e
    have hy : (a j).val.val < (b j).val.val := hl j
    have hxy : a e = a j ∧ b e = b j := by
      unfold F at hij
      split_ifs at hij <;> simp only [Prod.mk.injEq] at hij <;> grind
    exact hn.get_inj_iff.mp (Prod.ext
      (congrArg (fun v : ↥S => v.val.val) hxy.1) (congrArg (fun v : ↥S => v.val.val) hxy.2))
  rintro ⟨x,y⟩ ht
  obtain ⟨hp,hxy⟩ := mem_filter.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hy' := mem_compl.mp hy
  have hex (u v : ↥S) (hm : (u.val.val,v.val.val) ∈ J.edges) :
      ∃ e, a e = u ∧ b e = v := by
    obtain ⟨e,he⟩ := List.mem_iff_get.mp hm
    exact ⟨e,Subtype.ext (Fin.ext (congrArg Prod.fst he)),Subtype.ext (Fin.ext (congrArg Prod.snd he))⟩
  rcases (hj _ _).mp hxy with hm|hm
  · obtain ⟨e,rfl,rfl⟩ := hex _ _ hm
    exact ⟨e,(Cut.boundary _).mpr (fun hh => hy' ((ha _).mpr (hh.mp ((ha _).mp hx)))),ite_eq_left hx⟩
  obtain ⟨e,rfl,rfl⟩ := hex _ _ hm
  exact ⟨e,(Cut.boundary _).mpr (fun hh => hy' ((ha _).mpr (hh.mpr ((ha _).mp hx)))),ite_eq_right hy'⟩

theorem sub_delta (h : Recorded d C) (k : C.Piece) (s : Trio)
    {U : Finset ℕ} {A : Finset ↥(fiber k)} (ha : ∀ x : ↥(fiber k), x ∈ A ↔ x.val.val ∈ U) :
    (Cut.delta (cut3 (room (graphInput G,d) (name d C k)) s) U).card = Shore.d (subGraph d C k s) A := by
  refine represented (sub_inside h k s) (((nodup_edgesOfInput _).filter _).filter _) ?_ (sub_adj h k s) ha
  intro e
  let H := cut3 (room (graphInput G,d) (name d C k)) s
  let z := sub_inside h k s
  exact (in_room h k (z.a e) (z.b e)).mp (List.mem_filter.mp (H.edges.get_mem e)).1 |>.1

end Poly.Layout.Physical.Remote
