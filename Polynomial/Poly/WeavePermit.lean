import Poly.WeavePay

namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Gap.Ear Gap.Contraction Gap.Labelled
variable {M : SimpleGraph (Fin n)} {X : Wiring M G} {k : Member M}
  {D : ↥X.labels → Bool} {B : X.Wire → Bool}
variable {u : Station}

theorem Tracks.witness {d : Border} (hx : Tracks X D d) {e : ℕ × ℕ} (he : e ∈ d) :
    ∃ a : ↥X.labels, D a = true ∧ ((X.start a).val,(X.stop a).val) = e := by
  have hp : 0 < (d.filter (· == e)).length :=
    List.length_pos_iff_exists_mem.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp⟩⟩
  rw [hx.2] at hp
  by_contra hn
  apply hp.ne'
  apply sum_eq_zero
  intro a _
  refine ite_eq_right fun ha => hn ⟨a,?_⟩
  simpa only [Bool.and_eq_true,beq_iff_eq] using ha

theorem permit (hx : Tracks X D p.2.2) (hb : p.1 = base.val)
    (z : Inside G (fiber k) u.1.1) (hd : X.Down k)
    (hr : base ∈ fiber k ∨ ∃ a : ↥X.labels, X.start a ∈ fiber k ∧
      u.2.1 = ((X.start a).val,(X.stop a).val)) :
    Permitted G (fiber k) base X.level p u := by
  have hs (i : Fin n) : i.val ∈ u.1.1.verts ↔ i ∈ fiber k := by
    rw [← z.sites,mem_elems]
  have hn (a : ↥X.labels) (ha : X.start a ∈ fiber k) : X.stop a ∉ fiber k :=
    fun h => X.unequal a ((mem_fiber.mp ha).trans (mem_fiber.mp h).symm)
  have hh (a : ↥X.labels) (ha : X.start a ∈ fiber k) :
      ∃ i ∈ fiber k, ∃ j ∉ fiber k, ((X.start a).val,(X.stop a).val) = (i.val,j.val) ∧
        G.Adj i j ∧ X.level j < X.level i :=
    ⟨_,ha,_,hn a ha,rfl,X.physical (.inr a),hd (.inr a) ha (hn a ha)⟩
  refine ⟨z,hb,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := hx.witness he
    exact fun h => mt (hs _).mp (hn _ ((hs _).mp h))
  · intro e he
    obtain ⟨he,hf⟩ := List.mem_filter.mp he
    obtain ⟨a,_,rfl⟩ := hx.witness he
    exact hh a ((hs _).mp (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hf).1))
  rcases hr with hr|⟨a,ha,he⟩
  · exact .inl hr
  right
  intro e hm
  rw [List.mem_singleton.mp hm,he]
  exact hh a ha

theorem fit (z : Inside G (fiber k) u.1.1) (X : Wiring M G)
    (hb : p.1 = base.val) (hr : ∀ i : Fin n, p.2.1.getD i.val 0 = X.level i) :
    Fits G base X.level p (fiber k) (offer n p u).1 :=
  ⟨⟨z.wf.1,z.bound⟩,z.sites,hb,hr,fun _ hi _ hj => X.level_eq k hi hj⟩

end Poly.Weave
