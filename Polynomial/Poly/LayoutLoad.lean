import Poly.LayoutTwin
import Poly.LayoutRods

/-! # From the deterministic directed tree to a loaded trunk plan -/
namespace Poly.Layout
open Gap Gap.Ear Gap.Ear.Layer Gap.Links Gap.Separation Finset
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool} {A : V → Prop}
  {I : Pt D → ℕ} {p : Growth.Data}

theorem load (Z : Rail L F) (hd : Block L K D f)
    (hr : SingleRoot F K r) (hf : F ≤ graph L)
    (hm : ∀ i ∈ D, ∀ j ∈ D, F.Adj i j → A i) (z : ↥D) (hz : A z.val)
    (h : Growth.Fits I (graph (pair L K D side))
      (Ear.Layer.rods F r (graph (pair L K D side)) (Ear.Layer.pick Z r side)) (leftRoot D) p)
    (hb : ∀ i, I i < p.1.1.length) :
    ∃ P : Ear.Layer.Plan L K D side A F r, Loaded Z P ∧
      TreeRead I (directed (Growth.sweep p) (I (rightRoot D)) (I (node z))) P.B := by
  let J := graph (pair L K D side)
  have hrd : r ∉ D := fun h => hr.1 (hd.sub h)
  have hab : (Ear.Layer.rods F r J (Ear.Layer.pick Z r side)).Adj (leftRoot D) (rightRoot D) :=
    ⟨⟨by simp [leftRoot,rightRoot],none,.inl ⟨rfl,rfl⟩⟩,.inl rfl⟩
  obtain ⟨B,u,ht,hu,hup,huz,hadj,hF⟩ := h.direct hb hab (node z)
  have held (i : ↥D) (j : V) (hj : j ∈ D ∨ j ∉ K) (he : F.Adj i.val j) :
      ∃ (d : Live L K D) (w : Pt D), Z.label i.val j = some d.val ∧ L.joins d.val i.val j ∧
      (pair L K D side).joins (some d) (node i) w ∧
      Ear.Layer.fold r w = j ∧ B.Kept (need A) w ∧ (B.parent (node i) = w ∨ B.parent w = node i) := by
    obtain ⟨d,hz',hj',hjw⟩ := carry Z hd.sub side i j hj he
    let w := Ear.Layer.point L K D side d j
    have hne : Ear.Layer.fold r (node i) ≠ r := ne_of_mem_of_not_mem i.property hrd
    have hww : w.getD none = view D j := movement _ _ _
    have hwr (hh : j ∉ D) : j = r :=
      hr.2 _ (hd.sub i.property) _ (hj.resolve_left hh) he
    have hw : Ear.Layer.fold r w = j := by
      rw [Ear.Layer.fold,hww]
      by_cases hi : j ∈ D
      · rw [view_mem hi];rfl
      rw [view_none.mpr hi]
      exact (hwr hi).symm
    have h₀ : (Ear.Layer.rods F r J (Ear.Layer.pick Z r side)).Adj (node i) w := by
      have hh : node i ≠ w := fun h => he.ne ((congrArg (Ear.Layer.fold r) h).trans hw)
      refine ⟨⟨hh,_,hjw⟩,.inr ⟨by rw [hw];exact he,fun h => (hne h).elim,fun h => ?_⟩⟩
      have hjr := hw.symm.trans h
      rw [Ear.Layer.pick,show Ear.Layer.fold r (node i) = i.val from rfl,← hjr,hz',show w = _ from
        point_out (side:=side) d (fun hi => hrd (hjr ▸ hi))]
      rfl
    refine ⟨d,w,hz',hj',hjw,hw,?_,hF _ _ h₀⟩
    rcases hj with hj|hj
    · exact B.keep _ _ ⟨⟨j,hj⟩,eq_node hrd hw,hm _ hj _ i.property he.symm⟩
    have h' : w = B.root ∨ w = u := by
      have := fold_root hrd (hw.trans (hr.2 _ (hd.sub i.property) _ hj he))
      grind
    rcases h' with h|h
    · exact .inl h
    exact .inr ⟨node z,⟨z,rfl,hz⟩,h.symm ▸ huz⟩
  refine ⟨⟨B,u,hu,hup,⟨z,hz,huz⟩,hadj,?_⟩,⟨held⟩,ht⟩
  intro i hn j he
  obtain ⟨_,w,_,_,_,hh⟩ := held i j (exposed hd.toCollapse hr.1 i hn j (hf he)) he
  exact ⟨w,hh⟩

end Poly.Layout
