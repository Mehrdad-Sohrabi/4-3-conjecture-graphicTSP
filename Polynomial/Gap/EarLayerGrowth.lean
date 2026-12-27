import Gap.EarLayerTree

/-! # The pruned tree inside a core, retaining matching incidences -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}

abbrev pair (L : Ends V E) (K D : Finset V) (side : E → Bool) :=
  split (core L K D) none (raiseSide L K D side)

def need (A : V → Prop) (p : Pt D) : Prop := ∃ i : ↥D, p = node i ∧ A i.val

omit [Fintype V] in
lemma movement (s : E → Bool) (e : Live L K D) (v : V) :
    (move none (raiseSide L K D s) e (view D v)).getD none = view D v :=
  project_move _ _ _ _

omit [Fintype V] in
lemma lift (hd : Collapse L K D f) (s : E → Bool) (i : ↥D) (j : V)
    (hj : j ∈ D ∨ j ∉ K) (he : (graph L).Adj i.val j) :
    ∃ w, (graph (pair L K D s)).Adj (node i) w ∧ w.getD none = view D j := by
  obtain ⟨hne,e,he⟩ := he
  obtain ⟨d,_,hd⟩ := to_core he i.property (hd.sub i.property) hj
  let w := move none (raiseSide L K D s) d (view D j)
  have hw : w.getD none = view D j := movement _ _ _
  have hne' : node i ≠ w := by
    intro hh
    rw [← hh] at hw
    exact hne (view_some.mp hw.symm).symm
  refine ⟨w,⟨hne',some d,?_⟩,hw⟩
  rcases hd with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl ⟨by simp [pair,split,h₁,move,node],by simp [pair,split,h₂,w]⟩
  exact .inr ⟨by simp [pair,split,h₁,w],by simp [pair,split,h₂,move,node]⟩

omit [Fintype V] in
lemma exposed (hd : Collapse L K D f) (hr : r ∉ K) (i : ↥D)
    (hn : Contraction.Noncut (graph L) i.val) (j : V) (he : (graph L).Adj i.val j) :
    j ∈ D ∨ j ∉ K := by
  by_contra! h
  let U := K.filter fun u => u ∉ D ∧ f u = i.val
  have hj : j ∈ U := by
    refine mem_filter.mpr ⟨h.2,h.1,?_⟩
    exact (show f j = f i.val by
      by_contra hh
      exact h.1 (hd.common _ h.2 _ (hd.sub i.property) he.symm hh)).trans (hd.fixes _ i.property)
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hn U (by simp [U,i.property]) ⟨j,hj⟩
    ⟨r,fun h => hr (mem_filter.mp h).1,(ne_of_mem_of_not_mem (hd.sub i.property) hr).symm⟩
  obtain ⟨hx,hx',hfx⟩ := mem_filter.mp hx
  have hyk : y ∈ K := by_contra fun hh => hx' (hd.exterior x hx y hh hxy)
  have hyf : f y = i.val := (show f x = f y by
    by_contra hh
    exact hx' (hd.common _ hx _ hyk hxy hh)).symm.trans hfx
  exact hy (mem_filter.mpr ⟨hyk,fun h => hne ((hd.fixes _ h).symm.trans hyf),hyf⟩)

variable {A : V → Prop}

structure Plan (L : Ends V E) (K D : Finset V) (side : E → Bool) (A : V → Prop)
    (F : SimpleGraph V) (r : V) where
  B : Links.Tree (Pt D)
  u : Pt D
  copies : (B.root = leftRoot D ∧ u = rightRoot D) ∨ (B.root = rightRoot D ∧ u = leftRoot D)
  parent : B.parent u = B.root
  below : ∃ z : ↥D, A z.val ∧ B.Below u (node z)
  adj : ∀ v, v ≠ B.root → (graph (pair L K D side)).Adj v (B.parent v)
  kept : ∀ i : ↥D, Contraction.Noncut (graph L) i.val → ∀ j, F.Adj i.val j →
    ∃ w, fold r w = j ∧ B.Kept (need A) w ∧ (B.parent (node i) = w ∨ B.parent w = node i)

theorem grow (hd : Block L K D f) (hk : Cohesive (graph L) K) (hl : ∀ e, L.a e ≠ L.b e)
    (hs : Request L K side) (hr : SingleRoot F K r) (hf : F ≤ graph L) (ha : Forest.Acyclic F)
    (hm : ∀ i j, F.Adj i j → A i) (z : ↥D) (hz : A z.val) :
    Nonempty (Plan L K D side A F r) := by
  have hc := split_preserves (hd.nonseparable hk hl hs) (hd.proper hs)
  let J := graph (pair L K D side)
  have hrd : r ∉ D := fun h => hr.1 (hd.sub h)
  have choice (x : Pt D) : ∃ y, (∃ t, J.Adj x t ∧ fold r t = r) →
      J.Adj x y ∧ fold r y = r := by
    by_cases h : ∃ t, J.Adj x t ∧ fold r t = r
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨x,fun hh => (h hh).elim⟩
  choose pick hp using choice
  have hab : (rods F r J pick).Adj (leftRoot D) (rightRoot D) :=
    ⟨⟨by simp [leftRoot,rightRoot],none,.inl ⟨rfl,rfl⟩⟩,.inl rfl⟩
  obtain ⟨B,u,hu,hup,huz,hadj,hF⟩ :=
    rooted_pair (F:=rods F r J pick) (z:=node z) hc.1.connected (fun _ _ h => h.1) (acyclic ha hrd J pick) hab
  refine ⟨B,u,hu,hup,⟨z,hz,huz⟩,hadj,?_⟩
  intro i hn j he
  have hne : fold r (node i) ≠ r := ne_of_mem_of_not_mem i.property hrd
  have hj := exposed hd.toCollapse hr.1 i hn j (hf he)
  obtain ⟨w,hw,hww⟩ := lift hd.toCollapse side i j hj (hf he)
  rcases hj with hj|hj
  · have hw' : fold r w = j := by rw [fold,hww,view_mem hj];rfl
    have h₀ : (rods F r J pick).Adj (node i) w := by
      refine ⟨hw,.inr ⟨by rw [hw'];exact he,fun h => (hne h).elim,fun h => ?_⟩⟩
      exact (hrd ((hw'.symm.trans h) ▸ hj)).elim
    exact ⟨w,hw',B.keep _ _ ⟨⟨j,hj⟩,eq_node hrd hw',hm _ _ he.symm⟩,hF _ _ h₀⟩
  have hjr := hr.2 _ (hd.sub i.property) _ hj he
  have hm : fold r w = r := by rw [fold,hww,view_none.mpr (mt (fun h => hd.sub h) hj)];rfl
  obtain ⟨hw,hp'⟩ := hp (node i) ⟨w,hw,hm⟩
  have h₀ : (rods F r J pick).Adj (node i) (pick (node i)) :=
    ⟨hw,.inr ⟨by rw [hp'.trans hjr.symm];exact he,fun h => (hne h).elim,fun _ => rfl⟩⟩
  refine ⟨_,hp'.trans hjr.symm,?_,hF _ _ h₀⟩
  have h' : pick (node i) = B.root ∨ pick (node i) = u := by
    have := fold_root hrd hp'
    grind
  rcases h' with h|h
  · exact .inl h
  exact .inr ⟨node z,⟨z,rfl,hz⟩,h.symm ▸ huz⟩

end Gap.Ear.Layer
