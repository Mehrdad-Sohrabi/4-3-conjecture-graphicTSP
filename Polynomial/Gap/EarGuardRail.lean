import Gap.EarGuardTree

/-! # Preferred physical labels on the prescribed forest -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool} {A : V → Prop}

structure Rail (L : Ends V E) (F : SimpleGraph V) where
  label : V → V → Option E
  symm : ∀ i j, label i j = label j i
  joins : ∀ i j, F.Adj i j → ∃ e, label i j = some e ∧ L.joins e i j

variable (Z : Rail L F)

def point (L : Ends V E) (K D : Finset V) (side : E → Bool)
    (d : Live L K D) (v : V) : Pt D :=
  move none (raiseSide L K D side) d (view D v)

lemma point_out (d : Live L K D) {v : V} (hv : v ∉ D) :
    point L K D side d v = if side d.val then rightRoot D else leftRoot D := by
  simp [point,move,view_none.mpr hv,raiseSide,leftRoot,rightRoot]

lemma carry (h : D ⊆ K) (side : E → Bool) (i : ↥D) (j : V) (hj : j ∈ D ∨ j ∉ K)
    (he : F.Adj i.val j) :
    ∃ d : Live L K D, Z.label i.val j = some d.val ∧ L.joins d.val i.val j ∧
      (pair L K D side).joins (some d) (node i) (point L K D side d j) := by
  obtain ⟨e,he,hj'⟩ := Z.joins _ _ he
  obtain ⟨d,rfl,hd⟩ := to_core hj' i.property (h i.property) hj
  refine ⟨d,he,hj',?_⟩
  rcases hd with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl ⟨by simp [pair,split,h₁,move,node],by simp [pair,split,h₂,point]⟩
  exact .inr ⟨by simp [pair,split,h₁,point],by simp [pair,split,h₂,move,node]⟩

structure Loaded (P : Plan L K D side A F r) : Prop where
  holds : ∀ i : ↥D, ∀ j, j ∈ D ∨ j ∉ K → F.Adj i.val j →
    ∃ (d : Live L K D) (w : Pt D), Z.label i.val j = some d.val ∧ L.joins d.val i.val j ∧
    (pair L K D side).joins (some d) (node i) w ∧
    fold r w = j ∧ P.B.Kept (need A) w ∧ (P.B.parent (node i) = w ∨ P.B.parent w = node i)

def pick (Z : Rail L F) (r : V) (side : E → Bool) (x : Pt D) : Pt D :=
  if (Z.label (fold r x) r).any side then rightRoot D else leftRoot D

variable [Fintype V]
theorem load (hd : Block L K D f) (hk : Cohesive (graph L) K) (hl : ∀ e, L.a e ≠ L.b e)
    (hs : Request L K side) (hr : SingleRoot F K r) (hf : F ≤ graph L) (ha : Forest.Acyclic F)
    (hm : ∀ i j, F.Adj i j → A i) (z : ↥D) (hz : A z.val) :
    ∃ P : Plan L K D side A F r, Loaded Z P := by
  have hc := split_preserves (hd.nonseparable hk hl hs) (hd.proper hs)
  let J := graph (pair L K D side)
  have hrd : r ∉ D := fun h => hr.1 (hd.sub h)
  have hab : (rods F r J (pick Z r side)).Adj (leftRoot D) (rightRoot D) :=
    ⟨⟨by simp [leftRoot,rightRoot],none,.inl ⟨rfl,rfl⟩⟩,.inl rfl⟩
  obtain ⟨B,u,hu,hup,huz,hadj,hF⟩ :=
    rooted_pair (F:=rods F r J (pick Z r side)) (z:=node z) hc.1.connected
      (fun _ _ h => h.1) (acyclic ha hrd J _) hab
  have held (i : ↥D) (j : V) (hj : j ∈ D ∨ j ∉ K) (he : F.Adj i.val j) :
      ∃ (d : Live L K D) (w : Pt D), Z.label i.val j = some d.val ∧ L.joins d.val i.val j ∧
      (pair L K D side).joins (some d) (node i) w ∧
      fold r w = j ∧ B.Kept (need A) w ∧ (B.parent (node i) = w ∨ B.parent w = node i) := by
    obtain ⟨d,hz',hj',hjw⟩ := carry Z hd.sub side i j hj he
    let w := point L K D side d j
    have hne : fold r (node i) ≠ r := ne_of_mem_of_not_mem i.property hrd
    have hww : w.getD none = view D j := movement _ _ _
    have hwr (hh : j ∉ D) : j = r :=
      hr.2 _ (hd.sub i.property) _ (hj.resolve_left hh) he
    have hw : fold r w = j := by
      rw [fold,hww]
      by_cases hi : j ∈ D
      · rw [view_mem hi];rfl
      rw [view_none.mpr hi]
      exact (hwr hi).symm
    have h₀ : (rods F r J (pick Z r side)).Adj (node i) w := by
      have hh : node i ≠ w := fun h => he.ne ((congrArg (fold r) h).trans hw)
      refine ⟨⟨hh,_,hjw⟩,.inr ⟨by rw [hw];exact he,fun h => (hne h).elim,fun h => ?_⟩⟩
      have hjr := hw.symm.trans h
      rw [pick,show fold r (node i) = i.val from rfl,← hjr,hz',show w = _ from
        point_out (side:=side) d (fun hi => hrd (hjr ▸ hi))]
      rfl
    refine ⟨d,w,hz',hj',hjw,hw,?_,hF _ _ h₀⟩
    rcases hj with hj|hj
    · exact B.keep _ _ ⟨⟨j,hj⟩,eq_node hrd hw,hm _ _ he.symm⟩
    have h' : w = B.root ∨ w = u := by
      have := fold_root hrd (hw.trans (hr.2 _ (hd.sub i.property) _ hj he))
      grind
    rcases h' with h|h
    · exact .inl h
    exact .inr ⟨node z,⟨z,rfl,hz⟩,h.symm ▸ huz⟩
  refine ⟨⟨B,u,hu,hup,⟨z,hz,huz⟩,hadj,?_⟩,⟨held⟩⟩
  intro i hn j he
  obtain ⟨_,w,_,_,_,hh⟩ := held i j (exposed hd.toCollapse hr.1 i hn j (hf he)) he
  exact ⟨w,hh⟩

end Gap.Ear.Layer
