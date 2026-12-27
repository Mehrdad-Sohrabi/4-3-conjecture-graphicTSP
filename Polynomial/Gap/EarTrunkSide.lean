import Gap.EarGuardCorner

/-! # Only keep prescribed edges on the side facing the root in this block.
A branch attached at a member in a different block is handled on its own turn. -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {M : SimpleGraph V} {f : V → V} {Z : Rail L M} {o : V}

def faces (L : Ends V E) (o i y : V) :=
  ∀ c : V → Prop, (∀ a b, a ≠ i → b ≠ i → (graph L).Adj a b → (c a ↔ c b)) → (c y ↔ c o)

def retain (L : Ends V E) (M : SimpleGraph V) (A : V → Prop) (o i : V) :=
  A i ∨ ∃ j, M.Adj i j ∧ faces L o i j

variable (hk : Private (graph L) Tᶜ K) (h : Block L K D f)
  (hp : Prior L T univ) (ho : o ∉ T)

include hk h ho in
omit [Fintype E] in
lemma faces_in (i : ↥D) (j : V) (he : (graph L).Adj i.val j)
    (hj : faces L o i.val j) : j ∈ D ∨ j ∉ K := by
  by_contra! he'
  let c (a) := a ∈ K ∧ a ∉ D ∧ f a = i.val
  have hc (a b) (hb : b ≠ i.val) (ha : (graph L).Adj a b) (hx : c a) : c b := by
    obtain ⟨ha',hD,hf⟩ := hx
    have hb' : b ∈ K := by_contra fun hh => hD (h.exterior _ ha' _ hh ha)
    have heq : f b = i.val := (show f a = f b by
      by_contra hh
      exact hD (h.common _ ha' _ hb' ha hh)).symm.trans hf
    exact ⟨hb',fun h₁ => hb ((h.fixes _ h₁).symm.trans heq),heq⟩
  have hj' : c j := by
    refine ⟨he'.2,he'.1,?_⟩
    exact (show f j = f i.val by
      by_contra hh
      exact he'.1 (h.common _ he'.2 _ (h.sub i.property) he.symm hh)).trans (h.fixes _ i.property)
  exact ho (hk.sub_compl ((hj c fun a b ha hb h => ⟨hc _ _ hb h,hc _ _ ha h.symm⟩).mp hj').1)

include hk h hp ho in
lemma faces_out (i : ↥D) (j : V) (he : (graph L).Adj i.val j)
    (hj : j ∈ D ∨ j ∉ K) : faces L o i.val j := by
  intro c hc
  have h₀ := hp i.val (hk.sub_compl (h.sub i.property)) c
    (fun e _ ha hb => by
      by_cases he : L.a e = L.b e
      · rw [Same,he]
      exact hc _ _ ha hb ⟨he,e,.inl ⟨rfl,rfl⟩⟩)
  have hout (a b) (ha : a ∈ D) (hb : b ∉ K) (he : (graph L).Adj a b) : c b ↔ c o :=
    h₀ _ (mem_compl.mp ((hk.closed _ (h.sub ha) _ he).resolve_right hb)) _ ho
  rcases hj with hj|hj
  · by_contra hh
    let S := D.filter fun x => x ≠ i.val ∧ ¬ (c x ↔ c o)
    obtain ⟨x,hx,y,hy,hy',hy'',hxy⟩ := h.escape i.val i.property S (filter_subset _ _)
      ⟨j,mem_filter.mpr ⟨hj,he.ne.symm,hh⟩⟩ (by simp [S])
    obtain ⟨hx,hx',hx''⟩ := mem_filter.mp hx
    have hyy : ¬(c y ↔ c o) := fun h => hx'' ((hc x y hx' hy' hxy).trans h)
    exact hyy (hout _ _ hx (hy''.resolve_left (fun h => hy (mem_filter.mpr ⟨h,hy',hyy⟩))) hxy)
  exact hout _ _ i.property hj he

end Gap.Ear.Layer
