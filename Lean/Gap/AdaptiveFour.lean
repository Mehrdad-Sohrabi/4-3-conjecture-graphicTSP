import Gap.AdaptiveHost

/-!
# Section 9.1 on the original physical graph

The six paths of a subdivision of the complete graph on four vertices
give edge-disjoint routes between four branch vertices. The proof only
needs this weaker condition. It does not require that the routes have
disjoint interiors.
-/
noncomputable section
namespace Gap.Adaptive
open Finset Slots Shore
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {p x u v : V} {S : Finset V}

def FourRoutes (H : SimpleGraph V) : Prop :=
  ∃ (a : Fin 4 → V) (W : ∀ i j, H.Walk (a i) (a j)),
    Function.Injective a ∧ ∀ i j k l, i ≠ j → k ≠ l →
      ∀ e ∈ (W i j).edges, e ∈ (W k l).edges → s(i,j) = s(k,l)

namespace FourRoutes

omit [Fintype V] [DecidableEq V] in
lemma leave (W : H.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ d ∉ S, H.Adj a d ∧ s(a,d) ∈ W.edges := by
  induction W with
  | nil => exact (hv hu).elim
  | @cons i j k h W ih =>
    by_cases hj : j ∈ S
    · obtain ⟨a,ha,d,hd,had,he⟩ := ih hj hv
      exact ⟨a,ha,d,hd,had,by rw [SimpleGraph.Walk.edges_cons];exact List.mem_cons_of_mem _ he⟩
    exact ⟨i,hu,j,hj,h,by simp⟩

theorem protected_set (h : FourRoutes (G ⊔ SimpleGraph.edge p x)) :
    ∃ A, 3 ≤ A.card ∧ Protected G p x A := by
  obtain ⟨a,W,hinj,hdis⟩ := h
  refine ⟨univ.image a,by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin];decide,?_⟩
  intro S hsame u hu v hv hu' hv'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  let A := univ.filter (fun i => a i ∈ S)
  let D := A ×ˢ Aᶜ
  let F := (S ×ˢ Sᶜ).filter fun ij => G.Adj ij.1 ij.2
  have left (d : ↥D) : a d.val.1 ∈ S := (mem_filter.mp (mem_product.mp d.property).1).2
  have right (d : ↥D) : a d.val.2 ∉ S := fun hm =>
    (mem_compl.mp (mem_product.mp d.property).2) (mem_filter.mpr ⟨mem_univ _,hm⟩)
  have diff (d : ↥D) : d.val.1 ≠ d.val.2 :=
    fun he => right d ((congrArg a he) ▸ left d)
  have exits (d : ↥D) : ∃ e ∈ F, s(e.1,e.2) ∈ (W d.val.1 d.val.2).edges := by
    obtain ⟨u,hu,v,hv,he,hw⟩ := leave (W d.val.1 d.val.2) (left d) (right d)
    have hg : G.Adj u v := by
      rcases he with he|he
      · exact he
      rcases (SimpleGraph.edge_adj _ _ _ _).mp he with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩ <;> tauto
    exact ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,mem_compl.mpr hv⟩,hg⟩,hw⟩
  choose f hf hroute using exits
  have inj : Function.Injective f := by
    intro d e he
    have hd := hroute d
    rw [he] at hd
    have eq := hdis _ _ _ _ (diff d) (diff e) _ hd (hroute e)
    rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩|⟨h₁,_⟩
    · exact Subtype.ext (Prod.ext h₁ h₂)
    exact (right e ((congrArg a h₁) ▸ left d)).elim
  have lower : 3 ≤ D.card := by
    have hl : 0 < A.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hu'⟩⟩
    have hr : A.card < 4 := by
      simpa using card_lt_univ_of_notMem (x:=j) (s:=A)
        (fun hh => hv' (mem_filter.mp hh).2)
    unfold D
    rw [card_product,card_compl,Fintype.card_fin]
    interval_cases h : A.card <;> decide
  have upper : D.card ≤ F.card := by
    rw [← card_attach]
    exact card_le_card_of_injOn f (fun d _ => hf d) inj.injOn
  have eq : F.card = d G S := by
    unfold F
    rw [card_filter,sum_product]
    rfl
  exact lower.trans (upper.trans_eq eq)

end FourRoutes

/-- Equation (3) on any finite simple bridgeless subcubic graph
with a four-branch subdivision in its completion by the terminal edge. -/
theorem four_routes_two_terminal (hg : G.Connected) (hb : Bridgeless G)
    (hd : Subcubic G) (hne : p ≠ x)
    (h₁ : (neigh G p).card = 2) (h₂ : (neigh G x).card = 2)
    (h : FourRoutes (G ⊔ SimpleGraph.edge p x)) :
    ∃ a o, Tour G a ∧ OpenTour G p x o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨A,hs,hr⟩ := h.protected_set
  exact protected_two_terminal (Source.base hg hb) hd hne h₁ h₂ hs hr

end Gap.Adaptive
