import Poly.MatchGraph
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! # Existence of a perfect matching follows from the residual constraints

A Tutte obstruction would carry at least one unit per odd component
across its boundary. All this capacity is charged at disjoint labelled
edges to vertices in the deleted set.
-/
namespace Poly.Matching.Cuts
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (a b : E → V) {z : Point E}

def simple (a b : E → V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∃ e, (a e = i ∨ b e = i) ∧ (a e = j ∨ b e = j)
  symm := ⟨by rintro _ _ ⟨hn,e,hi,hj⟩; exact ⟨hn.symm,e,hj,hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {I : Type} [Fintype I] (U : Finset V) (O : I → Finset V)

structure Barrier (a b : E → V) (U : Finset V) (O : I → Finset V) : Prop where
  odd : ∀ i, Odd (O i).card
  outside : ∀ i v, v ∈ O i → v ∉ U
  unique : ∀ i j v, v ∈ O i → v ∈ O j → i = j
  together : ∀ e, a e ∉ U → b e ∉ U → ∀ i, (a e ∈ O i ↔ b e ∈ O i)

omit [Fintype E] in
theorem barrier {W : Set V} (hw : (simple a b).IsTutteViolator W) :
    ∃ (I : Type) (_ : Fintype I) (U : Finset V) (O : I → Finset V),
      Barrier a b U O ∧ U.card < Fintype.card I := by
  classical
  let T := (⊤ : (simple a b).Subgraph).deleteVerts W
  let I := ↥T.coe.oddComponents
  let : Fintype I := Fintype.ofFinite _
  let O (i : I) := i.val.supp.toFinset.image Subtype.val
  have mem (i : I) (v : ↥T.verts) : v.val ∈ O i ↔ T.coe.connectedComponentMk v = i.val := by
    unfold O
    rw [mem_image,← SimpleGraph.ConnectedComponent.mem_supp_iff]
    constructor
    · rintro ⟨w,hw,he⟩
      obtain rfl := Subtype.ext he
      exact Set.mem_toFinset.mp hw
    exact fun h => ⟨v,Set.mem_toFinset.mpr h,rfl⟩
  refine ⟨I,inferInstance,W.toFinset,O,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    unfold O
    rw [card_image_of_injective _ Subtype.val_injective,← Set.ncard_eq_toFinset_card']
    exact i.property
  · intro i v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    exact fun h => u.property.2 (Set.mem_toFinset.mp h)
  · intro i j v hi hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact Subtype.ext ((Set.mem_toFinset.mp hu).symm.trans ((mem _ _).mp hj))
  · intro e hu hv i
    by_cases hn : a e = b e
    · rw [hn]
    let x : ↥T.verts := ⟨a e,Set.mem_univ _,fun h => hu (Set.mem_toFinset.mpr h)⟩
    let y : ↥T.verts := ⟨b e,Set.mem_univ _,fun h => hv (Set.mem_toFinset.mpr h)⟩
    have he : T.coe.Adj x y := by
      rw [SimpleGraph.Subgraph.coe_adj]
      exact SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨x.property.1,x.property.2,
        y.property.1,y.property.2,SimpleGraph.Subgraph.top_adj.mpr ⟨hn,e,.inl rfl,.inr rfl⟩⟩
    change x.val ∈ O i ↔ y.val ∈ O i
    rw [mem,mem,SimpleGraph.ConnectedComponent.sound he.reachable]
  rw [← Set.ncard_eq_toFinset_card',← Nat.card_eq_fintype_card]
  unfold I
  rw [Nat.card_coe_set_eq]
  exact hw

omit [Fintype V] in
theorem count (h : Barrier a b U O) (hz : Feasible (system a b) z)
    (hp : 0 < z.mass) : Fintype.card I ≤ U.card := by
  classical
  have charge (i) (e : E) (he : e ∈ edges a b (O i)) :
      (a e ∈ O i ∧ b e ∈ U) ∨ (b e ∈ O i ∧ a e ∈ U) := by
    have hh := (mem_filter.mp he).2
    by_cases ha : a e ∈ O i
    · exact .inl ⟨ha,by_contra fun hn => hh.mp ha ((h.together e (h.outside _ _ ha) hn i).mp ha)⟩
    have hb : b e ∈ O i := by_contra fun hn => ha (hh.mpr hn)
    exact .inr ⟨hb,by_contra fun hn => ha ((h.together e hn (h.outside _ _ hb) i).mpr hb)⟩
  let D (v) := univ.filter fun e => a e = v ∨ b e = v
  have per (e : E) :
      (∑ i, if e ∈ edges a b (O i) then z.r e else 0) ≤
        ∑ v ∈ U, if e ∈ D v then z.r e else 0 := by
    have nn (v) (_ : v ∈ U) : 0 ≤ if e ∈ D v then z.r e else 0 := by
      split
      · exact hz.pos _
      exact le_rfl
    by_cases he : ∃ i, e ∈ edges a b (O i)
    · obtain ⟨i,hi⟩ := he
      rw [sum_eq_single i,ite_eq_left hi]
      · rcases charge i e hi with ⟨_,hb⟩|⟨_,ha⟩
        · simpa [D] using single_le_sum nn hb
        simpa [D] using single_le_sum nn ha
      · intro j _ hne
        apply ite_eq_right
        intro hj
        rcases charge i e hi with ⟨hi,hu⟩|⟨hi,hu⟩ <;>
          rcases charge j e hj with ⟨hj,hv⟩|⟨hj,hv⟩
        · exact hne (h.unique _ _ _ hj hi)
        · exact h.outside _ _ hi hv
        · exact h.outside _ _ hi hv
        exact hne (h.unique _ _ _ hj hi)
      simp
    push Not at he
    simpa [he] using sum_nonneg nn
  have hle : ∑ i, row (edges a b (O i)) z.r ≤ ∑ v ∈ U, row (D v) z.r := by
    have h' := sum_le_sum (s:=univ) (fun e _ => per e)
    rw [sum_comm, sum_comm (s:=univ) (t:=U)] at h'
    simpa only [row,← sum_filter,filter_mem_eq_inter,univ_inter] using h'
  have h₁ := sum_le_sum (s:=univ) (fun i _ => hz.odd _ ⟨O i,h.odd i,rfl⟩)
  have h₂ := h₁.trans hle
  rw [sum_congr rfl (fun v _ => hz.star (D v) ⟨v,rfl⟩)] at h₂
  simp only [sum_const,card_univ,nsmul_eq_mul] at h₂
  exact_mod_cast le_of_mul_le_mul_right h₂ hp

theorem exists_simple (hz : Feasible (system a b) z) (hp : 0 < z.mass) :
    ∃ N : (simple a b).Subgraph, N.IsPerfectMatching := by
  rw [SimpleGraph.tutte]
  intro W hw
  obtain ⟨I,fi,U,O,h,hlt⟩ := barrier a b hw
  exact hlt.not_ge (count a b U O h hz hp)

end Poly.Matching.Cuts
