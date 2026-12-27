import Poly.RedResult

/-! # Projecting cuts into the abstract kernel
A non-dummy edge cut in the chain graph projects injectively to physical
crossings. This makes the protected-triple test independent of suppression
order or kernel numbering. -/

namespace Poly.Unlock
open Finset Gap Gap.Source Gap.Source.Chains Gap.Adaptive Gap.Shore Gap.Slots Gap.Labelled
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {p q : V} {K : V → Prop}

theorem chain_unique (P : Chains G K E) {i j : V} {e f : E}
    (h : (P.a e = i ∧ P.b e = j) ∨ (P.a e = j ∧ P.b e = i))
    (g : (P.a f = i ∧ P.b f = j) ∨ (P.a f = j ∧ P.b f = i)) : e = f := by
  let other (t : E) := if P.a t = i then P.b t else P.a t
  have hs : neigh G i ⊆ (inc P.a P.b i).image other := by
    intro l hl
    have ha := mem_neigh.mp hl
    obtain ⟨t,ht⟩ := P.all _ _ ha
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,by grind⟩,by
      have := ha.ne; unfold other; split <;> grind⟩
  have hh := card_le_card hs
  rw [← P.number i] at hh
  have hi := card_image_iff.mp (le_antisymm card_image_le hh)
  apply hi (mem_filter.mpr ⟨mem_univ _,by grind⟩) (mem_filter.mpr ⟨mem_univ _,by grind⟩)
  have := (P.adj e).ne
  unfold other
  split_ifs <;> grind

theorem chain_break (P : Chains G K E) (S : Finset V) (e : E)
    (h : ¬ (P.a e ∈ S ↔ (P.dst (P.first e)).val ∈ S)) :
    ∃ d, P.first d = P.first e ∧ ¬ (P.a d ∈ S ↔ P.b d ∈ S) := by
  by_cases he : ¬ (P.a e ∈ S ↔ P.b e ∈ S)
  · exact ⟨e,rfl,he⟩
  have hb : ¬K (P.b e) := fun hb => h (by rw [P.last_node hb];tauto)
  have hh := P.follow hb
  rw [P.prev_eq hb rfl] at hh
  obtain ⟨d,hd,hc⟩ := chain_break P S (P.next (P.b e) hb)
    (by rw [hh,P.next_source];tauto)
  exact ⟨d,hd.trans hh,hc⟩
termination_by P.upper - P.pos (P.a e)
decreasing_by rw [P.next_source]; have := P.bound (P.b e); have := P.step e; omega

variable (P : Chains G (Core G p q) E)

noncomputable def projected (S : Finset V) :=
  (univ.filter (fun v : Node (Core G p q) => v.val ∈ S)).image Pack.key

@[simp] theorem in_projected {S : Finset V} {v : Node (Core G p q)} :
    Pack.key v ∈ projected (G:=G) (p:=p) (q:=q) S ↔ v.val ∈ S := by
  simp [projected,Pack.inj.eq_iff]

theorem projected_budget (S : Finset V) (hs : ¬ (p ∈ S ↔ q ∉ S)) :
    (Cut.delta P.closed.graph (projected (G:=G) (p:=p) (q:=q) S)).card ≤ d G S := by
  let T := projected (G:=G) (p:=p) (q:=q) S
  let W := Cut.delta P.closed.graph T
  let U := (S ×ˢ Sᶜ).filter fun ij => G.Adj ij.1 ij.2
  have hu : d G S = U.card := by
    unfold U
    rw [card_filter,sum_product]
    rfl
  have hn : P.edge ∉ W := by
    rw [show W = _ from rfl,Cut.boundary,P.closing]
    simp only [T,in_projected]
    change ¬ ¬ (p ∈ S ↔ q ∈ S)
    tauto
  have key (w : ↥W) : ∃ u : ↥U, ∃ e, P.wire (start G p q) (stop G p q) e = w.val ∧
      ((P.a e = u.val.1 ∧ P.b e = u.val.2) ∨ (P.a e = u.val.2 ∧ P.b e = u.val.1)) := by
    obtain ⟨j,hj⟩ := P.active _ _ w.val (ne_of_mem_of_not_mem w.property hn)
    have hw := w.property
    change w.val ∈ Cut.delta P.closed.graph T at hw
    rw [← hj,Cut.boundary,Pack.ends] at hw
    change ¬ (Pack.key (P.src j) ∈ T ↔ Pack.key (P.dst j) ∈ T) at hw
    simp only [T,in_projected] at hw
    obtain ⟨e,hf,he⟩ := chain_break P S j.val (by rw [P.first_start];exact hw)
    have h₁ : P.wire (start G p q) (stop G p q) e = w.val := by
      rw [wire,hf,P.first_start,hj]
    by_cases hh : P.a e ∈ S
    · refine ⟨⟨(P.a e,P.b e),mem_filter.mpr ⟨mem_product.mpr
        ⟨hh,mem_compl.mpr (by tauto)⟩,P.adj e⟩⟩,e,h₁,.inl ⟨rfl,rfl⟩⟩
    exact ⟨⟨(P.b e,P.a e),mem_filter.mpr ⟨mem_product.mpr
      ⟨by tauto,mem_compl.mpr hh⟩,(P.adj e).symm⟩⟩,e,h₁,.inr ⟨rfl,rfl⟩⟩
  choose u e hh he using key
  have hi : Function.Injective u := by
    intro i j h
    have heq := chain_unique P (he i) (by rw [h];exact he j)
    exact Subtype.ext ((hh i).symm.trans (by rw [heq,hh]))
  rw [hu]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective u hi

end Poly.Unlock
