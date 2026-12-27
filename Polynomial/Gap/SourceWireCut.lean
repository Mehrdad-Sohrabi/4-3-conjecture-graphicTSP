import Gap.SourceNetworkMap

/-! Lift a kernel shore by assigning each internal vertex to the initial
endpoint of its chain. Every crossing physical edge is the last edge of
its chain, so distinct crossings use distinct kernel labels. -/
noncomputable section
namespace Gap.Source.Chains
open Finset Labelled GraphicTSP Adaptive Slots Shore GraphicTSP.Matching
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {K : V → Prop} {p x : V}
variable (P : Chains G K E) (s t : Node K)

def anchor (v : V) : Node K :=
  if hv : K v then ⟨v,hv⟩ else P.src (P.first (P.prev v hv))

def lift (T : List ℕ) := univ.filter (fun v => Pack.key (P.anchor v) ∈ T)

theorem lifted (T : List ℕ) (i : V) : i ∈ P.lift T ↔ Pack.key (P.anchor i) ∈ T := by
  simp only [lift,mem_filter,mem_univ,true_and]

theorem lift_node (T : List ℕ) (i : Node K) : i.val ∈ P.lift T ↔ Pack.key i ∈ T := by
  rw [P.lifted]
  simp only [anchor,i.property,dite_true]

theorem anchored (e : E) : P.anchor (P.a e) = P.src (P.first e) := by
  unfold anchor
  split
  · next h => exact (P.from_node e ⟨_,h⟩ rfl).symm
  next h => rw [← P.follow h,P.next_eq h rfl]

theorem single (e : E) (T : List ℕ) (he : P.a e ∈ P.lift T ↔ P.b e ∉ P.lift T) :
    K (P.b e) ∧ Crosses (P.frame s t).graph T (P.wire s t e) := by
  rw [P.lifted,P.lifted,P.anchored] at he
  by_cases h : K (P.b e)
  · refine ⟨h,?_⟩
    rw [Crosses,P.wire_ends,P.to_node e ⟨_,h⟩ rfl]
    simpa only [anchor,dite_eq_left h] using he
  simp only [anchor,dite_eq_right h,P.prev_eq h rfl] at he
  exact (iff_not_self he).elim

theorem final_inj (e f : E) (he : K (P.b e)) (hf : K (P.b f))
    (h : P.wire s t e = P.wire s t f) : e = f := by
  have hh := congrArg (fun z : P.First => P.last z.val) ((P.wire_eq s t).mp h)
  simp only [P.last_first,P.last_eq e he,P.last_eq f hf] at hh
  exact congrArg Subtype.val hh

theorem transfer (T : List ℕ) : d G (P.lift T) ≤
    ((univ.filter (Crosses (P.frame s t).graph T)).erase (P.dummy s t)).card := by
  let S := P.lift T
  let U := (S ×ˢ Sᶜ).filter fun ij => G.Adj ij.1 ij.2
  have hU : d G S = U.attach.card := by
    rw [card_attach]
    unfold U
    rw [card_filter,sum_product]
    rfl
  have data (u : ↥U) :
      u.val.1 ∈ P.lift T ∧ u.val.2 ∉ P.lift T ∧ G.Adj u.val.1 u.val.2 := by
    obtain ⟨hm,ha⟩ := mem_filter.mp u.property
    exact ⟨(mem_product.mp hm).1,mem_compl.mp (mem_product.mp hm).2,ha⟩
  choose f hf using fun u : ↥U => P.all _ _ (data u).2.2
  have cross (u : ↥U) := P.single s t (f u) T (by
    have := data u
    have := hf u
    grind)
  rw [hU]
  refine card_le_card_of_injOn (fun u => P.wire s t (f u))
    (fun u _ => mem_erase.mpr ⟨P.runs _ _ _,mem_filter.mpr ⟨mem_univ _,(cross u).2⟩⟩) ?_
  intro u _ v _ h
  have he := P.final_inj s t _ _ (cross u).1 (cross v).1 h
  have := data u
  have := data v
  have := hf u
  have := hf v
  exact Subtype.ext (Prod.ext (by grind) (by grind))

end Gap.Source.Chains
