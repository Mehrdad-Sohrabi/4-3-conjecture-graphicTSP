import Poly.CoupleSourceLeaf
import Poly.CouplePrimitive

/-!
# Counting the computed primitive leaves

The count charged at a primitive leaf is the component count of its
two-factor in the labelled kernel. Delete the dummy and apply the
internal cost estimate. Connectivity and preservation of all remaining
single bits suffice for the conversion.
-/

namespace Poly.Coupling.Source
open Stack Stack.Bits Physical GraphicTSP GraphicTSP.MGraph
open Poly.Matching.Graph Finset Gap.Adaptive Gap.Adaptive.Peripheral

variable {G : MGraph} {p : Law Bits.Vector}

theorem factor_degree {hG : G.WF} (h : FactorSpec hG p) (z) (hz : z ∈ p.cells) :
    ∀ v ∈ G.verts, G.degOf (G.ind (G.bits z.value)) v = 2 := by
  intro v hv
  let i : Vertex G := ⟨v,List.mem_toFinset.mpr hv⟩
  have hstar := h.degree z hz _ ⟨i,rfl⟩
  rw [star_degree hG] at hstar
  have he : G.degOf (G.ind (G.bits z.value)) v =
      GraphicTSP.Matching.degIn G (· ∈ active G z.value) i.val := by
    simp only [degOf,ind,GraphicTSP.Matching.degIn]
    rw [Finset.card_filter]
    refine sum_congr rfl ?_
    intro e _
    simp only [active,mem_filter,mem_univ,true_and,bits,i]
    split_ifs <;> grind
  exact he.trans hstar

theorem factor_size {hG : G.WF} (h : FactorSpec hG p) (z) (hz : z ∈ p.cells) :
    G.size (G.ind (G.bits z.value)) = G.card := by
  have ht := sum_degOf hG (G.ind (G.bits z.value))
  rw [sum_congr rfl (fun i hi => factor_degree h z hz i (List.mem_toFinset.mp hi)),
    sum_const,List.toFinset_card_of_nodup hG.1,smul_eq_mul] at ht
  unfold MGraph.card
  omega

/-- Removing edges cannot merge classes. -/
theorem classes_mono {F D : G.Edge → Bool} (hd : ∀ e, D e = true → F e = true) :
    G.numClasses F ≤ G.numClasses D := by
  let f (b : ↥(classes G F)) : ↥(classes G D) :=
    ⟨_,mem_image_of_mem (G.classOf D) (mem_image.mp b.property).choose_spec.1⟩
  have h : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    have hu := (mem_image.mp u.property).choose_spec
    have hv := (mem_image.mp v.property).choose_spec
    rw [← hu.2,← hv.2]
    have hm := List.mem_toFinset.mp hv.1
    apply (classOf_eq_classOf_iff hm).mpr
    apply Linked.mono (S:=fun e => D e = true) hd
    apply (classOf_eq_classOf_iff hm).mp
    exact congrArg Subtype.val he
  have hh := Fintype.card_le_of_injective f h
  simp only [Fintype.card_coe] at hh
  exact hh

theorem dummy_size {hG : G.WF} (h : FactorSpec hG p) (z) (hz : z ∈ p.cells)
    (b : G.Edge) (m : G.Edge → ℕ)
    (hs : ∀ e, G.oddPart m e = (G.bits z.value e && decide (e ≠ b))) :
    G.size (G.ind (G.oddPart m)) + (if bit b.val z.value then 1 else 0) = G.card := by
  have he : G.ind (G.bits z.value) b = (if bit b.val z.value then 1 else 0) := rfl
  have ha : G.ind (G.bits z.value) b =
      ∑ e : G.Edge, if b = e then G.ind (G.bits z.value) b else 0 := by simp
  rw [← factor_size h z hz,← he,size,size,ha]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro e _
  by_cases hb : e = b
  · subst e; simp [ind,hs]
  simp [ind,hs,hb,Ne.symm hb]

noncomputable def cycles (G : MGraph) (x : Bits.Vector) := G.numClasses (G.bits x)


theorem kernel_leaf (h : Primitive G) (hs : SimpleStars G) (hc : ThreeConnected G)
    (hn : G.NoBridge) (b : G.Edge) (m : Bits.Vector → G.Edge → ℕ)
    (hconn : ∀ z ∈ (factors (G,b.val)).cells, G.ConnectedBy (fun e => 0 < m z.value e))
    (hbits : ∀ z ∈ (factors (G,b.val)).cells, ∀ e,
      G.oddPart (m z.value) e = (G.bits z.value e && decide (e ≠ b)))
    (hcost : 3 * (factors (G,b.val)).mean (fun x => (G.size (m x) : ℚ)) ≤ 4 * G.card - 6) :
    Charged (render [(none,some (G,b.val))]) G.edges.length G.card (cycles G) 2 := by
  obtain ⟨hl,hf⟩ := primitive_factors h hs hc hn b
  let p := factors (G,b.val)
  have ho : 1 ≤ G.card := List.length_pos_iff_exists_mem.mpr ⟨_,h.wf.fst_mem b⟩
  have hk := primitive_bound (N:=G.card) h.wf ho hl.valid m (bit b.val)
    (fun x => G.numClasses (G.oddPart (m x))) hconn
    (fun z hz => dummy_size hf z hz b _ (hbits z hz)) (fun _ _ => rfl)
    (hl.marg _ b.isLt) hcost
  have hu : p.mean (fun x => (cycles G x : ℚ)) ≤
      p.mean (fun x => (G.numClasses (G.oddPart (m x)) : ℚ)) := by
    apply Law.mean_mono
    intro z hz
    apply Nat.cast_le.mpr
    refine classes_mono (fun e he => ?_)
    rw [hbits z hz] at he
    exact (Bool.and_eq_true _ _ |>.mp he).1
  have hm : 2 ≤ potential G.card p (cycles G) := by
    unfold potential at *
    unfold p at *
    linarith
  exact Charged.leaf p hl hm

end Poly.Coupling.Source
