import Poly.LocalResult
import Poly.ChargesWalk

/-! # Composition for general instances

The graph is decoded, decomposed into rooted blocks, then the edges
of each block are handled as follows.
* Up to three vertices the fixed-cap solver suffices.
* On larger blocks the two routines are local pricing and expansion.
There is no LP query in the program unless one of those routines
makes it. All budgets, quantifiers over feasible points, and case
splits on the value of LP are solely for its correctness proof.
-/
namespace Poly.Block
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime
abbrev Call := MGraph × Entry
abbrev Prepare := Call → Charges.Input
abbrev Expand := Call × List Bool → List ℕ

theorem small {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry}
    (L : Chart G b) (hl : b.2.1.length < 4) : b.2.2.length ≤ 9 := by
  have hi : Function.Injective (fun e : Indices b => (L.src e,L.dst e)) := by
    intro e f he
    exact L.names.unique e f (Or.inl (Prod.mk.inj he))
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,L.order,show Fintype.card (Indices b) = b.2.2.length by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup L.listed]] at h
  exact h.trans (Nat.mul_le_mul (by omega : b.2.1.length ≤ 3) (by omega : b.2.1.length ≤ 3))

def procedure (make : Prepare) (restore : Expand) (p : Call) : List ℕ :=
  if p.2.2.1.length < 4 then exactBlock 9 p else restore (p,Charges.select (make p))

variable {make : Prepare} {restore : Expand}

theorem procedure_time (hm : ComputableInPolyTime make encCall Charges.encIn)
    (hr : ComputableInPolyTime restore (encPair encCall encBoolList) (encList encUnary)) :
    ComputableInPolyTime (procedure make restore) encCall (encList encUnary) := by
  have h₁ := exact_time 9
  have h₂ : ComputableInPolyTime (fun p => restore (p,Charges.select (make p)))
      encCall (encList encUnary) := hr.comp (id'.prod (Charges.select_time.comp hm))
  refine ComputableInPolyTime.ite_decide ?_ h₁ h₂
  have hlen : ComputableInPolyTime (fun p : Call => p.2.2.1.length) encCall encUnary := by
    unfold encCall encEntry
    polytime
  exact unary_lt.comp (hlen.prod (const 4))

theorem program_time (hm : ComputableInPolyTime make encCall Charges.encIn)
    (hr : ComputableInPolyTime restore (encPair encCall encBoolList) (encList encUnary)) :
    RunsInPolyTime encGraphInput encVertexList (tour (procedure make restore)) :=
  tour_machine (procedure_time hm hr)

/-- A fully local contract, required only on blocks of order at least four.
The physical rules must work for every allowed bit pattern.
The cost test is the sum of local three-times-mean prices.
-/
structure Blueprint (H : MGraph) (b : Entry) (restore : Expand)
    (J : MGraph) (D : List ℕ) (t : Charges.Table) : Prop where
  wf : J.WF
  bridge : J.NoBridge
  cubic : ∀ v ∈ D, J.deg v = 3
  labels : Charges.fits J t
  cost : ∀ w : ℕ → ℝ, LocalLP H b w →
    (Charges.budget t : ℝ) + 4 ≤ 4 * (b.2.2.map w).sum
  expand : ∀ u : List Bool, J.EvenOn D (J.bits u) →
    let l := restore ((H,b),u)
    Realizes H b l ∧ (H.size (H.mult l) : ℚ) ≤ Charges.actual t u

def Ready (make : Prepare) (restore : Expand) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
    let H := ofSimpleGraph G
    ∀ b ∈ blocks (H,0), (H.sub b.2.1 b.2.2).Nonsep → 4 ≤ b.2.1.length →
      let p := make (H,b)
      Blueprint H b restore p.1 p.2.1 p.2.2

theorem result (hg : Gap.BlockBound)
    (hm : ComputableInPolyTime make encCall Charges.encIn)
    (hr : ComputableInPolyTime restore (encPair encCall encBoolList) (encList encUnary))
    (hs : Ready make restore) : Solves (tour (procedure make restore)) := by
  refine ⟨program_time hm hr,?_⟩
  intro n G hn hc
  apply batch_bound _ hn hc
  intro b hb w hw
  let H := ofSimpleGraph G
  have hz : 0 ∈ H.verts := List.mem_range.mpr (by omega : 0 < n)
  have hB := isBlocksAlg_blocks.2 _ _ (wf_ofSimpleGraph G)
    (isSimpleConn_ofSimpleGraph (by omega) hc).2.1 hz
  let L := chart hB hb
  by_cases hl : b.2.1.length < 4
  · rw [procedure,ite_eq_left hl]
    exact bounded_entry hg hB hb (small L hl) hw
  rw [procedure,ite_eq_right hl]
  let p := make (H,b)
  have h := hs G hn hc b hb (hB.1 b hb).2.2.2.2.2 (le_of_not_gt hl)
  obtain ⟨ht,hc'⟩ := Charges.select_spec h.wf h.bridge h.cubic h.labels
  obtain ⟨hvalid,hsize⟩ := h.expand (Charges.select p) ht
  refine ⟨hvalid,?_⟩
  let l := restore ((H,b),Charges.select p)
  have ha : 3 * (H.size (H.mult l) : ℚ) ≤ Charges.budget p.2.2 :=
    le_trans (mul_le_mul_of_nonneg_left hsize (by norm_num)) hc'
  have hreal : 3 * (H.size (H.mult l) : ℝ) ≤ (Charges.budget p.2.2 : ℝ) := by exact_mod_cast ha
  rw [InBudget,save,ite_eq_left (le_of_not_gt hl)]
  exact le_trans (add_le_add_left hreal _) (h.cost w hw)

end Poly.Block
