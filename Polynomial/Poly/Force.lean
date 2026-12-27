import GraphicTSP.Found.Matching.Bin
import GraphicTSP.Found.PolyTime.Basic
import GraphicTSP.PolyTime
/-! # Forced and forbidden labels in a perfect matching
Penalize each forbidden edge and, for each required edge, every
different edge meeting its first endpoint. Thus only binary costs
zero and one are needed, even if the graph has parallel labels.
-/
namespace Poly.Force
open GraphicTSP GraphicTSP.Matching GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Finset
open scoped Classical

abbrev Constraints := List ℕ × List ℕ
abbrev encCons := encPair (encList encUnary) (encList encUnary)
abbrev encIn := encPair encMGraph encCons
abbrev Input := MGraph × Constraints

def bad (G : MGraph) (c : Constraints) (i : ℕ) :=
  c.2.contains i || c.1.any fun a => a != i && G.incN i (G.endsN a).1

def price (G : MGraph) (c : Constraints) :=
  (List.range G.edges.length).map fun i => if bad G c i then 1 else (0:ℕ)

def call (x : Input) := edmondsAlg (x.1,price x.1 x.2)

theorem price_time : ComputableInPolyTime (fun x : Input => price x.1 x.2)
    encIn (encList encNat) := by
  apply toBinaryList
  have hr : ComputableInPolyTime (fun x : Input => List.range x.1.edges.length) encIn
      (encList encUnary) := by unfold encIn; polytime
  have hb : ComputableInPolyTime (fun p : Input × ℕ => bad p.1.1 p.1.2 p.2)
      (encPair encIn encUnary) encBool := by
    unfold bad encIn encCons
    polytime
  unfold price
  exact mapWithInput hr (ComputableInPolyTime.ite hb (const 1) (const 0))

theorem call_time : ComputableInPolyTime call encIn encBoolList :=
  edmondsAlg_isCertPMAlgBin.1.comp ((fst _ _).prod price_time)

theorem call_machine : RunsInPolyTime encIn encBoolList call :=
  runsInPolyTime_of_computableInPolyTime call_time

variable {G : MGraph} {c : Constraints} {M : G.Edge → Prop}
def Satisfies (c : Constraints) (M : G.Edge → Prop) : Prop :=
  (∀ e : G.Edge, e.val ∈ c.1 → M e) ∧ (∀ e : G.Edge, e.val ∈ c.2 → ¬M e)

def Well (G : MGraph) (c : Constraints) := ∀ i ∈ c.1, i < G.edges.length

theorem price_at (c : Constraints) (e : G.Edge) :
    (price G c).getD e.val 0 = if bad G c e.val then 1 else (0:ℕ) := by
  have h : e.val < (price G c).length := by simp [price]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  simp [price]

theorem avoids (h : G.WF) (hw : Well G c) (hm : IsPerfectMatching G M)
    (hs : Satisfies c M) (e : G.Edge) (he : M e) : bad G c e.val ≠ true := by
  intro hyp
  simp only [bad,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true,
    bne_iff_ne,MGraph.incN_iff e.isLt] at hyp
  rcases hyp with (hh|⟨i,hi,hne,ht⟩)
  · exact hs.2 e hh he
  let a : G.Edge := ⟨i,hw i hi⟩
  rw [MGraph.endsN_eq (hw i hi)] at ht
  have hdeg := hm _ (h.fst_mem a)
  unfold degIn at hdeg
  have ha : G.Incident a (G.ends a).1 := Or.inl rfl
  have heq := card_le_one.mp hdeg.le a (mem_filter.mpr ⟨mem_univ _,hs.1 a hi,ha⟩)
    e (mem_filter.mpr ⟨mem_univ _,he,ht⟩)
  exact hne (congrArg Fin.val heq)

theorem accepted (h : G.WF) (hm : IsPerfectMatching G M)
    (ha : ∀ e : G.Edge, M e → bad G c e.val ≠ true) : Satisfies c M := by
  constructor
  · intro a hi
    have hdeg := hm _ (h.fst_mem a)
    unfold degIn at hdeg
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < _ by rw [hdeg]; decide)
    obtain ⟨he,ht⟩ := (mem_filter.mp he).2
    by_cases hne : a = e
    · exact hne.symm ▸ he
    apply (ha e he _).elim
    unfold bad
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨a.val,hi,?_⟩))
    simp [show a.val ≠ e.val from fun heq => hne (Fin.ext heq),MGraph.endsN_eq a.isLt,
      MGraph.incN_iff e.isLt,ht]
  · intro e hi he
    exact ha e he (by simp [bad,hi])

end Poly.Force
