import Gap.SourceSharedLaw

/-! Contract a physical member while retaining distinct labels of
all exterior edges and their exact attachment sites. -/
noncomputable section
namespace Gap.Source
open Finset Slots Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {a b : E → V} {S : Finset V} {p q : ↥S}

structure Shell (a b : E → V) (S : Finset V) : Prop where
  loopless : ∀ e, a e ≠ b e
  safe : noBridge a b

namespace Shell
variable (a b S)
abbrev Edge := {e : E // ¬(a e ∈ S ∧ b e ∈ S)}

def pivot (x : V) := if x ∈ S then none else some x

def site (p : ↥S) (d : Edge a b S) : ↥S :=
  if ha : a d.val ∈ S then ⟨a d.val,ha⟩ else if hb : b d.val ∈ S then ⟨b d.val,hb⟩ else p

variable {a b S} (h : Shell a b S)

def graph (p : ↥S) : Exterior (Option V) ↥S (Edge a b S) where
  a := fun d => pivot S (a d.val)
  b := fun d => pivot S (b d.val)
  z := none
  site := site a b S p
  loopless := by
    intro e
    have hh := e.property
    have hl := h.loopless e.val
    unfold pivot
    split_ifs <;> grind
  safe := by
    intro T e ha hb
    let U := univ.filter fun v => pivot S v ∈ T
    have hu (v) : v ∈ U ↔ pivot S v ∈ T := by simp [U]
    obtain ⟨d,hd,hh⟩ := h.safe U e.val ((hu _).mpr ha) (mt (hu _).mp hb)
    rw [hu,hu] at hh
    have hn : ¬(a d ∈ S ∧ b d ∈ S) := by
      rintro ⟨h₁,h₂⟩
      simp only [pivot,h₁,h₂,ite_true] at hh
      tauto
    exact ⟨⟨d,hn⟩,fun he => hd (congrArg Subtype.val he),hh⟩

variable {e : E}

def outEdge (he : e ∈ outgoing a b S) : Edge a b S := ⟨e,fun hh => (mem_filter.mp he).2.2 hh.2⟩

omit [DecidableEq E] in
lemma exit (he : e ∈ outgoing a b S) (hq : a e = q.val) :
    Exit (h.graph p) q (outEdge he) := by
  have ha := (mem_filter.mp he).2.1
  exact ⟨mem_filter.mpr ⟨mem_univ _,.inl (by simp [graph,pivot,outEdge,ha])⟩,
    by apply Subtype.ext; simp [graph,site,outEdge,hq]⟩

omit [Fintype E] [DecidableEq E] in
lemma touch {x y : V} (hx : x ∈ S) (hy : y ∉ S) (he : Touch a b x e y) :
    ∃ d : Edge a b S, d.val = e ∧ (h.graph p).site d = ⟨x,hx⟩ ∧
      Touch (h.graph p).a (h.graph p).b none d (some y) := by
  have hh : ¬(a e ∈ S ∧ b e ∈ S) := by unfold Touch at he; grind
  refine ⟨⟨e,hh⟩,rfl,?_,?_⟩
  · apply Subtype.ext
    rcases he with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [graph,site,ha,hb,hx,hy]
  rcases he with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [Touch,graph,pivot,ha,hb,hx,hy]

omit [Fintype E] [DecidableEq E] in
lemma route {x y : V}
    (ho : ∀ T : Finset V, (∀ e, a e ∉ S → b e ∉ S → (a e ∈ T ↔ b e ∈ T)) → (x ∈ T ↔ y ∈ T)) :
    Outside (h.graph p).a (h.graph p).b none (some x) (some y) := by
  intro T ht
  let U := univ.filter fun v : V => some v ∈ T
  have hu (v) : v ∈ U ↔ some v ∈ T := by simp [U]
  rw [← hu,← hu]
  apply ho
  intro e ha hb
  rw [hu,hu]
  let d : Edge a b S := ⟨e,fun h => ha h.1⟩
  have hd : (h.graph p).a d = some (a e) := by simp [graph,pivot,d,ha]
  have he : (h.graph p).b d = some (b e) := by simp [graph,pivot,d,hb]
  rw [← hd,← he]
  exact ht d (by simp [hd]) (by simp [he])

end Shell
end Gap.Source
