import Gap.SourcePack

/-! Labelled incidence bijections at every surviving vertex. -/
noncomputable section
namespace Gap.Source.Chains
open Finset Labelled GraphicTSP Adaptive
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {K : V → Prop}

abbrev Node (K : V → Prop) := {i // K i}

variable (P : Chains G K E) (s t : Node K)

def src (e : P.First) : Node K := ⟨P.a e,e.property⟩
def dst (e : P.First) : Node K := ⟨P.b (P.last e).val,(P.last e).property⟩

def frame : Pack (Node K) (Option P.First) where
  a := fun e => e.elim s P.src
  b := fun e => e.elim t P.dst

theorem different (e : P.First) : P.src e ≠ P.dst e := by
  intro he
  exact (P.span _).ne (congrArg P.pos (congrArg Subtype.val he))

theorem wf (hne : s ≠ t) : (P.frame s t).graph.WF := by
  apply Pack.wf
  rintro (_|e)
  · exact hne
  exact P.different e

omit [DecidableEq V] in
section
def index (i : V) := if hi : K i then some (Pack.key (⟨i,hi⟩ : Node K)) else none

theorem index_node (i : Node K) : index (K:=K) i.val = some (Pack.key i) := by
  simp [index,i.property]

theorem node_index {i : V} {q : ℕ} (he : index (K:=K) i = some q) :
    ∃ hi : K i, Pack.key (⟨i,hi⟩ : Node K) = q := by
  unfold index at he
  split at he
  · exact ⟨_,Option.some.inj he⟩
  contradiction

theorem off_node {i : V} (he : index (K:=K) i = none) : ¬ K i := by
  simpa [index] using he

theorem index_unique (u v : V) (q : ℕ) (hu : index (K:=K) u = some q)
    (hv : index (K:=K) v = some q) : u = v := by
  obtain ⟨_,he⟩ := node_index hu
  obtain ⟨_,he'⟩ := node_index hv
  exact congrArg Subtype.val (Pack.inj (he.trans he'.symm))

end
theorem first_node {e : E} (he : K (P.a e)) : (P.src (P.first e)).val = P.a e := by
  rw [P.first_eq e he]; rfl

theorem last_node {e : E} (he : K (P.b e)) : (P.dst (P.first e)).val = P.b e := by
  change P.b (P.last (P.first e).val).val = P.b e
  rw [P.last_first,P.last_eq _ he]

theorem from_node (e : E) (i : Node K) (he : P.a e = i.val) : P.src (P.first e) = i :=
  Subtype.ext ((P.first_node (he.symm ▸ i.property)).trans he)

theorem to_node (e : E) (i : Node K) (he : P.b e = i.val) : P.dst (P.first e) = i :=
  Subtype.ext ((P.last_node (he.symm ▸ i.property)).trans he)

theorem injOn (i : Node K) : Set.InjOn P.first (↑(inc P.a P.b i.val)) := by
  intro e he d hd h
  have hl := congrArg P.src h
  have hr := congrArg P.dst h
  rcases (mem_filter.mp he).2 with he|he <;> rcases (mem_filter.mp hd).2 with hd|hd
  · rw [P.first_eq e (he.symm ▸ i.property),P.first_eq d (hd.symm ▸ i.property)] at h
    exact congrArg Subtype.val h
  · exact (P.different _ ((P.from_node e i he).trans
      ((P.to_node d i hd).symm.trans hr.symm))).elim
  · exact (P.different _ ((P.from_node d i hd).trans
      ((P.to_node e i he).symm.trans hr))).elim
  have hh := congrArg (fun z : P.First => P.last z.val) h
  simp only [P.last_first,P.last_eq e (he.symm ▸ i.property),
    P.last_eq d (hd.symm ▸ i.property)] at hh
  exact congrArg Subtype.val hh

theorem at_node (i : Node K) :
    Set.BijOn P.first (↑(inc P.a P.b i.val)) {e | P.src e = i ∨ P.dst e = i} := by
  refine ⟨?_,P.injOn i,?_⟩
  · intro e he
    exact ((mem_filter.mp he).2).imp (P.from_node e i) (P.to_node e i)
  intro e he
  rcases he with he|he
  · exact ⟨e.val,mem_filter.mpr ⟨mem_univ _,.inl (congrArg Subtype.val he)⟩,
      P.first_start e⟩
  exact ⟨(P.last e.val).val,mem_filter.mpr ⟨mem_univ _,.inr (congrArg Subtype.val he)⟩,
    (P.first_last e.val).trans (P.first_start e)⟩

def wire (e : E) := (P.frame s t).num (some (P.first e))

def dummy := (P.frame s t).num none

theorem runs (e : E) : P.wire s t e ≠ P.dummy s t :=
  fun h => by have hh := (P.frame s t).num.injective h; cases hh

theorem wire_eq {e d : E} : P.wire s t e = P.wire s t d ↔ P.first e = P.first d := by
  simp [wire]

theorem active (f : (P.frame s t).graph.Edge) (hf : f ≠ P.dummy s t) :
    ∃ j : P.First, (P.frame s t).num (some j) = f := by
  obtain ⟨j,rfl⟩ := (P.frame s t).num.surjective f
  cases j with
  | none => exact (hf rfl).elim
  | some j => exact ⟨j,rfl⟩

theorem wire_bij (i : Node K) :
    Set.BijOn (P.wire s t) (↑(inc P.a P.b i.val))
      {f | f ≠ P.dummy s t ∧ (P.frame s t).graph.Incident f (Pack.key i)} := by
  refine ⟨?_,fun e he d hd eq => P.injOn i he hd ((P.wire_eq s t).mp eq),?_⟩
  · intro e he
    exact ⟨P.runs _ _ _,((P.frame s t).incident _ _).mpr ((P.at_node i).1 he)⟩
  intro f hf
  obtain ⟨j,hj⟩ := P.active s t _ hf.1
  have hinc := ((P.frame s t).incident i (some j)).mp (hj.symm ▸ hf.2)
  obtain ⟨e,he,he'⟩ := (P.at_node i).2.2 hinc
  exact ⟨e,he,by rw [wire,he',hj]⟩

end Gap.Source.Chains
