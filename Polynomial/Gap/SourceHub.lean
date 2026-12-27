import Gap.SourceLobe

/-! The kernel on the minimum side has a new vertex joined to its
three terminals. Its physical labels realize precisely the remaining
kernel edges. -/
noncomputable section
namespace Gap.Source.Chains
open Finset Labelled GraphicTSP Adaptive Slots Shore Adaptive.Obstruction
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {K : V → Prop}
variable (P : Chains G K E) (T : Fin 3 → Node K)

def hub : Pack (Option (Node K)) (Fin 3 ⊕ P.First) where
  a := Sum.elim (fun _ => none) (some ∘ P.src)
  b := Sum.elim (some ∘ T) (some ∘ P.dst)

def center (K : V → Prop) := Pack.key (none : Option (Node K))

def named (i : Node K) := Pack.key (some i)

def spoke (i : Fin 3) := (P.hub T).num (.inl i)
def path (e : E) := (P.hub T).num (.inr (P.first e))

def hubIndex (i : V) := if hi : K i then some (named (⟨i,hi⟩ : Node K)) else none

omit [DecidableEq V] in
theorem named_inj : Function.Injective (named (K:=K)) :=
  fun _ _ h => Option.some.inj (Pack.inj h)
omit [DecidableEq V] in
theorem named_ne (i : Node K) : named i ≠ center K := by
  intro h
  have hh := Pack.inj h
  cases hh

omit [DecidableEq V] in
theorem marked (i : Node K) : hubIndex (K:=K) i.val = some (named i) := by
  simp [hubIndex,i.property]

omit [DecidableEq V] in
theorem to_mark {i : V} {q : ℕ} (he : hubIndex (K:=K) i = some q) :
    ∃ hi : K i, named (⟨i,hi⟩ : Node K) = q := by
  unfold hubIndex at he
  split at he
  · exact ⟨_,Option.some.inj he⟩
  contradiction

theorem spoke_ends (i) :
    (P.hub T).graph.ends (P.spoke T i) = (center K,named (T i)) :=
  (P.hub T).ends _

theorem path_ends (e) :
    (P.hub T).graph.ends (P.path T e) = (named (P.src (P.first e)),named (P.dst (P.first e))) :=
  (P.hub T).ends _

theorem usable (e : P.First) :
    ¬ (P.hub T).graph.Incident ((P.hub T).num (.inr e)) (center K) :=
  fun h => by
    rw [MGraph.Incident,Pack.ends] at h
    exact h.elim (named_ne (P.src e)) (named_ne (P.dst e))

theorem complete (f : (P.hub T).graph.Edge) :
    (P.hub T).graph.Incident f (center K) ↔ ∃ k, P.spoke T k = f := by
  constructor
  · obtain ⟨i,rfl⟩ := (P.hub T).num.surjective f
    cases i with
    | inl i => exact fun _ => ⟨i,rfl⟩
    | inr i => exact fun h => (P.usable T i h).elim
  rintro ⟨k,rfl⟩
  rw [MGraph.Incident,P.spoke_ends]
  exact .inl rfl

theorem internal (f : (P.hub T).graph.Edge)
    (hf : ¬ (P.hub T).graph.Incident f (center K)) :
    ∃ j : P.First, (P.hub T).num (.inr j) = f := by
  obtain ⟨i,rfl⟩ := (P.hub T).num.surjective f
  cases i with
  | inr j => exact ⟨j,rfl⟩
  | inl i => exact (hf ((P.complete _ _).mpr ⟨i,rfl⟩)).elim

theorem touching (i : Node K) (e : P.First) :
    (P.hub T).graph.Incident ((P.hub T).num (.inr e)) (named i) ↔ P.src e = i ∨ P.dst e = i := by
  rw [named,Pack.incident]
  simp [hub]

def networkHub :
    Network G (P.hub T).graph (fun f => ¬ (P.hub T).graph.Incident f (center K)) (P.path T) where
  a := P.a
  d := P.b
  adj := P.adj
  base := hubIndex (K:=K)
  unique := by
    intro u v q hu hv
    obtain ⟨_,he⟩ := to_mark hu
    obtain ⟨_,he'⟩ := to_mark hv
    exact congrArg Subtype.val (named_inj (he.trans he'.symm))
  full := by
    intro f hf i he
    obtain ⟨j,rfl⟩ := P.internal T _ hf
    rw [MGraph.Incident,Pack.ends] at he
    rcases he with rfl|rfl
    · exact ⟨_,marked (P.src j)⟩
    exact ⟨_,marked (P.dst j)⟩
  nodes := by
    intro v q he
    obtain ⟨hi,rfl⟩ := to_mark he
    let i := (⟨v,hi⟩ : Node K)
    refine ⟨Pack.mem _ _,?_,?_,?_⟩
    · intro e he
      exact ⟨P.usable _ _, (P.touching T i _).mpr ((P.at_node i).1 he)⟩
    · intro e he d hd eq
      exact P.injOn i he hd (Sum.inr.inj ((P.hub T).num.injective eq))
    intro f hf
    obtain ⟨j,hj⟩ := P.internal T _ hf.1
    have hinc := (P.touching T i j).mp (hj.symm ▸ hf.2)
    obtain ⟨e,he,he'⟩ := (P.at_node i).2.2 hinc
    exact ⟨e,he,by rw [path,he',hj]⟩
  runs := fun _ => P.usable T _
  first := by
    intro e i he
    obtain ⟨hi,rfl⟩ := to_mark he
    rw [P.path_ends,P.from_node e ⟨_,hi⟩ rfl]
  last := by
    intro e i he
    obtain ⟨hi,rfl⟩ := to_mark he
    rw [P.path_ends,P.to_node e ⟨_,hi⟩ rfl]
  inner := by
    intro v he
    have hn : ¬ K v := by simpa [hubIndex] using he
    exact ⟨P.next v hn,P.prev v hn,P.next_source _ _,P.prev_target _ _,
      by rw [path,path,P.follow hn],(P.thru v hn).choose_spec.choose_spec.2.2⟩
  pos := P.pos
  increasing := fun e _ _ => P.step e

theorem spokes : Network.Spokes (P.networkHub T) (T 0).val (T 1).val (T 2).val (P.spoke T) := by
  refine ⟨?_,⟨fun i j he => Sum.inl.inj ((P.hub T).num.injective he),P.complete T⟩,?_⟩
  · intro v he
    obtain ⟨hv,hh⟩ := to_mark he
    exact named_ne _ hh
  intro i
  exact ⟨named (T i),by fin_cases i <;> exact marked (T _),.inl (P.spoke_ends _ _)⟩

end Gap.Source.Chains
