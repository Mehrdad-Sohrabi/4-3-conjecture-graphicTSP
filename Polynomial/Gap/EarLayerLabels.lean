import Gap.EarLayerFrame

/-! # Physical labels and their projected sites in a block -/
noncomputable section
namespace Gap.Ear.Layer.Frame
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} [Fintype W] [Fintype J] {P : Plan L K D side A F r} (Y : Frame P W J)


abbrev Index := {e : J // Y.label e ≠ none}

def liveLabel (e : Y.Index) : Live L K D := (Y.label e.val).get (Option.isSome_iff_ne_none.mpr e.property)

abbrev edge (e : Y.Index) : E := (Y.liveLabel e).val

lemma eq_live (e : Y.Index) : Y.label e.val = some (Y.liveLabel e) := (Option.some_get _).symm

lemma edge_inj : Function.Injective Y.edge := by
  intro e d he
  refine Subtype.ext (Y.injective ?_)
  exact (Y.eq_live e).trans ((congrArg some (Subtype.ext he)).trans (Y.eq_live d).symm)

def pos (e : Y.Index) (v : V) : Pt D :=
  move none (raiseSide L K D side) (Y.liveLabel e) (view D v)

lemma pos_view (e : Y.Index) (v : V) : (Y.pos e v).getD none = view D v :=
  movement _ _ _

lemma pos_mem (e : Y.Index) {i : V} (hi : i ∈ D) : Y.pos e i = node ⟨i,hi⟩ := by
  simp [pos,move,hi,node]

lemma pos_out (e : Y.Index) {i : V} (hi : i ∉ D) :
    Y.pos e i = if side (Y.edge e) then rightRoot D else leftRoot D := by
  simp [pos,move,view_none.mpr hi,raiseSide,edge,leftRoot,rightRoot]

def start (e : Y.Index) : V :=
  if Y.pos e (L.a (Y.edge e)) = Y.tail e.val then L.a (Y.edge e) else L.b (Y.edge e)

def stop (e : Y.Index) : V :=
  if Y.pos e (L.a (Y.edge e)) = Y.tail e.val then L.b (Y.edge e) else L.a (Y.edge e)

lemma joins_edge (e : Y.Index) : L.joins (Y.edge e) (Y.start e) (Y.stop e) := by
  unfold start stop
  split
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

lemma levels (e : Y.Index) :
    Y.pos e (Y.start e) = Y.tail e.val ∧ Y.pos e (Y.stop e) = Y.head e.val := by
  have hj := Y.joins e.val
  rw [Y.eq_live e] at hj
  change (Y.pos e (L.a (Y.edge e)) = Y.tail e.val ∧ Y.pos e (L.b (Y.edge e)) = Y.head e.val) ∨
    (Y.pos e (L.a (Y.edge e)) = Y.head e.val ∧ Y.pos e (L.b (Y.edge e)) = Y.tail e.val) at hj
  have hn : Y.tail e.val ≠ Y.head e.val := (Y.M.physical _).ne
  unfold start stop
  split <;> grind

lemma start_mem (e : Y.Index) : Y.start e ∈ D := by
  obtain ⟨i,hi⟩ := P.real (Y.M.tail_ne e.val) (mt (Y.dummy _).mpr e.property)
  have h := Y.pos_view e (Y.start e)
  rw [(Y.levels e).1,tail,hi] at h
  exact ((view_some (q:=i)).mp h.symm).symm ▸ i.property

lemma stop_mem (e : Y.Index) (h : Y.stop e ∈ K) : Y.stop e ∈ D := by
  have hj := Y.joins_edge e
  have hm : live L K D (Y.edge e) := (Y.liveLabel e).property
  unfold Ends.joins at hj
  unfold live at hm
  grind

def used := D.filter fun i => ∃ h : i ∈ D, node (D:=D) ⟨i,h⟩ ∉ Y.M.late
def labels := univ.image Y.edge

lemma edge_mem (e : Y.Index) : Y.edge e ∈ Y.labels := mem_image_of_mem _ (mem_univ _)

lemma in_used (i : ↥D) : i.val ∈ Y.used ↔ node i ∉ Y.M.late :=
  ⟨fun h => (mem_filter.mp h).2.choose_spec,fun h => mem_filter.mpr ⟨i.property,i.property,h⟩⟩

lemma mandatory (i : ↥D) (h : A i.val) : i.val ∈ Y.used :=
  (Y.in_used i).mpr (Y.M.kept (P.B.keep _ _ ⟨_,rfl,h⟩))

lemma progress : Y.used.Nonempty := by
  obtain ⟨i,hi,_⟩ := P.below
  exact ⟨_,Y.mandatory i hi⟩

lemma used_sub : Y.used ⊆ D := filter_subset _ _

lemma start_used (e : Y.Index) : Y.start e ∈ Y.used := by
  apply (Y.in_used ⟨_,Y.start_mem e⟩).mpr
  rw [← Y.pos_mem e, (Y.levels e).1]
  exact Y.M.visited _

lemma stop_used (e : Y.Index) (h : Y.stop e ∈ K) : Y.stop e ∈ Y.used := by
  apply (Y.in_used ⟨_,Y.stop_mem e h⟩).mpr
  rw [← Y.pos_mem e, (Y.levels e).2]
  exact Y.M.visited _

lemma within : Within L K Y.used Y.labels := by
  intro i hi
  obtain ⟨e,_,rfl⟩ := mem_image.mp hi
  exact ⟨_,Y.start_used e,_,or_iff_not_imp_right.mpr (fun h => Y.stop_used e (not_not.mp h)),Y.joins_edge _⟩

def level (i : V) : ℕ := Y.M.init (some (view D i))

lemma descends (e : Y.Index) (h : Y.stop e ∈ K) : Y.level (Y.stop e) < Y.level (Y.start e) := by
  have ha := Y.start_mem e
  have hb := Y.stop_mem e h
  unfold level
  rw [view_mem ha,view_mem hb]
  change Y.M.init (node ⟨_,hb⟩) < Y.M.init (node ⟨_,ha⟩)
  rw [← Y.pos_mem e,← Y.pos_mem e,(Y.levels e).2,(Y.levels e).1]
  rw [tail,head,Y.M.init_eq,Y.M.init_eq]
  exact Y.M.ordered _

end Gap.Ear.Layer.Frame
