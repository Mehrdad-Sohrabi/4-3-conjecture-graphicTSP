import Poly.CoupleRecord
import Poly.CoupleBitLaw
import Poly.CutIdentity

/-! # Identifying a selected multigraph independent of edge directions

Equal sums of symmetric functions of selected endpoints preserve every
degree and every component partition. This gives a convenient invariant
when the two sides store the same crossing edge in opposite directions.
-/

namespace Poly.Coupling.Source
open GraphicTSP GraphicTSP.MGraph Stack Stack.Bits Finset

def Regular (G : MGraph) (x : List Bool) :=
  ∀ v ∈ G.verts, G.degOf (G.ind (G.bits x)) v = 2

abbrev Cost := ℕ → ℕ → ℕ

def marks (G : MGraph) (x : List Bool) (f : Cost) :=
  ∑ e : G.Edge, if G.bits x e then f (G.ends e).1 (G.ends e).2 else 0

def unitFee (v : ℕ) : Cost := fun a b =>
  (if a = v then 1 else 0) + (if b = v then 1 else 0)

theorem unit_sym (v : ℕ) : ∀ i j, unitFee v i j = unitFee v j i :=
  fun _ _ => add_comm _ _

variable {G : MGraph} {x : List Bool} {f : Cost}

theorem degree_marks (h : G.WF) (v : ℕ) (x : List Bool) :
    G.degOf (G.ind (G.bits x)) v = marks G x (unitFee v) := by
  unfold degOf ind marks unitFee Incident
  refine sum_congr rfl fun e _ => ?_
  have := h.fst_ne_snd e
  split_ifs <;> grind

theorem marks_list (G : MGraph) (x : List Bool) (f : Cost) :
    marks G x f = ((Cut.ids G).map fun i =>
      if bit i x then f (G.endsN i).1 (G.endsN i).2 else 0).sum := by
  have he : Cut.ids G = List.ofFn (fun i : G.Edge => i.val) := by
    apply List.ext_getElem <;> simp [Cut.ids]
  rw [he,List.map_ofFn,List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  have hu : G.endsN i.val = G.ends i := by simp [endsN,List.getD,ends]
  simp [hu,bit,bits]

variable {V E : Type} [Fintype E] {M : Multi V E} {ν : V → ℕ}

def total (M : Multi V E) (ν : V → ℕ) (f : Cost) :=
  ∑ e, f (ν (M.a e)) (ν (M.b e))

structure Display (G : MGraph) (x : List Bool) (M : Multi V E) (ν : V → ℕ) : Prop where
  inj : Function.Injective ν
  mem : ∀ v, ν v ∈ G.verts
  onto : ∀ i ∈ G.verts, ∃ v, ν v = i
  weights : ∀ f : Cost, (∀ i j, f i j = f j i) → marks G x f = total M ν f

namespace Display

variable (r : Display G x M ν)

include r in
theorem factor [DecidableEq V] (h : G.WF) : Regular G x ↔ M.Factor := by
  have hu (i : V) : G.degOf (G.ind (G.bits x)) (ν i) = M.degree i := by
    rw [degree_marks h,r.weights _ (unit_sym _)]
    simp only [total,unitFee,Multi.degree,r.inj.eq_iff]
  constructor
  · intro hf i
    rw [← hu]
    exact hf _ (r.mem i)
  intro hf v hv
  obtain ⟨i,rfl⟩ := r.onto _ hv
  exact (hu i).trans (hf i)

include r in
theorem closed (P : ℕ → Prop) :
    (∀ e : G.Edge, G.bits x e = true → (P (G.ends e).1 ↔ P (G.ends e).2)) ↔
    (∀ e, P (ν (M.a e)) ↔ P (ν (M.b e))) := by
  classical
  let f : Cost := fun a b => if P a ↔ P b then 0 else 1
  have hf : ∀ i j, f i j = f j i := by
    intro i j
    simp only [f]
    split_ifs <;> tauto
  have hh := congrArg (· = 0) (r.weights f hf)
  simp only [marks,total,f,Finset.sum_eq_zero_iff,Finset.mem_univ,forall_const,
    ite_eq_right_iff,ite_eq_left_iff,Nat.one_ne_zero,imp_false,not_not] at hh
  exact iff_of_eq hh

include r in
theorem to_class (hw : G.WF) {i j : V} (h : M.step i j) :
    G.classOf (G.bits x) (ν i) = G.classOf (G.bits x) (ν j) := by
  obtain ⟨e,rfl,rfl⟩ := h
  let P (v : ℕ) := G.classOf (G.bits x) (ν (M.a e)) = G.classOf (G.bits x) v
  have hp (d : G.Edge) (hd : G.bits x d = true) : P (G.ends d).1 ↔ P (G.ends d).2 := by
    unfold P
    rw [(classOf_eq_classOf_iff (hw.snd_mem _)).mpr (linked_ends hd)]
  exact ((r.closed P).mp hp e).mp rfl

include r in
theorem of_class (i j : V) (h :
    G.classOf (G.bits x) (ν i) = G.classOf (G.bits x) (ν j)) :
    Quot.mk M.step i = Quot.mk M.step j := by
  let P (k : ℕ) := ∀ v, ν v = k → Quot.mk M.step i = Quot.mk M.step v
  have he (v : V) : P (ν v) ↔ Quot.mk M.step i = Quot.mk M.step v := by
    refine ⟨fun h => h v rfl,fun h u hu => ?_⟩
    rwa [r.inj hu]
  have hl := (classOf_eq_classOf_iff (r.mem _)).mp h
  apply (he j).mp
  refine (hl.iff_of_forall (P:=P) ((r.closed P).mpr ?_)).mp ((he i).mpr rfl)
  intro e
  rw [he,he,Quot.sound (show M.step (M.a e) (M.b e) from ⟨e,rfl,rfl⟩)]

include r in
theorem count (hw : G.WF) : G.numClasses (G.bits x) = M.count := by
  let f (i : V) : ↥(G.verts.toFinset.image (G.classOf (G.bits x))) :=
    ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr (r.mem i))⟩
  let u : Quot M.step → ↥(G.verts.toFinset.image (G.classOf (G.bits x))) :=
    Quot.lift f (fun _ _ h => Subtype.ext (r.to_class hw h))
  have hb : Function.Bijective u := by
    constructor
    · intro i j
      induction i using Quot.ind with
      | _ i =>
        induction j using Quot.ind with
        | _ j => exact fun h => r.of_class i j (congrArg Subtype.val h)
    rintro ⟨a,ha⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨v,rfl⟩ := r.onto _ (List.mem_toFinset.mp hi)
    exact ⟨Quot.mk M.step v,Subtype.ext rfl⟩
  rw [Multi.count,Nat.card_congr (Equiv.ofBijective u hb),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

end Display
end Poly.Coupling.Source
