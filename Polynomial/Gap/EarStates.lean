import Gap.EarArm

/-! # Transport of the circle states to the actual induced members -/
noncomputable section
namespace Gap.Ear
open Finset Labelled Accounts Missing Contraction Assembly
open scoped Classical
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {G : SimpleGraph V} {M : SimpleGraph V} {k : Member M}

def relabel (e : U ≃ V) (m : Piece U) : Piece V := fun i j => m (e.symm i) (e.symm j)

omit [DecidableEq V] [DecidableEq U] in
lemma relabel_degree (e : U ≃ V) (m : Piece U) (i : V) :
    deg (relabel e m) i = deg m (e.symm i) := e.symm.sum_comp (m (e.symm i))

omit [DecidableEq V] [DecidableEq U] in
lemma relabel_length (e : U ≃ V) (m : Piece U) : length (relabel e m) = length m := by
  simp only [length,relabel_degree]
  rw [e.symm.sum_comp (deg m)]

structure Draw (G : SimpleGraph V) (m : Piece V) : Prop where
  symm : ∀ i j, m i j = m j i
  supp : ∀ i j, ¬ G.Adj i j → m i j = 0
  cuts : ∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < cut m S

lemma lift_draw (e : U ≃ V) (m : Piece U) (h : Draw (G.comap e) m) :
    Draw G (relabel e m) := by
  refine ⟨fun _ _ => h.symm _ _,?_,?_⟩
  · intro i j hij
    exact h.supp _ _ (show ¬ G.Adj (e (e.symm i)) (e (e.symm j)) by simpa)
  intro S hn hs
  let T := S.image e.symm
  have ht : T ≠ univ := by
    intro hh
    apply hs
    ext i
    have hi : e.symm i ∈ T := by rw [hh];exact mem_univ _
    simpa [T] using hi
  have he : Tᶜ = Sᶜ.image e.symm := by
    ext i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    simp [T]
  have hc := h.cuts _ (hn.image e.symm) ht
  rw [cut,he,sum_image (by exact e.symm.injective.injOn)] at hc
  simp_rw [sum_image (by exact e.symm.injective.injOn)] at hc
  exact hc

lemma lift_open (e : U ≃ V) (m : Piece U) (h : Draw (G.comap e) m)
    {i j : U} (ho : ∀ a, Odd (deg m a) ↔ a = i ∨ a = j) :
    OpenTour G (e i) (e j) (relabel e m) := by
  have hd := lift_draw e m h
  exact ⟨hd.symm,hd.supp,fun a => by rw [relabel_degree,ho,Equiv.symm_apply_eq,Equiv.symm_apply_eq],
    hd.cuts⟩

lemma lift_closed (e : U ≃ V) (m : Piece U) (h : Draw (G.comap e) m)
    (ho : ∀ a, Even (deg m a)) : Tour G (relabel e m) := by
  have hd := lift_draw e m h
  exact ⟨hd.symm,hd.supp,fun a => by rw [relabel_degree]; exact ho _,hd.cuts⟩

namespace Wheel
open Circle
variable (W : Wheel G k) {p a : Fin (fiber k).card}

abbrev localGraph (G : SimpleGraph V) (k : Member M) := Blocks.part G (fiber k)

omit [DecidableEq V] in
lemma cycle_draw (m : Fin (fiber k).card → ℕ) (hc : Circle.Connected m) :
    Draw ((localGraph G k).comap W.atPos) (physical m) :=
  ⟨matrix_symm _ _ _,Circle.support (G:=(localGraph G k).comap W.atPos) W.cycle m,hc⟩

lemma closed_state (W : Wheel G k) :
    ∃ m, Tour (localGraph G k) m ∧ length m = (fiber k).card := by
  let : NeZero (fiber k).card := ⟨by have := W.large;omega⟩
  let m : Fin (fiber k).card → ℕ := fun _ => 1
  have hc := W.cycle_draw m (Circle.connected_one _ (by simp [m]))
  refine ⟨_,lift_closed W.atPos _ hc ?_,?_⟩
  · intro i
    rw [Circle.degree (by have := W.large;omega)]
    decide
  rw [relabel_length,physical,matrix_length]
  simp [m]

lemma arc_state (ha : p ≠ a) :
    ∃ m, OpenTour (localGraph G k) (W.atPos p) (W.atPos a) m ∧
      length m = (fiber k).card + ((Circle.arc p a).card : ℝ) - 2 := by
  let : NeZero (fiber k).card := ⟨by have := W.large;omega⟩
  have hc := W.cycle_draw (gate p a true) (gate_connected p a true)
  refine ⟨_,lift_open W.atPos _ hc ?_,?_⟩
  · intro i
    rw [Nat.odd_iff,gate_parity ha]
    simp;tauto
  rw [relabel_length,Circle.gate_cost]
  simp
  ring

omit [DecidableEq V] in
lemma arc_sum (ha : p ≠ a) :
    (Circle.arc p a).card + (Circle.arc a p).card = (fiber k).card := by
  unfold Circle.arc
  rcases lt_or_gt_of_ne ha with hh|hh <;> simp [hh,not_lt_of_ge hh.le,card_compl,Fin.card_Ico] <;> omega

def Affordable (W : Wheel G k) (p a : Fin (fiber k).card) (c : ℝ) :=
  ∃ m, OpenTour (localGraph G k) (W.atPos p) (W.atPos a) m ∧
    (fiber k).card + 2 * length m ≤ 4 * ((fiber k).card : ℝ) - c

lemma affordable (ha : p ≠ a) (c : ℕ)
    (hc : 2 * (Circle.arc p a).card + c ≤ (fiber k).card + 4 ∨
      2 * (Circle.arc a p).card + c ≤ (fiber k).card + 4) :
    W.Affordable p a c := by
  rcases hc with hc|hc
  · obtain ⟨m,ho,he⟩ := W.arc_state ha
    refine ⟨m,ho,?_⟩
    have h : 2 * ((Circle.arc p a).card : ℝ) + c ≤ (fiber k).card + 4 := by exact_mod_cast hc
    linarith
  obtain ⟨m,ho,he⟩ := W.arc_state ha.symm
  refine ⟨m,⟨ho.symm,ho.supp,fun i => (ho.odd i).trans or_comm,ho.conn⟩,?_⟩
  have h : 2 * ((Circle.arc a p).card : ℝ) + c ≤ (fiber k).card + 4 := by exact_mod_cast hc
  linarith

lemma close (ha : p ≠ a) (hc : Circle.Close p a) : W.Affordable p a 6 := by
  convert W.affordable ha 6 (by unfold Circle.Close at hc;omega) using 1

lemma odd_short (ha : p ≠ a) (ho : Odd (fiber k).card) : W.Affordable p a 5 := by
  have hs := arc_sum ha
  obtain ⟨i,hi⟩ := ho
  convert W.affordable ha 5 (by omega) using 1

end Wheel
end Gap.Ear
