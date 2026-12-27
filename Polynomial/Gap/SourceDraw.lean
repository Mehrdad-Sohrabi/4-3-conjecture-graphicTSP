import Gap.SourceFull
import Gap.AccountsShoreGate

/-! Normalize the three possible two-site outcomes with explicit
reservations at the two physical exits. -/
noncomputable section
namespace Gap.Source
open Finset Slots Labelled Circle.Stem
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p a : V}
    {L : Exterior X V D} {d e : D}

def charge (r b : Bool) := if r then Circle.reserved b else b.toNat

structure Draw (G : SimpleGraph V) (L : Exterior X V D) (p a : V) (d e : D)
    (r s : Bool) (C : D → Bool) (m : V → V → ℕ) : Prop where
  symm : ∀ i j, m i j = m j i
  supp : ∀ i j, ¬ G.Adj i j → m i j = 0
  connected : ∀ T : Finset V, T.Nonempty → (p ∈ T → r = false ∧ C e = false) →
    (a ∈ T → s = false ∧ C d = false) → 0 < cut m T
  parity : ∀ i, Even (deg m i + L.load C i)
  external : ∀ x, Even (chosen L.a L.b C x)
  saturation : ∀ x, x ≠ L.z → (inc L.a L.b x).card = 3 → chosen L.a L.b C x = 2

def Quote (G : SimpleGraph V) (L : Exterior X V D) (p a : V) (d e : D) : Demand D :=
  fun I _ w C => ∃ (r s : Bool) (m : I → V → V → ℕ),
    (r = false → (neigh G p).card = 3) ∧ (r = true ∨ s = true) ∧
    (∀ i, Draw G L p a d e r s (C i) (m i)) ∧
    (∑ i, w i * (length (m i) + charge r (C i e) + charge s (C i d))) ≤
      4 * (Fintype.card V : ℝ) / 3

omit [Fintype X] in
theorem Realizable.postpone (h : Realizable G L p a d e) :
    Program L.a L.b L.z (Quote G L p a d e) := by
  rcases h with h|⟨h₃,h⟩|h <;> (apply Program.map h; rintro I f w C _ _ _ ⟨m,hd,hc⟩)
  · refine ⟨true,false,m,by simp,.inl rfl,?_,hc⟩
    intro i
    exact ⟨(hd i).symm,(hd i).supp,fun T hn hu hv =>
      (hd i).connected T hn (fun hi => by have := (hu hi).1; contradiction) (fun hi => (hv hi).2),
      (hd i).parity,(hd i).external,(hd i).saturation⟩
  · refine ⟨false,true,m,fun _ => h₃,.inr rfl,?_,?_⟩
    · intro i
      exact ⟨(hd i).symm,(hd i).supp,fun T hn hu hv =>
        (hd i).connected T hn (fun hi => by have := (hv hi).1; contradiction) (fun hi => (hu hi).2),
        (hd i).parity,(hd i).external,(hd i).saturation⟩
    apply le_trans _ hc
    exact le_of_eq (sum_congr rfl fun i _ => by simp [charge,add_right_comm])
  refine ⟨true,true,m,by simp,.inl rfl,?_,hc⟩
  intro i
  exact ⟨(hd i).symm,(hd i).supp,fun T hn hu hv =>
    (hd i).connected T hn (fun hi => by have := (hu hi).1; contradiction)
      (fun hi => by have := (hv hi).1; contradiction),
    (hd i).parity,(hd i).external,(hd i).saturation⟩

omit [Fintype X] in
theorem Realizable.draw (h : Realizable G L p a d e) :
    ∃ (r s : Bool) (I : Type) (_ : Fintype I) (w : I → ℝ) (C : I → D → Bool)
       (m : I → V → V → ℕ), (r = false → (neigh G p).card = 3) ∧
      (r = true ∨ s = true) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ j, (∑ i, if C i j then w i else 0) = 2/3) ∧
      (∀ i, Draw G L p a d e r s (C i) (m i)) ∧
      (∑ i, w i * (length (m i) + charge r (C i e) + charge s (C i d))) ≤
        4 * (Fintype.card V : ℝ) / 3 := by
  obtain ⟨I,f,w,C,hp,ht,hm,r,s,m,hr,hs,hd,hc⟩ := h.postpone.run
  exact ⟨r,s,I,f,w,C,m,hr,hs,hp,ht,hm,hd,hc⟩

end Gap.Source
