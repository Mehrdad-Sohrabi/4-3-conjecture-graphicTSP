import Gap.RingShore
import Gap.RingClosed

/-! # Closing a rigid cubic member by deletion of a red edge -/
noncomputable section
namespace Gap.Source
open Finset Slots Shore Blocks
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p x t : V}

/-- A two-edge cut cannot have a cubic vertex on the side away from t. -/
def RigidAt (G : SimpleGraph V) (t : V) : Prop :=
  ∀ S : Finset V, t ∉ S → ∀ i ∈ S, (neigh G i).card = 3 → 3 ≤ d G S

theorem RigidAt.split (h : RigidAt G t) (S : Finset V) (hp : p ∈ S) (hx : x ∉ S)
    (h₁ : (neigh G p).card = 3) (h₂ : (neigh G x).card = 3) : 3 ≤ d G S := by
  by_cases ht : t ∈ S
  · rw [← Shore.flip]
    exact h _ (by simpa) x (mem_compl.mpr hx) h₂
  exact h _ ht p hp h₁

theorem RigidAt.piece (h : RigidAt G t) (hg : ConnectedOn G univ 2)
    (hd : Subcubic G) (he : G.Adj p x)
    (hp : (neigh G p).card = 3) (hx : (neigh G x).card = 3) :
    Piece (Lines.breakAt G p x) p x := by
  have hs : Safe G p x := fun S h₁ h₂ => h.split S h₁ h₂ hp hx
  have hu := he.ne
  have h₁ := break_eq he {p}
  have h₂ := break_eq he {x}
  simp [Shore.singleton,hu,hu.symm,hp,hx] at h₁ h₂
  refine ⟨hu,hs.delete hg he,down hd (break_le _ _ _),by omega,by omega,?_⟩
  intro S hps hxs i hi hc
  have hb := break_eq he S
  rw [ite_eq_left (iff_of_false hps hxs),add_zero] at hb
  rw [← hb]
  have hi' := away he (show i ≠ p from fun e => hps (e ▸ hi)) (show x ≠ i from fun e => hxs (e.symm ▸ hi))
  rw [Shore.singleton,Shore.singleton,hc] at hi'
  exact h.split S hi hps hi'.symm hp

theorem RigidAt.tour (h : RigidAt G t) (hg : ConnectedOn G univ 2)
    (hd : Subcubic G) (he : G.Adj p x)
    (hp : (neigh G p).card = 3) (hx : (neigh G x).card = 3)
    (hw : ∃ i, i ≠ p ∧ i ≠ x ∧ (neigh G i).card = 3) :
    ∃ m, Tour G m ∧ 3 * length m ≤ 4 * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨i,hi,hj,hdg⟩ := hw
  have hi' := away he hi hj.symm
  rw [Shore.singleton,Shore.singleton,hdg] at hi'
  obtain ⟨m,n,hm,hn,hc⟩ := (h.piece hg hd he hp hx).strict ⟨i,hi'⟩
  by_cases hh : 3 * length m ≤ 4 * ((Fintype.card V : ℝ) - 1)
  · exact ⟨m,hm.mono (break_le _ _ _),hh⟩
  have h' : OpenTour G p x n := ⟨hn.symm,fun u v h => hn.supp _ _ (mt (fun he => (break_le G p x) he) h),
    hn.odd,hn.conn⟩
  refine ⟨_,Adjacent.add he h',?_⟩
  rw [Replacement.link_length]
  norm_num
  linarith

end Gap.Source

