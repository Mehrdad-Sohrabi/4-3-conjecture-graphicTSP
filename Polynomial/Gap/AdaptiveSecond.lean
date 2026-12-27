import Gap.AdaptiveDual

/-! # An odd cycle together with an arbitrary second cycle

Take the spare d two steps after the special edge b on the second
cycle. An even two-step route forces equal vertex potentials at the
cycle ends of b and d. A tie between their matching indicators would
force these potentials to be opposite. This supplies the matching
without invoking a separate graph deletion theorem.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
noncomputable section

variable {J : MGraph} {b d : J.Edge} {X Y : Type}

def Joins (e : J.Edge) (v w : ℕ) : Prop :=
  J.ends e = (v,w) ∨ J.ends e = (w,v)

/-- The local data at the second vertex of the cycle. After removing
b and d each still has its two ends linked (in particular, this holds
in any three-edge-connected kernel). -/
structure Second (b d : J.Edge) : Prop where
  distinct : b ≠ d
  link₁ : J.Linked (fun e => e ≠ b ∧ e ≠ d) (J.ends b).1 (J.ends b).2
  link₂ : J.Linked (fun e => e ≠ b ∧ e ≠ d) (J.ends d).1 (J.ends d).2
  steps : ∃ u v w, J.Incident b u ∧ J.Incident d w ∧
    (∃ e, e ≠ b ∧ e ≠ d ∧ Joins e u v) ∧
    (∃ e, e ≠ b ∧ e ≠ d ∧ Joins e v w)

theorem Second.not_potentials (a : Second b d) :
    ¬ Potentials J (fun e => unit b e - unit d e) := by
  rintro ⟨f,hf⟩
  have zero (e) (he : e ≠ b ∧ e ≠ d) : f (J.ends e).1 + f (J.ends e).2 = 0 := by
    rw [hf]
    simp [unit,he.1,he.2]
  have inside {e : J.Edge} {u : ℕ} {k : ℚ}
      (hl : J.Linked (fun j => j ≠ b ∧ j ≠ d) (J.ends e).1 (J.ends e).2)
      (hi : J.Incident e u) (hk : k ≠ 0) (he : f (J.ends e).1 + f (J.ends e).2 = k) :
      2 * f u = k := by
    let P (i : ℕ) := f i = f (J.ends e).1 ∨ f i = - f (J.ends e).1
    have hp (j) (hj : j ≠ b ∧ j ≠ d) : P (J.ends j).1 ↔ P (J.ends j).2 := by
      have h := zero _ hj
      unfold P
      grind
    have h := (MGraph.Linked.iff_of_forall hp hl).mp (Or.inl rfl)
    unfold P at h
    rcases hi with rfl|rfl <;> rcases h with h|h <;> grind
  have edge (u v : ℕ) (e : J.Edge) (h₁ : e ≠ b) (h₂ : e ≠ d) (he : Joins e u v) :
      f u + f v = 0 := by
    have h := zero _ ⟨h₁,h₂⟩
    rcases he with h'|h' <;> rw [h'] at h <;> dsimp at h <;> linarith
  obtain ⟨u,v,w,hu,hw,⟨i,hi,hj,hi'⟩,⟨j,hk,hl,hj'⟩⟩ := a.steps
  have h₁ := inside a.link₁ hu (show (1 : ℚ) ≠ 0 by norm_num)
    (by rw [hf]; simp [unit,a.distinct])
  have h₂ := inside a.link₂ hw (show (-1 : ℚ) ≠ 0 by norm_num)
    (by rw [hf]; simp [unit,a.distinct.symm])
  linarith [edge _ _ _ hi hj hi',edge _ _ _ hk hl hj']

theorem Second.matching (a : Second b d) (h : Primitive J) :
    ∃ M, IsPerfectMatching J M ∧ ¬ M b ∧ M d := by
  by_contra! hn
  exact a.not_potentials (tied h b d (fun M hM hd => by_contra fun hb => hn M hM hb hd))

/-- The boundary of an induced cycle consists of its spares, with b
the one at its distinguished vertex. No parity restriction here. -/
def Rim (C : X → Turn J) (b : J.Edge) : Prop :=
  ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ J.verts) ∧
    ∀ e, ((J.ends e).1 ∈ S ↔ (J.ends e).2 ∉ S) ↔ e = b ∨ ∃ x, (C x).spare = e

theorem Rim.not_all {C : X → Turn J} (hC : Rim C b) (h : Primitive J)
    {M : J.Edge → Prop} (hM : IsPerfectMatching J M) (hb : ¬ M b) :
    ∃ x, ¬ M (C x).spare := by
  let decNot (e : J.Edge) : Decidable (¬ M e) := Classical.propDecidable _
  by_contra! hall
  obtain ⟨S,hs,he⟩ := hC
  have hc : univ.filter (fun e => ¬ M e ∧
      ((J.ends e).1 ∈ S ↔ (J.ends e).2 ∉ S)) = {b} := by
    ext e
    simp only [mem_filter,mem_univ,true_and,mem_singleton,he]
    grind
  have heven (v) (hv : v ∈ S) : degIn J (fun e => ¬M e) v = 2 := by
    have hd := TwoThirds.degIn_not_add (K := J) M v
    rw [hM v (hs v hv),h.cubic v (hs v hv)] at hd
    omega
  have hp := sum_degIn h.wf.fst_ne_snd (fun e => ¬M e) S
  rw [sum_congr rfl heven,sum_const,smul_eq_mul] at hp
  rw [hc,card_singleton] at hp
  omega

theorem mixed_pair {C : X → Turn J} {D : Y → Turn J} (h : Primitive J)
    (hC : OddRim C b) (hD : Rim D b) (y : Y) (hs : Second b (D y).spare) :
    ∃ M, IsPerfectMatching J M ∧ Mixed C M ∧ Mixed D M := by
  obtain ⟨M,hM,hb,hy⟩ := hs.matching h
  exact ⟨M,hM,hC.mixed h hM hb,⟨y,hy⟩,hD.not_all h hM hb⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
variable {s r t : V} {φ : E → J.Edge} {A : Variations G t J φ X Y}

/-- This covers either choice of which cycle is odd. -/
theorem saving_one_odd (h : Primitive J) (hc : (OddRim A.C b ∧ Rim A.D b ∧
      ∃ y, Second b (A.D y).spare) ∨
    (OddRim A.D b ∧ Rim A.C b ∧ ∃ x, Second b (A.C x).spare)) : Saving A := by
  rcases hc with ⟨hC,hD,y,hy⟩|⟨hD,hC,x,hx⟩
  · obtain ⟨M,hM,hm,hn⟩ := mixed_pair h hC hD y hy
    exact saving_of_matching A h hM hm hn
  · obtain ⟨M,hM,hm,hn⟩ := mixed_pair h hD hC x hx
    exact saving_of_matching A h hM hn hm

end
end Gap.Adaptive
