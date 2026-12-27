import Gap.ArmSaving
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Composable realizations of walks

Store degree residues, length, and a consequence of every zero cut.
The latter can express how the different walks in a realization connect.
-/
noncomputable section
namespace Gap.Segments
open Finset Adjacent Replacement
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {s t u v : V} {m n : V → V → ℕ} {l k : ℝ} {φ ψ : V → ℕ} {P Q : Finset V → Prop}

def ind (s : V) (i : V) : ℕ := if i = s then 1 else 0

def Realizes (G : SimpleGraph V) (l : ℝ) (φ : V → ℕ) (P : Finset V → Prop) : Prop :=
  ∃ m : V → V → ℕ, (∀ i j, m i j = m j i) ∧ (∀ i j, ¬ G.Adj i j → m i j = 0) ∧
    length m = l ∧ (∀ i, deg m i % 2 = φ i % 2) ∧ (∀ S : Finset V, cut m S = 0 → P S)

theorem Realizes.change (h : Realizes G l φ P) (hl : l = k)
    (hd : ∀ i, φ i % 2 = ψ i % 2) (hp : ∀ S, P S → Q S) : Realizes G k ψ Q := by
  obtain ⟨m,hs,ha,he,hv,hc⟩ := h
  exact ⟨m,hs,ha,he.trans hl,fun i => (hv i).trans (hd i),fun S hf => hp S (hc S hf)⟩

theorem Realizes.add (h : Realizes G l φ P) (h' : Realizes G k ψ Q) :
    Realizes G (l+k) (fun i => φ i + ψ i) (fun S => P S ∧ Q S) := by
  obtain ⟨m,hs,ha,he,hv,hc⟩ := h
  obtain ⟨n,hs',ha',he',hv',hc'⟩ := h'
  refine ⟨m+n,fun i j => by simp only [Pi.add_apply,hs i j,hs' i j],
    fun i j hf => by simp [ha i j hf,ha' i j hf],?_,?_,?_⟩
  · rw [← he,← he']
    simp [length,deg,sum_add_distrib,add_div]
  · intro i
    rw [show deg (m+n) i = deg m i + deg n i by simp [deg,sum_add_distrib],
      Nat.add_mod,hv,hv',← Nat.add_mod]
  · intro S hz
    rw [show cut (m+n) S = cut m S + cut n S by simp [cut,sum_add_distrib]] at hz
    exact ⟨hc S (by omega),hc' S (by omega)⟩

theorem edge (ha : G.Adj u v) :
    Realizes G 1 (fun i => ind u i + ind v i) (fun S => u ∈ S ↔ v ∈ S) := by
  refine ⟨link 0 u v 1,(sym_iff _ _ _ _).mpr (by simp),(supp_iff _ ha _).mpr (by simp),
    by rw [link_length];simp [length,deg],fun i => by rw [link_deg];simp [ind,deg],?_⟩
  intro S hz
  rw [cut_link] at hz
  split at hz
  · assumption
  · omega

def Span (p : G.Walk u v) (S : Finset V) := ∀ i ∈ p.support, i ∈ S ↔ v ∈ S

theorem full (p : G.Walk u v) :
    Realizes G p.length (fun i => ind u i + ind v i) (Span p) := by
  induction p with
  | nil =>
    refine ⟨0,by simp,by simp,by simp [length,deg],fun i => by simp [deg];omega,?_⟩
    intro S _ i hi
    simp at hi
    rw [hi]
  | @cons a b c hab p ih =>
    apply ((edge hab).add ih).change
    · simp [add_comm]
    · intro i;omega
    · rintro S ⟨he,hp⟩ i hi
      rw [SimpleGraph.Walk.support_cons,List.mem_cons] at hi
      rcases hi with rfl|hi
      · exact he.trans (hp _ p.start_mem_support)
      · exact hp i hi

def SpanIf (p : G.Walk u v) (S : Finset V) := (u ∈ S ↔ v ∈ S) → Span p S

theorem broken (p : G.Walk u v) (hl : 0 < p.length) :
    Realizes G (2 * p.length - 2) (fun _ => 0) (SpanIf p) := by
  cases p with
  | nil => simp at hl
  | @cons a b c _ p =>
    apply ((full p).add (full p)).change
    · simp;ring
    · intro i;omega
    · rintro S ⟨hp,_⟩ he i hi
      rw [SimpleGraph.Walk.support_cons,List.mem_cons] at hi
      rcases hi with rfl|hi
      · exact he
      · exact hp i hi

def Joined (P : Finset V → Prop) : Prop :=
  ∀ S : Finset V, P S → S.Nonempty → S = univ

theorem closed (h : Realizes G l φ P) (hc : Joined P) (he : ∀ i, φ i % 2 = 0) :
    ∃ m, Tour G m ∧ length m = l := by
  obtain ⟨m,hs,ha,hl,hv,hz⟩ := h
  exact ⟨m,⟨hs,ha,fun i => Nat.even_iff.mpr ((hv i).trans (he i)),
    fun S hn hp => Nat.pos_of_ne_zero fun hh => hp (hc S (hz S hh) hn)⟩,hl⟩

theorem opened (h : Realizes G l φ P) (hc : Joined P) (hst : s ≠ t)
    (he : ∀ i, φ i % 2 = (ind s i + ind t i) % 2) :
    ∃ m, OpenTour G s t m ∧ length m = l := by
  obtain ⟨m,hs,ha,hl,hv,hz⟩ := h
  refine ⟨m,⟨hs,ha,?_,fun S hn hp =>
    Nat.pos_of_ne_zero fun hh => hp (hc S (hz S hh) hn)⟩,hl⟩
  intro i
  rw [Nat.odd_iff,hv,he]
  unfold ind
  split_ifs <;> grind

end Gap.Segments
