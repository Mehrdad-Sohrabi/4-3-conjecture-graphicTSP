import Gap.SourceRestore

/-!
# Section 11 including the exceptional one-sided branch

The completed two-terminal graph gives either a primitive kernel or
a minimum nontrivial shore. In the latter case the strict three-terminal
inequality on that shore pays for the second ordinary reservation.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Shore Blocks Terminal
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p x a c : V} {S C : Finset V}
    {L : Exterior X V D} {d e : D}

namespace Minimal

theorem solve (h : Minimal G p x S) : Strict G p x := by
  have hne : proj S p ≠ proj S x := mt (same h.away).mp h.piece.distinct
  obtain ⟨I,inst,w,D,m,hw,ht,hb,hm,ho,hc⟩ := basic_pair h.connected h.sub hne
    ((h.ordinary h.away).trans h.piece.left)
  obtain ⟨n,hn,hodd,hnc⟩ := h.insertion hw ht hb hm ho
  let r := fun i => join G (m i) (n i)
  have hr (i) : Pattern G p x (D i) (r i) := h.pattern (hm i) (hn i) (hodd i)
  obtain ⟨u,v,hu,hv,hl⟩ := best_states w D (fun i => length (r i))
    (fun i => (hw i).le) ht hb
  refine ⟨r u,r v,(hr u).states.1 hu,(hr v).states.2 hv,hl.trans ?_⟩
  have he (i) : length (r i) = length (m i) + length (n i) :=
    h.length_join (hm i).toPhysical _
  have hsize : (Fintype.card (Outer S) : ℝ) + Fintype.card ↥S = Fintype.card V + (1:ℝ) := by
    norm_cast
    unfold Outer
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_coe,card_compl]
    have := card_le_univ S
    omega
  simp_rw [he,mul_add,sum_add_distrib]
  linarith

end Minimal

/-- Equation (3) on every simple subcubic two-terminal piece whose
completion is three-edge-connected after suppressing degree-two
vertices, provided at least one nonterminal is cubic. -/
theorem Piece.strict (h : Piece G p x) (hn : ∃ i, (neigh G i).card = 3) :
    Strict G p x := by
  rcases h.reduce hn with hs|⟨S,hs⟩
  · exact hs
  exact hs.solve

theorem KernelPiece.strict (h : KernelPiece G p x) : Strict G p x :=
  h.toPiece.strict h.noncycle

theorem Components.realizable (h : Components G p a C L.Effective)
    (ht : Triangles G C) (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (hc : Inner p a c) (he : L.Effective c) : Realizable G L p a d e :=
  h.two_sites ht hl ha hp hc he (fun _ _ _ _ hk => hk.strict)

/-- The two-site construction on the physical graph. No terminal-tour
inequalities, orientation data, or hypotheses about a suppressed graph
are required. -/
theorem section_eleven_full (hg : G.Connected) (hb : Bridgeless G) (hd : Subcubic G)
    (hpair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hactive : ∀ i ∈ C, (neigh G i).card = 2 → L.Effective i)
    (htri : Triangles G C)
    (haway : ∀ S : Finset V, p ∉ S → a ∉ S →
      ∀ i ∈ S, (neigh G i).card = 3 → Shore.d G S ≠ 2)
    (hne : p ≠ a) (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (he : ∃ i, Inner p a i ∧ L.Effective i) :
    Realizable G L p a d e :=
  section_eleven hg hb hd hpair hactive htri haway hne hl ha hp he
    (fun _ _ _ _ hk => hk.strict)

end Gap.Source
