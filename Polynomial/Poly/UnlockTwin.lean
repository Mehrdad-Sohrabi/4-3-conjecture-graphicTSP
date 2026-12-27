import Poly.UnlockAutomatic
import Poly.RedCut
import Poly.CutSimple
import Gap.AdaptiveSmallCuts

/-! # A physical separation certificate for the computed dummy-edge run -/
namespace Poly.Unlock
open Gap Gap.Adaptive
open Finset GraphicTSP Obstruction Peripheral Flexible Policy Labelled Terminal Source Source.Chains Slots Shore
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G H : SimpleGraph V}
    {p x : V} {U : Finset ℕ} {J : MGraph} {i j : ℕ} {e f : J.Edge}

lemma pair_inside (h : Cut.Kernel J) (hu : Cut.Proper J U)
    (he : (Cut.delta J U).card = 2) (hn : ¬ ∃ X, Cut.Block J X) :
    ∃ T ⊆ U, Cut.Proper J T ∧ (Cut.delta J T).card = 2 ∧ T.card = 2 := by
  by_contra! hh
  obtain ⟨X,_,hx⟩ := Cut.block_inside h hu he fun T ht hv he' => by
    have := Cut.pair_large h hv he'
    have := hh T ht hv he'
    omega
  exact hn ⟨X,hx⟩

lemma twin_of_no_block (P : Chains G (Core G p x) E)
    (hv : Policy.Valid P.edge) (hc : ConnectedOn G univ 2)
    (hs : 3 ≤ P.closed.graph.verts.toFinset.card)
    (hn : ¬ ∃ X, Cut.Block P.closed.graph X) : Twin G p x := by
  let J := P.closed.graph
  have h : Cut.Kernel J := Red.kernel_of_valid hv
  have hl : 3 ≤ J.card := by rw [List.toFinset_card_of_nodup h.wf.nodup] at hs;exact hs
  have h' : ¬ Cut.Strong J 3 := fun h₃ => hn ⟨_,Cut.strong_block h hl h₃⟩
  unfold Cut.Strong at h'
  push Not at h'
  obtain ⟨U,hu,hδ⟩ := h'
  have he : (Cut.delta J U).card = 2 := by have := h.strong _ hu;omega
  obtain ⟨S,hs,hs',heS,hs₂⟩ := pair_inside h hu he hn
  have ht : Cut.Proper J (J.verts.toFinset \ U) := by
    obtain ⟨hu,⟨i,hi⟩,j,hj,ho⟩ := hu
    exact ⟨sdiff_subset,⟨j,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hj,ho⟩⟩,i,
      List.mem_toFinset.mp (hu hi), fun h => (mem_sdiff.mp h).2 hi⟩
  obtain ⟨T,ht,ht',heT,ht₂⟩ := pair_inside h ht (by rw [Cut.complement h.wf,he]) hn
  rw [Red.delta_eq_boundary] at heS heT
  refine ⟨_,_,Small.physical P hv hs'.1 hs₂ hs'.2.2 heS.le hc,
    Small.physical P hv ht'.1 ht₂ ht'.2.2 heT.le hc,disjoint_left.mpr ?_⟩
  intro w hw hw'
  exact (mem_sdiff.mp (ht (mem_toList.mp ((P.lifted _ w).mp hw')))).2
    (hs (mem_toList.mp ((P.lifted _ w).mp hw)))

open Poly.Trim Poly.Block
variable {n : ℕ} {A : Rows} {G : SimpleGraph (Fin n)} {p x : Fin n}

lemma intact_trial (ha : Codes A G) (hc : ConnectedOn G univ 2) (hd : Subcubic G) (hne : p ≠ x)
    (h₁ : (neigh G p).card = 2) (h₂ : (neigh G x).card = 2) {r : ℕ → Fin n} {k : ℕ}
    (h : Intact G p x r k) : Good G p x (trial (A,p.val,x.val)) := by
  obtain ⟨E,inst,⟨P⟩⟩ := build_chains (K:=Core G p x) hc hd hne h₁ (.inl rfl)
    (.inr (.inl rfl)) (fun _ he => Or.inr (Or.inr he))
  have hv := Protected.valid P (Protected.regular P hne h₁ h₂) hc
  have hex : ∃ X, Cut.Block P.closed.graph X := by
    by_contra hn
    obtain ⟨f,hf⟩ := Cut.bipartite (Red.kernel_of_valid hv) hn
    exact h.impossible P hf
  obtain ⟨X,hx⟩ := hex
  obtain ⟨S,hs,hr⟩ := pull P hx
  exact trial_spec ha hc hd hne h₁ h₂ hs hr

lemma no_twin_trial (ha : Codes A G) (hc : ConnectedOn G univ 2) (hd : Subcubic G) (hne : p ≠ x)
    (h₁ : (neigh G p).card = 2) (h₂ : (neigh G x).card = 2)
    (h₃ : ∃ i, (neigh G i).card = 3) (hn : ¬Twin G p x) :
    Good G p x (trial (A,p.val,x.val)) := by
  obtain ⟨E,inst,⟨P⟩⟩ := build_chains (K:=Core G p x) hc hd hne h₁ (.inl rfl)
    (.inr (.inl rfl)) (fun _ he => Or.inr (Or.inr he))
  have hg := Protected.regular P hne h₁ h₂
  have hv := Protected.valid P hg hc
  have hs : 3 ≤ P.closed.graph.verts.toFinset.card := by
    obtain ⟨i,hi⟩ := h₃
    have hip : i ≠ p := by rintro rfl; omega
    have hix : i ≠ x := by rintro rfl; omega
    let u := (⟨i,.inr (.inr hi)⟩ : Node (Core G p x))
    let T := ({u,start G p x,stop G p x} : Finset (Node (Core G p x)))
    have hh : T.card = 3 := by
      have hp : u ≠ start G p x := fun e => hip (congrArg Subtype.val e)
      have hx : u ≠ stop G p x := fun e => hix (congrArg Subtype.val e)
      have hpx : start G p x ≠ stop G p x := fun e => hne (congrArg Subtype.val e)
      simp [T,hp,hx,hpx]
    rw [← hh]
    exact card_le_card_of_injOn Pack.key (fun v _ =>
      List.mem_toFinset.mpr (P.closed.mem v)) Pack.inj.injOn
  have hex : ∃ X, Cut.Block P.closed.graph X := by
    by_contra hb
    exact hn (twin_of_no_block P hv hc hs hb)
  obtain ⟨X,hx⟩ := hex
  obtain ⟨S,hS,hr⟩ := pull P hx
  exact trial_spec ha hc hd hne h₁ h₂ hS hr

end Poly.Unlock
