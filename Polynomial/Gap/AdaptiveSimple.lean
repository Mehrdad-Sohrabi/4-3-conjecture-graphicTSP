import Gap.AdaptiveChains

/-! # Pair deletion and strict bounds from static paths

At a simple primitive cubic kernel a two-edge cut is impossible.
Moving an endpoint across it would give a smaller cut or a star
containing two of the original endpoint's edges.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Terminal
open scoped Classical
noncomputable section

variable {J : MGraph}

def SimpleStars (J : MGraph) : Prop :=
  ∀ u v, u ≠ v → ∀ e f, J.Incident e u → J.Incident e v →
    J.Incident f u → J.Incident f v → e = f

theorem Primitive.pair_link (h : Primitive J) (hs : SimpleStars J) (b d i : J.Edge) :
    J.Linked (fun e => e ≠ b ∧ e ≠ d) (J.ends i).1 (J.ends i).2 := by
  by_contra hn
  let R := J.Linked (fun e => e ≠ b ∧ e ≠ d)
  let u := (J.ends i).1
  have hu : u ∈ J.verts := h.wf.fst_mem i
  let S := J.verts.toFinset.filter (R u)
  let T := S.erase u
  have hm (v) (hv : v ∈ J.verts) : v ∈ S ↔ R u v := by simp [S,hv]
  let C := univ.filter (Crosses J S.toList)
  have hi : i ∈ C := by
    have hh : R u u := MGraph.Linked.refl _ _
    simpa only [C,mem_filter,mem_univ,true_and,Crosses,mem_toList,hm _ (h.wf.fst_mem i),hm _ (h.wf.snd_mem i)]
      using (show R u (J.ends i).1 ↔ ¬R u (J.ends i).2 from iff_of_true hh hn)
  have hC : C ⊆ {b,d} := by
    intro e he
    by_contra hnd
    simp only [mem_insert,mem_singleton,not_or] at hnd
    have hl : R (J.ends e).1 (J.ends e).2 := MGraph.linked_ends hnd
    have hr : R u (J.ends e).1 ↔ R u (J.ends e).2 :=
      ⟨fun h' => h'.trans hl,fun h' => h'.trans hl.symm⟩
    have hh := (mem_filter.mp he).2
    simp only [Crosses,mem_toList,hm _ (h.wf.fst_mem e),hm _ (h.wf.snd_mem e)] at hh
    tauto
  have hodd (A : Finset ℕ) (ha : A ⊆ J.verts.toFinset) (ho : Odd A.card)
      (hle : (univ.filter (Crosses J A.toList)).card ≤ 3) :
      ∃ v ∈ J.verts, ∀ e, Crosses J A.toList e ↔ J.Incident e v := by
    have hh : IsOddSet J A.toList := ⟨nodup_toList _,
      fun _ h' => List.mem_toFinset.mp (ha (mem_toList.mp h')),by simpa using ho⟩
    exact (h.oddCut _ hh).resolve_left (by omega)
  have hc : C.card ≤ 2 := (card_le_card hC).trans (card_le_two)
  have hS : S ⊆ J.verts.toFinset := filter_subset _ _
  have hT : Odd T.card := by
    have hh : T.card = S.card - 1 := card_erase_of_mem ((hm _ hu).mpr (MGraph.Linked.refl _ _))
    have hp : 0 < S.card := card_pos.mpr ⟨u,(hm _ hu).mpr (MGraph.Linked.refl _ _)⟩
    by_contra ht
    obtain ⟨v,hv,he⟩ := hodd S hS (by rw [Nat.odd_iff] at *; omega) (by unfold C at hc; omega)
    have hh' : C.card = 3 := (congrArg card (filter_congr fun e _ => he e)).trans (h.cubic v hv)
    omega
  let A := univ.filter (fun e => J.Incident e u)
  have ai : i ∈ A := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  have ac : A.card = 3 := h.cubic _ hu
  let D := univ.filter (Crosses J T.toList)
  have changeCut (e) : e ∈ D ↔ (e ∈ A ↔ e ∉ C) := by
    have hh : u ∈ S := (hm _ hu).mpr (MGraph.Linked.refl _ _)
    have hn' := h.wf.fst_ne_snd e
    simp only [D,A,C,T,mem_filter,mem_univ,true_and,Crosses,mem_toList,mem_erase,MGraph.Incident]
    grind
  have hD : D ⊆ A.erase i ∪ C.erase i := by
    intro e he
    rw [changeCut] at he
    simp only [mem_union,mem_erase]
    grind
  have hd : D.card ≤ 3 := by
    have ha := (card_le_card hD).trans (card_union_le _ _)
    rw [card_erase_of_mem ai,card_erase_of_mem hi] at ha
    omega
  obtain ⟨v,hv,he⟩ := hodd T ((erase_subset _ _).trans hS) hT hd
  have hD' : D.card = 3 := (congrArg card (filter_congr fun e _ => he e)).trans (h.cubic v hv)
  have hsub : A.erase i ⊆ D := by
    have ha := card_union_le (A.erase i) (C.erase i)
    rw [card_erase_of_mem ai,card_erase_of_mem hi] at ha
    rw [eq_of_subset_of_card_le hD (by omega)]
    exact subset_union_left
  have hvu : u ≠ v := by
    rintro rfl
    have hh : i ∈ D := mem_filter.mpr ⟨mem_univ _,(he i).mpr (mem_filter.mp ai).2⟩
    exact ((changeCut i).mp hh).mp ai hi
  have hh : 1 < (A.erase i).card := by rw [card_erase_of_mem ai,ac]; decide
  obtain ⟨e,he',f,hf',hne⟩ := one_lt_card.mp hh
  have both (g) (hg : g ∈ A.erase i) : J.Incident g u ∧ J.Incident g v :=
    ⟨(mem_filter.mp (mem_erase.mp hg).2).2,(he g).mp (mem_filter.mp (hsub hg)).2⟩
  exact hne (hs u v hvu e f (both _ he').1 (both _ he').2 (both _ hf').1 (both _ hf').2)


/-- Static local information at the second vertex on the first path. -/
def SecondSpare (b d : J.Edge) : Prop :=
  b ≠ d ∧ ∃ u v w, J.Incident b u ∧ J.Incident d w ∧
    (∃ e, e ≠ b ∧ e ≠ d ∧ Joins e u v) ∧
    (∃ e, e ≠ b ∧ e ≠ d ∧ Joins e v w)

theorem SecondSpare.second {b d : J.Edge} (h : SecondSpare b d)
    (hp : Primitive J) (hs : SimpleStars J) : Second b d :=
  ⟨h.1,hp.pair_link hs _ _ _,hp.pair_link hs _ _ _,h.2⟩

namespace Levels.Paths
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
variable {s r t : V} {L : Levels G t E} {φ : E → J.Edge}
variable (P : Paths L) (K : Turns L J φ)

include P in
/-- The strict two-terminal bound for either cycle parity. The second path
is used at just one fixed point, and no matching data are required. -/
theorem two_terminal_chain_parity (h : Primitive J) (hs : SimpleStars J)
    {b : J.Edge} (ha : TwoStars L φ s b) (he : ChainParity (aug φ b))
    (hc : Rim K.C b) (u : L.At L.top) (v : L.At L.bottom)
    (hu : SecondSpare b (K.C u).spare) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  Adaptive.two_terminal_chain_parity (A := (P.expand K).variations K) h
    ((P.expand K).two_completion K ha) he hc u v (hu.second h hs)

include P in
/-- The analogous strict three-terminal inequality for a hub completion. -/
theorem three_terminal_chain_parity (h : Primitive J) (hs : SimpleStars J)
    {spoke : Fin 3 → J.Edge} (ha : ThreeStars L φ s r spoke)
    (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) (he : ChainParity (Sum.elim φ spoke))
    (hc : Rim K.C (spoke 2)) (u : L.At L.top) (v : L.At L.bottom)
    (hu : SecondSpare (spoke 2) (K.C u).spare) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  Adaptive.three_terminal_chain_parity (A := (P.expand K).variations K) h
    ((P.expand K).three_completion K ha) hsr hst hrt he hc u v (hu.second h hs)

end Levels.Paths
end
end Gap.Adaptive
