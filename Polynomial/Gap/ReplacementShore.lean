import Gap.ReplacementMinimal

/-!
# Two-edge replacement in the original vertex type

Use membership in the chosen shore to name the two vertex types for
suppression. Reindex both resulting multigraphs back on the host.
-/
noncomputable section
namespace Gap.Replacement
open Finset Slots Sum
open scoped Classical

section Transport
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph X} (e : Y ≃ X) (m : Y → Y → ℕ)

def transport (i j : X) := m (e.symm i) (e.symm j)

omit [DecidableEq X] [DecidableEq Y] in
theorem transport_deg (i : X) : deg (transport e m) i = deg m (e.symm i) :=
  e.symm.sum_comp (m (e.symm i))

omit [DecidableEq X] [DecidableEq Y] in
theorem transport_length : length (transport e m) = length m := by
  simp only [length,transport_deg,e.symm.sum_comp (deg m)]

private theorem transport_connected
    (hc : ∀ A : Finset Y, A.Nonempty → A ≠ univ → 0 < cut m A)
    (S : Finset X) (hs : S.Nonempty) (hn : S ≠ univ) :
    0 < cut (transport e m) S := by
  let A := S.map e.symm.toEmbedding
  have hA : A ≠ univ := by
    intro ha
    apply hn
    apply eq_univ_of_forall
    intro i
    obtain ⟨j,hj,h⟩ := mem_map.mp (show e.symm i ∈ A by rw [ha]; simp)
    exact (e.symm.injective h) ▸ hj
  have he : Aᶜ = Sᶜ.map e.symm.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    simp [A]
  have ht := hc A hs.map hA
  rw [cut,he] at ht
  simpa only [A,sum_map,Equiv.coe_toEmbedding,transport,cut] using ht

theorem transport_strict {s t : Y}
    (h : ∃ c o, Tour (G.comap e) c ∧ OpenTour (G.comap e) s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card Y : ℝ) - 6) :
    ∃ c o, Tour G c ∧ OpenTour G (e s) (e t) o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card X : ℝ) - 6 := by
  obtain ⟨c,o,hc,ho,hl⟩ := h
  have supp (i j : X) (h : ¬ G.Adj i j) : ¬ (G.comap e).Adj (e.symm i) (e.symm j) := by
    change ¬ G.Adj (e (e.symm i)) (e (e.symm j))
    simpa
  refine ⟨transport e c,transport e o,
    ⟨fun _ _ => hc.symm _ _,fun i j h => hc.supp _ _ (supp i j h),
      fun i => by rw [transport_deg]; exact hc.even _,transport_connected _ _ hc.conn⟩,
    ⟨fun _ _ => ho.symm _ _,fun i j h => ho.supp _ _ (supp i j h),
      ?_,transport_connected _ _ ho.conn⟩,?_⟩
  · intro i
    rw [transport_deg,ho.odd,e.symm_apply_eq,e.symm_apply_eq]
  · rw [transport_length,transport_length,← Fintype.card_congr e]
    exact hl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem two_comap (hg : TwoConnected G) : TwoConnected (G.comap e) := by
  intro r S hr hs ho
  obtain ⟨w,hw,hw'⟩ := ho
  obtain ⟨x,hx,y,hy,hyr,hxy⟩ := hg (e r) (S.map e.toEmbedding) (by simpa)
    hs.map ⟨e w,by simpa,e.injective.ne hw'⟩
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  obtain ⟨j,rfl⟩ := e.surjective y
  exact ⟨i,hi,j,by simpa using hy,fun hj => hyr (congrArg e hj),hxy⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem deg_comap (G : SimpleGraph X) (i : Y) :
    (neigh (G.comap e) i).card ≤ (neigh G (e i)).card :=
  card_le_card_of_injOn e (fun _ hj => mem_neigh.mpr ((mem_neigh (U:=G.comap e) (i:=i)).mp hj)) e.injective.injOn
end Transport

variable {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    {a b u v s t : X}

/-- If a shore separated by two edges admits the strict bound, the
entire piece admits it for terminals on the other side. -/
theorem shore (hg : TwoConnected G) (hd : Subcubic G) (hst : s ≠ t)
    (hs : (neigh G s).card ≤ 2)
    (S : Finset X) (ha : a ∉ S) (hb : b ∉ S) (hu : u ∈ S) (hv : v ∈ S)
    (hs' : s ∉ S) (ht : t ∉ S) (huv : u ≠ v)
    (hl : G.Adj a u) (hr : G.Adj b v)
    (hcut : ∀ i ∉ S, ∀ j ∈ S, G.Adj i j → (i = a ∧ j = u) ∨ (i = b ∧ j = v))
    (hi : ∃ c o, Tour (G.comap (Subtype.val : ↥S → X)) c ∧
      OpenTour (G.comap (Subtype.val : ↥S → X)) ⟨u,hu⟩ ⟨v,hv⟩ o ∧
      length c + 2 * length o ≤ 4 * (S.card : ℝ) - 6) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card X : ℝ) - 6 := by
  let U := {i : X // i ∉ S}
  let e : U ⊕ ↥S ≃ X := (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ S))
  have h : Cut (G.comap e) ⟨a,ha⟩ ⟨b,hb⟩ ⟨u,hu⟩ ⟨v,hv⟩ := by
    refine ⟨hl,hr,?_,fun he => huv (congrArg Subtype.val he)⟩
    intro i j he
    rcases hcut _ i.property _ j.property he with h|h
    · exact Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩
    exact Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩
  apply transport_strict (s:=inl ⟨s,hs'⟩) (t:=inl ⟨t,ht⟩) e
  apply two_edge_cut (s:=⟨s,hs'⟩) (t:=⟨t,ht⟩) h (two_comap e hg) (fun he => hst (congrArg Subtype.val he))
    (fun i => (deg_comap e _ _).trans (hd _)) ((deg_comap e G (inl ⟨s,hs'⟩)).trans hs)
  rw [Fintype.card_coe]
  exact hi

end Gap.Replacement
