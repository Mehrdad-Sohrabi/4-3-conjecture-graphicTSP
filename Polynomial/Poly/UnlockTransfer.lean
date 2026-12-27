import Poly.UnlockAutomatic
import Gap.AdaptiveStrict

/-! # Reading a physical table on an arbitrary finite vertex type -/
namespace Poly.Unlock
open Finset Gap Gap.Adaptive Gap.Source Gap.Slots Gap.Shore Poly.Block Poly.Trim
open scoped Classical
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] (e : Fin n ≃ V)
    {G F : SimpleGraph V} {p a : V} {C : Finset V}

lemma d_names (G : SimpleGraph V) (S : Finset (Fin n)) :
    d (G.comap e) S = d G (S.map e.toEmbedding) := by
  have hm : m (G.comap e) = fun i j => m G (e i) (e j) := by
    funext i j
    simp [m]
  rw [d,d,hm,relabel_cut]

lemma deg_names (G : SimpleGraph V) (i : Fin n) :
    (neigh (G.comap e) i).card = (neigh G (e i)).card := by
  rw [← Shore.singleton,d_names,map_singleton,Shore.singleton]
  rfl

lemma orbit_names (F : SimpleGraph V) (i : Fin n) :
    (orbit (F.comap e) i).card = (orbit F (e i)).card := by
  let φ : (F.comap e) ≃g F := ⟨e,by intros; rfl⟩
  have hh : (orbit (F.comap e) i).map e.toEmbedding = orbit F (e i) := by
    ext v
    obtain ⟨j,rfl⟩ := e.surjective v
    simp only [mem_map_equiv,Equiv.symm_apply_apply,orbit_mem]
    exact (SimpleGraph.Iso.reachable_iff (φ:=φ) (u:=i) (v:=j)).symm
  rw [← hh,card_map]

lemma base_names (hb : ConnectedOn G univ 2) : ConnectedOn (G.comap e) univ 2 := by
  intro S i _ hi j _ hj
  rw [d_names]
  exact hb _ (e i) (mem_univ _) (by simpa) (e j) (mem_univ _) (by simpa)

lemma sub_names (hd : Subcubic G) : Subcubic (G.comap e) := by
  intro i
  change (neigh (G.comap e) i).card ≤ 3
  rw [deg_names]
  exact hd _

lemma noncycle_names (hc : ∃ i, (neigh G i).card = 3) :
    ∃ i, (neigh (G.comap e) i).card = 3 := by
  obtain ⟨i,hi⟩ := hc
  exact ⟨e.symm i,by rw [deg_names,e.apply_symm_apply,hi]⟩

lemma piece_names (h : Piece G p a) :
    Piece (G.comap e) (e.symm p) (e.symm a) := by
  refine ⟨e.symm.injective.ne h.distinct,base_names e h.base,sub_names e h.subcubic,
    by rw [deg_names,e.apply_symm_apply,h.left],by rw [deg_names,e.apply_symm_apply,h.right],?_⟩
  intro S hp ha i hi hd
  rw [d_names]
  rw [deg_names] at hd
  exact h.cuts _ (by simpa) (by simpa) (e i) (by simpa) hd

lemma mark_names (h : Gap.Adaptive.Marked G p a C F) :
    Gap.Adaptive.Marked (G.comap e) (e.symm p) (e.symm a) (C.map e.symm.toEmbedding)
      (F.comap e) := by
  have hm (i : Fin n) : i ∈ C.map e.symm.toEmbedding ↔ e i ∈ C := by simp
  refine ⟨base_names e h.base,sub_names e h.sub,e.symm.injective.ne h.distinct,
    noncycle_names e h.noncycle,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [deg_names] at hi
    exact (hm i).mpr (h.cubic _ hi)
  · intro i hi hp ha
    rw [deg_names]
    exact h.corners _ ((hm i).mp hi) (mt e.eq_symm_apply.mpr hp)
      (mt e.eq_symm_apply.mpr ha)
  · intro i j k hi hj hk
    exact (hm i).mpr (h.triangles _ _ _ hi hj hk)
  · intro S hp ha i hi hd
    rw [d_names]
    rw [deg_names] at hd
    exact h.away _ (by simpa) (by simpa) (e i) (by simpa) hd
  · exact fun _ _ he => h.host he
  · exact fun i j he => (hm i).mpr (h.red _ _ he)
  · intro i hi
    rw [deg_names];exact h.two _ ((hm i).mp hi)
  intro i hi
  rw [orbit_names];exact h.odd _ ((hm i).mp hi)

def back (B : Rows) (i j : V) := tourMatrix n B (e.symm i) (e.symm j)

def Table (G : SimpleGraph V) (p a : V) (z : Trim.Pair) :=
  Tour G (back e z.1) ∧ OpenTour G p a (back e z.2) ∧
    Gap.length (back e z.1) + 2*Gap.length (back e z.2) + 6 ≤ 4*(Fintype.card V : ℝ)

lemma table_names {z : Trim.Pair} (h : Good (G.comap e) (e.symm p) (e.symm a) z) :
    Table e G p a z := by
  have hd (B : Rows) (i : V) : Gap.deg (back e B) i = Gap.deg (tourMatrix n B) (e.symm i) :=
    e.symm.sum_comp (tourMatrix n B (e.symm i))
  have hl (B : Rows) : Gap.length (back e B) = Gap.length (tourMatrix n B) := by
    unfold back
    rw [Gap.length,Gap.length,relabel_total]
  obtain ⟨ht,ho,hs⟩ := h
  refine ⟨⟨fun i j => ht.symm _ _,?_,?_,?_⟩,⟨fun i j => ho.symm _ _,?_,?_,?_⟩,?_⟩
  · intro i j h
    exact ht.supp _ _ (by simpa)
  · intro i
    rw [hd];exact ht.even _
  · intro S hp hn
    unfold back
    rw [relabel_cut]
    exact ht.conn _ hp.map (relabel_proper _ hn)
  · intro i j h
    exact ho.supp _ _ (by simpa)
  · intro i
    rw [hd,ho.odd];simp
  · intro S hp hn
    unfold back
    rw [relabel_cut]
    exact ho.conn _ hp.map (relabel_proper _ hn)
  rw [hl,hl,← Fintype.card_congr e,Fintype.card_fin]
  simpa using hs

end Poly.Unlock
