import Poly.UnlockBlend

/-! # Terminal tables on an induced side of a cut -/
namespace Poly.Unlock.Seam
open Finset Gap Gap.Adaptive Gap.Source Gap.Slots Gap.Shore Poly.Block Poly.Trim
open scoped Classical
variable {W : Type} [Fintype W] [DecidableEq W] {V : Type} [Fintype V] [DecidableEq V] (e : W ≃ V)
    {G F : SimpleGraph V} {p a : V} {C : Finset V}

lemma d_names (G : SimpleGraph V) (S : Finset (W)) :
    d (G.comap e) S = d G (S.map e.toEmbedding) := by
  have hm : m (G.comap e) = fun i j => m G (e i) (e j) := by
    funext i j
    simp [m]
  rw [d,d,hm,relabel_cut]

lemma deg_names (G : SimpleGraph V) (i : W) :
    (neigh (G.comap e) i).card = (neigh G (e i)).card := by
  rw [← Shore.singleton,d_names,map_singleton,Shore.singleton]
  rfl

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


structure Prepared (G : SimpleGraph V) (p a : V) : Prop extends Piece G p a where
  finish : (∃ i, (neigh G i).card = 3) ∨
    ((∀ i, (neigh G i).card = 2) ∧ G.Adj p a ∧ 4 ≤ Fintype.card V)

lemma Prepared.names (h : Prepared G p a) :
    Prepared (G.comap e) (e.symm p) (e.symm a) := by
  refine ⟨piece_names e h.toPiece,?_⟩
  rcases h.finish with hc | ⟨hd,ha,hn⟩
  · exact Or.inl (noncycle_names e hc)
  exact Or.inr ⟨fun i => by rw [deg_names,hd],by simpa using ha,by rwa [Fintype.card_congr e]⟩

lemma inside_good {n : ℕ} {X : SimpleGraph (Fin n)} {A : Rows} {s t : Fin n}
    (ha : Codes A X) (h : Prepared X s t) :
    Good X s t (inner (A,s.val,t.val)) := by
  apply choose_spec ha
  rcases h.finish with hc | ⟨hd,he,hn⟩
  · exact ⟨_,List.mem_cons_self,piece_spec ha h.toPiece hc⟩
  exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,
    cycle_spec ha ha le_rfl he h.right h.base hd (by simpa using hn)⟩

end Poly.Unlock.Seam
