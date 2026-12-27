import Poly.UnlockPhysical
import Poly.UnlockBlendTime
import Poly.UnlockWeakRead

/-! # Explicit weak table for a bridgeless subcubic graph with a thin outlet -/
namespace Poly.Unlock.Basic
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Poly.PrismCost Poly.Coupling.Source Poly.Repair Poly.Unlock.Seam
open Finset Gap Gap.Slots Gap.Shore
open scoped Classical

def query (r : Route) : Duo := (graph r.1,r.2)
def convertRows (G : MGraph) (z : Order.Row) := mat G z.2
def pairsFor (p : Duo) := crossPairs ((Order.roll p).map (convertRows p.1))
def weak (r : Route) := weakSelect (r,pairsFor (query r))

theorem query_time : ComputableInPolyTime query ERoute encDuo :=
  (graph_time.comp (fst _ _)).prod (snd _ _)

theorem convert_time : ComputableInPolyTime (fun x : MGraph × Order.Row => convertRows x.1 x.2)
    (encPair encMGraph Order.ER) ER :=
  mat_time.comp ((fst _ _).prod (snd _ _).snd')

theorem pairs_by_time {f : Duo → List Order.Row} (hf : ComputableInPolyTime f encDuo Order.EL) :
    ComputableInPolyTime (fun p : Duo => crossPairs ((f p).map (convertRows p.1))) encDuo EM :=
  crossPairs_time.comp (mapWithInput (f:=fun p : Duo => convertRows p.1) hf
    (convert_time.comp ((fst encDuo Order.ER).fst'.prod (snd _ _))))

theorem pairs_time : ComputableInPolyTime pairsFor encDuo EM := pairs_by_time Order.roll_time

theorem weak_by_time {f : Duo → List Trim.Pair} {g : Route → Duo}
    (hf : ComputableInPolyTime f encDuo EM) (hg : ComputableInPolyTime g ERoute encDuo) :
    ComputableInPolyTime (fun r => weakSelect (r,f (g r))) ERoute Trim.EP :=
  weakSelect_time.comp (id'.prod (hf.comp hg))

theorem weak_time : ComputableInPolyTime weak ERoute Trim.EP :=
  weak_by_time pairs_time query_time

variable {n : ℕ} {A : Rows} {G : SimpleGraph (Fin n)} {s t : Fin n}

theorem weak_answer (ha : Codes A G) (hg : ConnectedOn G univ 2) (hd : Subcubic G)
    (hst : s ≠ t) (hs : (neigh G s).card = 2) :
    Good G s t (weak (A,s.val,t.val)) 4 := by
  apply weakSelect_spec ha
  obtain ⟨x,hx,y,hy,hb⟩ := physical_pair hg hd hst hs
  simp only [pairsFor,query,graph_eq ha]
  exact ⟨_,cross_mem (convertRows (ofSimpleGraph G)) hx hy,hb⟩

variable {V : Type} [Fintype V] [DecidableEq V] (e : Fin n ≃ V)
def WeakTable (G : SimpleGraph V) (s t : V) (z : Trim.Pair) :=
  Gap.Tour G (back e z.1) ∧ Gap.OpenTour G s t (back e z.2) ∧
    Gap.length (back e z.1) + 2*Gap.length (back e z.2) + 4 ≤ 4*(Fintype.card V : ℝ)

lemma weak_table_names {G : SimpleGraph V} {p a : V} {z : Trim.Pair} (h : Good (G.comap e) (e.symm p) (e.symm a) z 4) :
    WeakTable e G p a z := by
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

theorem weak_machine :
    RunsInPolyTime ERoute Trim.EP weak ∧
    ∀ {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] (f : Fin n ≃ V)
      {A : Rows} {G : SimpleGraph V} {s t : V},
      Codes A (G.comap f) → ConnectedOn G univ 2 → Subcubic G → s ≠ t →
      (neigh G s).card = 2 → WeakTable f G s t (weak (A,coords f s,coords f t)) := by
  refine ⟨runsInPolyTime_of_computableInPolyTime weak_time,?_⟩
  intro n V _ _ f A G s t ha hg hd hst hs
  have h := weak_answer ha (base_names f hg) (sub_names f hd) (f.symm.injective.ne hst)
    (by rw [deg_names,f.apply_symm_apply,hs])
  exact weak_table_names f h

end Poly.Unlock.Basic
