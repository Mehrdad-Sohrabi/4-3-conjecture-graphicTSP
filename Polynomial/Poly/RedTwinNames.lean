import Poly.RedTwinLaw

/-! # From the recorded graph to the abstract cubic source lottery -/
namespace Poly.Unlock.RedTwin
open GraphicTSP Finset Poly.Outer Poly.Coupling.Source Poly.Unlock.Seam
open Gap Gap.Links Gap.Labelled Gap.Separation Gap.Terminal Gap.Shore Gap.Slots
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (e : Fin n ≃ V)
  (G : SimpleGraph V) {s t : V}

noncomputable def lift : Ends V (ofSimpleGraph (G.comap e)).Edge :=
  ⟨fun i => e (leftEnd (G.comap e) i),fun i => e (rightEnd (G.comap e) i)⟩

noncomputable def address :
    Encoding (lift e G).a (lift e G).b (ofSimpleGraph (G.comap e)) where
  name := ⟨coords e,fun _ _ h => e.symm.injective (Fin.ext h)⟩
  idx := Equiv.refl _
  nodup := (wf_ofSimpleGraph _).nodup
  vertices := by
    intro i
    change i ∈ List.range n ↔ ∃ v, (e.symm v).val = i
    rw [List.mem_range]
    exact ⟨fun h => ⟨e ⟨i,h⟩,by simp⟩,by rintro ⟨v,rfl⟩;exact (e.symm v).isLt⟩
  ends := by
    intro i
    change _ = (coords e (e (leftEnd (G.comap e) i)),coords e (e (rightEnd (G.comap e) i)))
    simp only [coords,e.symm_apply_apply]
    rfl

theorem lift_graph : Separation.graph (lift e G) = G := by
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  change _ ↔ (G.comap e).Adj i j
  have he := congrArg (fun H : SimpleGraph (Fin n) => H.Adj i j) (Basic.physical_graph (G.comap e))
  suffices (Separation.graph (lift e G)).Adj (e i) (e j) ↔
      (Separation.graph (physical (G.comap e))).Adj i j from this.trans (iff_of_eq he)
  change (e i ≠ e j ∧ ∃ k, (lift e G).joins k (e i) (e j)) ↔
    (i ≠ j ∧ ∃ k, (physical (G.comap e)).joins k i j)
  simp [lift,physical,Ends.joins]

theorem lift_degree (hg : ConnectedOn G univ 2) (i : V) :
    (inc (lift e G).a (lift e G).b i).card = (neigh G i).card := by
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [← deg_names e,← Basic.physical_degree (base_names e hg)]
  congr 1
  ext k
  unfold inc
  rw [mem_filter,mem_filter]
  simp only [lift,physical,e.apply_eq_iff_eq]

theorem basis (hg : ConnectedOn G univ 2) (hd : Subcubic G) (hst : s ≠ t)
    (hs : (neigh G s).card = 3) : Basis G (lift e G) s t := by
  have hl (i) : (lift e G).a i ≠ (lift e G).b i := e.injective.ne (ordered (G.comap e) i).2.ne
  have hn : 3 ≤ Fintype.card V := by
    have hh := card_lt_univ_of_notMem (s:=neigh G s) (x:=s) (by simp)
    rw [hs] at hh;omega
  have hc : TwoConnected (Separation.graph (lift e G)) := by
    rw [lift_graph];exact nonseparable hg hd
  refine ⟨hst,hl,hc.connected hn,(of_two hl hc hn).2,fun i => (lift_degree e G hg i).trans_le (hd i),
    (lift_degree e G hg s).trans hs,lift_graph e G,?_⟩
  intro i j h
  apply (labels (G.comap e)).unique
  simpa [lift,Ends.joins,labels] using h

theorem read_row (z : Order.Row) :
    back e (Basic.convertRows (ofSimpleGraph (G.comap e)) z) = Order.decoded (address e G) z := by
  funext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [back,Basic.convertRows,e.symm_apply_apply,Basic.recover,
    Order.decoded,matrix,lift,physical,e.apply_eq_iff_eq]
  rfl

end Poly.Unlock.RedTwin
