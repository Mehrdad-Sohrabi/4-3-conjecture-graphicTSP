import Poly.UnlockAssembly

/-! # The physical weak law needs no labelled multigraph as additional input. -/
namespace Poly.Unlock.Basic
open GraphicTSP GraphicTSP.MGraph Finset Gap Gap.Shore Gap.Slots Gap.Labelled Gap.Links
open Gap.Separation Poly.Unlock.Seam Poly.Block Poly.Trim Poly.Repair
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {s t : Fin n}

theorem physical_graph (G : SimpleGraph (Fin n)) :
    Separation.graph (physical G) = G := by
  ext i j
  constructor
  · rintro ⟨_,e,he⟩
    have hh := (ordered G e).2
    change G.Adj ((physical G).a e) ((physical G).b e) at hh
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    exact hh.symm
  intro h
  exact ⟨h.ne,(labels G).full _ _ h⟩

theorem physical_degree (hg : ConnectedOn G univ 2) (v : Fin n) :
    (inc (physical G).a (physical G).b v).card = (neigh G v).card := by
  rw [← record_degree hg,inc,MGraph.deg]
  congr 1

theorem physical_basis (hg : ConnectedOn G univ 2) (hd : Subcubic G) (hst : s ≠ t)
    (hs : (neigh G s).card = 2) : Order.Basis (physical G) s t := by
  have hl (e) : (physical G).a e ≠ (physical G).b e := (ordered G e).2.ne
  have hn : 3 ≤ Fintype.card (Fin n) := by
    have hh := card_lt_univ_of_notMem (s:=neigh G s) (x:=s) (by simp)
    rw [hs] at hh;exact hh
  have hc : TwoConnected (Separation.graph (physical G)) := by
    rw [physical_graph];exact nonseparable hg hd
  exact ⟨hst,hl,hc.connected hn,(of_two hl hc hn).2,fun i => (physical_degree hg i).trans_le (hd i),
    (physical_degree hg s).trans_le hs.le⟩

theorem recover (z : Order.Row) :
    tourMatrix n (mat (ofSimpleGraph G) z.2) = Order.decoded (names G) z := by
  rw [mat_eq];rfl

theorem physical_pair (hg : ConnectedOn G univ 2) (hd : Subcubic G) (hst : s ≠ t)
    (hs : (neigh G s).card = 2) :
    let l := Order.roll (ofSimpleGraph G,s.val,t.val)
    ∃ z ∈ l, ∃ y ∈ l, Good G s t (mat (ofSimpleGraph G) z.2,mat (ofSimpleGraph G) y.2) 4 := by
  let d := names G
  let r := Order.base d s t
  let p := Kernel.weight (Order.label r)
  let f := Order.gen r
  have hp := Order.pricing d (physical_basis hg hd hst hs)
  obtain ⟨i,j,h₁,h₂,hl⟩ := Terminal.best_states p (fun i => (f i).1)
    (fun i => Gap.length (Order.decoded d (f i))) hp.pos hp.total hp.open_prob
  refine ⟨f i,Order.gen_mem r _,f j,Order.gen_mem r _,?_⟩
  have he := (hp.valid i).1 h₁
  have ho := (hp.valid j).2 h₂
  rw [physical_graph] at he ho
  simp only [Good,recover]
  refine ⟨he,ho,?_⟩
  have hh := hl.trans hp.price
  rw [Fintype.card_fin] at hh
  change Gap.length (Order.decoded d (f i)) + 2 * Gap.length (Order.decoded d (f j)) +
    (↑(4:ℕ):ℝ) ≤ _
  push_cast
  linarith

end Poly.Unlock.Basic
