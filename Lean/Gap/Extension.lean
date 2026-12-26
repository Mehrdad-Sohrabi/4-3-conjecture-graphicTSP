import Gap.Sharp
import Gap.Connected

/-! # A vertex of arbitrary degree can absorb all incoming edges

The root of the order never pays for an exit. This extends the sharp ratio
to graphs with at most one vertex of degree greater than three, and also
to hosts with a two-connected spanning subgraph of this kind.
-/
open Finset
open scoped Classical
noncomputable section
namespace Gap

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {x : V → V → ℝ}

omit [DecidableEq V] in
theorem OneHigh.part (h : OneHigh G) (A : Finset V) : OneHigh (Blocks.part G A) := by
  have le (v : A) : (univ.filter (fun w => (Blocks.part G A).Adj v w)).card ≤
      (univ.filter (fun w => G.Adj v.val w)).card := by
    apply card_le_card_of_injOn (fun w : ↥A => w.val)
    · exact fun _ hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
    · exact fun _ _ _ _ he => Subtype.ext he
  intro i j hi hj
  exact Subtype.ext (h _ _ (hi.trans_le (le i)) (hj.trans_le (le j)))

theorem Tour.mono {t : V → V → ℕ} (ht : Tour H t) (hg : H ≤ G) : Tour G t :=
  ⟨ht.symm,fun i j hij => ht.supp i j (fun ha => hij (hg ha)),ht.even,ht.conn⟩

theorem oneHigh_tour (hn : 2 ≤ Fintype.card V) (hx : Feasible G x) (hd : OneHigh G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 2 ∧
      (¬ TwoConnected G → 3 * length t ≤ 4 * cost x - 4) := by
  refine Blocks.all_orders OneHigh OneHigh.part ?_ _ rfl hn hx hd
  intro W _ _ H y hw hH hy hp
  obtain ⟨t,ht,hc⟩ := oneHigh_block H hw hH hp
  exact ⟨t,ht,by linarith [hy.card_le (by omega)]⟩

def HasSpanningBlock (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ TwoConnected H ∧ OneHigh H

def SparseClass (G : SimpleGraph V) : Prop := OneHigh G ∨ HasSpanningBlock G

theorem spanning_tour (hn : 4 ≤ Fintype.card V) (hs : HasSpanningBlock G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) - 2 := by
  obtain ⟨H,hg,hH,hd⟩ := hs
  obtain ⟨t,ht,hc⟩ := oneHigh_block H hn hH hd
  exact ⟨t,ht.mono hg,hc⟩

theorem sparse_tour (hn : 4 ≤ Fintype.card V) (hx : Feasible G x) (hd : SparseClass G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 2 := by
  rcases hd with h|h
  · obtain ⟨t,ht,hle,_⟩ := oneHigh_tour (by omega) hx h
    exact ⟨t,ht,hle⟩
  · obtain ⟨t,ht,hle⟩ := spanning_tour hn h
    exact ⟨t,ht,by linarith [hx.card_le (by omega)]⟩

theorem sparse_ratio : integralityRatio SparseClass = 4 / 3 := by
  apply integralityRatio_eq
  · intro W _ _ H y hn hy hH
    obtain ⟨t,ht,hc⟩ := sparse_tour hn hy hH
    exact ⟨t,ht,by linarith⟩
  · intro r hr
    exact Theta.subcubic_lower_bound fun H y hn hy hd => hr H y hn hy (Or.inl hd.oneHigh)

theorem oneHigh_ratio : integralityRatio OneHigh = 4 / 3 := by
  apply integralityRatio_eq
  · intro W _ _ H y hn hy hH
    obtain ⟨t,ht,hc,_⟩ := oneHigh_tour (by omega) hy hH
    exact ⟨t,ht,by linarith⟩
  · intro r hr
    exact Theta.subcubic_lower_bound fun H y hn hy hd => hr H y hn hy hd.oneHigh

theorem spanning_floor (hn : 4 ≤ Fintype.card V) (hs : HasSpanningBlock G)
    (h : (Fintype.card V : ℝ) + 1 / 2 ≤ LP G) :
    tsp G ≤ (⌊4 * (LP G - 1) / 3⌋ : ℤ) := by
  obtain ⟨t,ht,hc⟩ := spanning_tour hn hs
  exact ht.tsp_le.trans (ht.le_floor (by linarith))

end Gap
