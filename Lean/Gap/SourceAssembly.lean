import Gap.SourceSharedAssembly

/-! One two-site member and arbitrary other ordered members. The
tripled price of the distinguished member is exactly its baseline.
All remaining hypotheses refer to the selected physical wiring. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
    (X : Wiring M G) {r z k : Member M} {v : V}

/-- Only plain members with two exits and no useful incoming route
need an extra allowance among the plain members. -/
def Neighbor (k : Member M) (R : Finset V) (n : ℕ) :=
  X.OrderedNeighbor k R n ∨
  (Contraction.Plain k ∧ X.Down k ∧ (X.outs k).card ≤ 2 ∧
    ((X.outs k).card = 2 → X.Through k ∨ 1 ≤ n) ∧
    ∃ u ∈ fiber k, (if X.outs k = ∅ then {u} else ∅) = R)

theorem neighbor (hs : Subcubic M) (hk : k ≠ z)
    {R : Finset V} {n : ℕ} (h : X.Neighbor k R n) : X.neighborPrice z k R n := by
  rcases h with ho|⟨hp,hd,hu,hx,u,hv,rfl⟩
  · exact X.ordered_neighbor hs hk ho
  exact X.plain_neighbor hk hp hd hu _ hv n hx

theorem assemble_shared (hs : Shared G X.a X.b (fiber z) X.level (base z)) (hz : z ≠ r)
    (n : Member M → ℕ) (hn : n z = 0)
    (h : ∀ k, k ≠ z → X.neighborPrice z k (if k = r then {v} else ∅) (n k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, n k : ℕ) := by
  let R (k : Member M) := if k = r then ({v} : Finset V) else ∅
  let price (k : Member M) := base k + 2 * (n k : ℝ) - 4 * (R k).card
  have he : price z = base z := by simp [price,R,hz,hn]
  have hh : Shared G X.a X.b (fiber z) X.level (price z) := by rwa [he]
  have hr (k) : R k ⊆ {v} := by unfold R;split <;> simp
  have hw := hh.combine (owner:=part M) (fun _ _ => mem_fiber) hr
    (by simp [R,hz]) (fun k _ hx _ hy => level_eq X k hx hy) (by
      intro k hk
      have ht := h k hk
      unfold neighborPrice at ht
      convert ht using 1)
  obtain ⟨t,ht,hb⟩ := hw
  have hc : ∑ k : Member M, base k = 4 * (Fintype.card V : ℝ) := by
    simp only [base,← mul_sum,← Nat.cast_sum,fiber,card_filter]
    rw [sum_comm]
    simp
  have hu : ∑ k, price k = 4 * (Fintype.card V : ℝ) + 2 * (∑ k, n k : ℕ) - 4 := by
    simp only [price,sum_sub_distrib,sum_add_distrib,hc,← mul_sum,← Nat.cast_sum]
    simp [R,apply_ite Finset.card]
  exact ⟨_,ht,by linarith⟩

theorem shared_tour (hsub : Subcubic M)
    (hs : Shared G X.a X.b (fiber z) X.level (base z)) (hz : z ≠ r)
    (n : Member M → ℕ) (hn : n z = 0)
    (h : ∀ k, k ≠ z → X.Neighbor k (if k = r then {v} else ∅) (n k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, n k : ℕ) :=
  X.assemble_shared hs hz n hn (v:=v) (fun k hk => X.neighbor hsub hk (h k hk))

end Gap.Ear.Wiring
