import Gap.EarAll
import Gap.AccountsRatio

/-! # A zero-defect cover without rings gives a full cycle system -/
namespace Gap.Cover
open Finset Slots Contraction
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Cover G)

lemma all_ordinary (hr : C.Ringless) (h0 : C.defect = 0) (k : C.Piece) :
    C.Ordinary k := by
  have hs := C.vacancies hr
  have hp : C.P = ∅ := card_eq_zero.mp (by omega)
  have hd (i : V) : (neigh C.units i).card = 2 := by
    have hh := single_le_sum (f:= fun v => 2 - (neigh C.units v).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := C.units_small i
    omega
  have he {i j : V} (h : C.units.Adj i j) : C.owner i = C.owner j := by
    by_contra hne
    obtain ⟨s,hthin,hi,hj⟩ := bridge (M:=C.packing) (.inl h) hne
    let A := univ.filter s
    have hi' : i ∈ A := mem_filter.mpr ⟨mem_univ _,hi⟩
    have hc : Forest.Closed (Lines.breakAt C.units i j) A := by
      intro a ha b hab
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      exact by_contra fun hb => hab.2.1 (hthin (.inl hab.1) (mem_filter.mp ha).2 hb (.inl h) hi hj)
    have hh := Lines.reconnect hi' (mem_neigh.mpr h) hc (fun i _ => hd i)
    exact hj (mem_filter.mp (hh i hi' j h)).2
  have hcl : Slots.Closed C.m (fiber k) := by
    intro i hi
    refine ⟨by rw [← C.neighbors]; exact hd i,?_⟩
    exact fun j hj => mem_fiber.mpr ((he (i:=i) (j:=j) hj).symm.trans (mem_fiber.mp hi))
  have hdis : Disjoint (fiber k) C.P := by simp [hp]
  exact ⟨hcl,hdis,C.ordinary _ hcl hdis⟩

theorem ringless_zero (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (hr : C.Ringless) (h0 : C.defect = 0) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) :=
  C.ordinary_tour hg hn (C.all_ordinary hr h0)

end
end Gap.Cover
