import Poly.UnlockPhysical
import Poly.UnlockPrepare

/-! # A virtual incidence at a shared terminal -/
namespace Poly.Unlock.Bud
open GraphicTSP Finset Gap Gap.Shore Gap.Slots Gap.Labelled Gap.Links Gap.Separation Gap.Source
open Poly.Unlock.Seam Poly.Block Poly.Trim Poly.Repair
open scoped Classical
variable {n : ℕ} {X Y : SimpleGraph (Fin n)} {r c t : Fin n}

theorem basis (hxy : ∀ i j, Y.Adj i j ↔ X.Adj i j ∨ (i = r ∧ j = c) ∨ (i = c ∧ j = r))
    (hm : ¬X.Adj r c) (hg : TwoConnected Y) (hd : Subcubic Y)
    (hst : r ≠ t) (hs : (neigh Y r).card = 2) :
    Order.Basis (augmented X r c) r t := by
  let L := augmented X r c
  have hv : Y.Adj r c := (hxy _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have h₀ (e) : Y.Adj (L.a e) (L.b e) := by
    cases e with
    | none => exact hv
    | some e => exact (hxy _ _).mpr (.inl (ordered X e).2)
  have hl (e) : L.a e ≠ L.b e := (h₀ e).ne
  have he : Separation.graph L = Y := by
    ext i j
    constructor
    · rintro ⟨_,e,he⟩
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h₀ _
      exact (h₀ _).symm
    intro h
    refine ⟨h.ne,?_⟩
    rcases (hxy _ _).mp h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨e,he⟩ := (labels X).full _ _ h
      exact ⟨some e,he⟩
    · exact ⟨none,.inl ⟨rfl,rfl⟩⟩
    exact ⟨none,.inr ⟨rfl,rfl⟩⟩
  have hu (e f) (hh : L.joins e (L.a f) (L.b f)) : e = f := by
    cases e <;> cases f
    · rfl
    · rename_i f
      have ha := (ordered X f).2
      change (r = leftEnd X f ∧ c = rightEnd X f) ∨ (r = rightEnd X f ∧ c = leftEnd X f) at hh
      exact (hm (by rcases hh with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k];exact ha;exact ha.symm)).elim
    · rename_i e
      have ha := (ordered X e).2
      change (leftEnd X e = r ∧ rightEnd X e = c) ∨ (leftEnd X e = c ∧ rightEnd X e = r) at hh
      exact (hm (by rcases hh with ⟨h,k⟩|⟨h,k⟩ <;> rw [← h,← k];exact ha;exact ha.symm)).elim
    exact congrArg some ((labels X).unique _ _ hh)
  have hinc (i) : (inc L.a L.b i).card ≤ (neigh Y i).card := by
    let g := fun e => if L.a e = i then L.b e else L.a e
    apply card_le_card_of_injOn g
    · intro e he
      apply mem_neigh.mpr
      have hh := h₀ e
      have hs := hh.symm
      have hd := (mem_filter.mp he).2
      unfold g
      split <;> grind
    intro e he f hf hh
    apply hu
    have ha := (mem_filter.mp he).2
    have hb := (mem_filter.mp hf).2
    unfold g at hh
    unfold Ends.joins
    split_ifs at hh <;> grind
  have hn : 3 ≤ Fintype.card (Fin n) := by
    have hh := card_lt_univ_of_notMem (s:=neigh Y r) (x:=r) (by simp)
    rw [hs] at hh;exact hh
  have hc : TwoConnected (Separation.graph L) := by rw [he];exact hg
  exact ⟨hst,hl,hc.connected hn,(of_two hl hc hn).2,fun i => (hinc i).trans (hd i),
    (hinc r).trans hs.le⟩

end Poly.Unlock.Bud
