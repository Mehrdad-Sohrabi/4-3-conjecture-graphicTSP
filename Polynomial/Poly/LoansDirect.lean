import Poly.SortedHybrid
import Poly.MarkAdjacent

/-! # Using the balanced ear prices even when the algorithm has chosen direct rules -/
namespace Poly.Layout.Physical.Loans
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire} {v : Fin n}

noncomputable def adjustment (X : Wiring C.packing G) (r k : C.Piece) : ℝ :=
  if k ≠ r ∧ C.Ordinary k then Mandate.rate X k - base k else 0

noncomputable def invoice (X : Wiring C.packing G) (r k : C.Piece) :=
  limit r k + adjustment X r k

theorem pool (hb : Mandate.Balanced X ({r} : Finset C.Piece)ᶜ) :
    ∑ k, invoice X r k ≤ 4 * ((n : ℝ) - 1) + 2 * C.defect := by
  have hs : ∑ k, adjustment X r k ≤ 0 := by
    unfold adjustment
    rw [← sum_filter, sum_sub_distrib,sub_nonpos]
    have he : (univ.filter (fun k => k ≠ r ∧ C.Ordinary k)) =
        (({r} : Finset C.Piece)ᶜ.filter C.Ordinary) := by
      ext k
      simp
    rw [he]
    exact hb.2.2
  unfold invoice
  rw [sum_add_distrib]
  exact (add_le_of_nonpos_right hs).trans (total_limit r)

theorem low (hm : Mandate.rate X k < base k) :
    Mandate.rate X k = base k - 1 ∧
      (Mandate.Price X k false (base k - 1) ∨ Mandate.Terminal X k (base k - 1)) := by
  unfold Mandate.rate at hm ⊢
  split
  · rename_i h
    refine ⟨rfl,?_⟩
    rcases h with h|⟨ha,_⟩|h|⟨_,ha⟩
    · exact .inl h
    · linarith
    · exact .inr h
    · linarith
  rename_i h
  rw [ite_eq_right h] at hm
  split at hm <;> linarith

theorem mode_mono {R : Finset (Fin n)} {c b : ℝ} {U : List ℕ}
    (hp : Mode d U X k R c P) (hc : c ≤ b) : Mode d U X k R b P := by
  unfold Mode at hp ⊢
  split
  · rename_i hh
    rw [ite_eq_left hh] at hp
    obtain ⟨a,z,e,f,hf,hs⟩ := hp
    exact ⟨a,z,e,f,hf,hs.trans hc⟩
  rename_i hh
  rw [ite_eq_right hh] at hp
  exact Rule.mono hp hc

theorem discount (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (hp : LocalPlan h hw r P) (he : k ≠ r) (hk : C.Ordinary k)
    (hx : Mandate.Price X k false (base k - 1)) :
    Mode d (switches (job d C r) w) X k ∅ (base k - 1) P := by
  have hf : name d C k ∉ declined (job d C r) w := by
    intro hd
    apply skipped h hw ho hd
    simpa [he,limit] using Mandate.round_bill hx (Gap.Ear.not_plain hk) (by linarith)
  have hs : name d C k ∉ switches (job d C r) w := fun hh =>
    hf ((switch_iff h hw (ho k)).mp hh).2.1
  have hx' : Mandate.Price X k (decide (k = r)) (base k - 1) := by simpa [he] using hx
  obtain ⟨_,u,hu,hr⟩ := (tape h hw).cover_rule (fits h hw ho k) hx' (hp.2 k hf)
  rw [Mode,ite_eq_right hs]
  simp only [decide_eq_true_eq,ite_eq_right he] at hr
  intro I hi p B
  exact hr p B

theorem invoice_floor (hk : k ≠ r) : base k - 1 ≤ invoice X r k := by
  have hm : base k - 1 ≤ Mandate.rate X k := by unfold Mandate.rate; split_ifs <;> linarith
  have ha := Nat.cast_nonneg (α:=ℝ) (C.allowance k)
  simp only [invoice,adjustment,limit,ite_eq_right hk]
  split <;> linarith

theorem ordinary_floor (he : k ≠ r) (ho : C.Ordinary k) :
    Mandate.rate X k ≤ invoice X r k := by
  have ha := Nat.cast_nonneg (α:=ℝ) (C.allowance k)
  simp only [invoice,adjustment,limit,ite_eq_right he,ite_eq_left (And.intro he ho)]
  linarith

end Poly.Layout.Physical.Loans
