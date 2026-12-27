import Poly.SortedHybrid
import Poly.WeaveSignals
import Poly.MarkFullRim

/-! # Verified terminal prices on adjacent active vertices in the packing cycle -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire} {v : Fin n} {c : ℝ}
    {a b : ↥(fiber k)}
open Poly.Weave Poly.Kernel Gap.Ear.Wiring

theorem cycle_service (X : Wiring C.packing G) (ho : C.Ordinary k) (ha : (Contraction.inside k).Adj a b) :
    Unlock.Seam.Serves (Contraction.inside k) a b := by
  apply Unlock.Seam.prepared
  have hd := Mandate.ordinary_degree ho
  have hm : Subcubic (Contraction.inside k) := Subcubic.part (show Subcubic C.packing from C.subcubic) _
  refine ⟨⟨ha.ne,X.internal_connected _ (not_plain ho),hm,hd _,hd _,?_⟩,
    .inr ⟨hd,ha,by rw [Fintype.card_coe]; exact C.ordinary_size ho⟩⟩
  intro s _ _ i _ hi
  rw [hd] at hi
  contradiction

theorem Remainder.mono {c' : ℝ} (h : Remainder d X r w v k c) (hc : c ≤ c') :
    Remainder d X r w v k c' := by
  obtain ⟨q,hq,hh⟩ := h
  exact ⟨q,hq,hh.trans hc⟩

theorem adjacent_invoice (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hg : TwoConnected G) (ho : C.Ordinary k) (hk : k ≠ r)
    (ha : (Contraction.inside k).Adj a b)
    (hs : (Labelled.inc X.a X.b a.val \ X.insideAt k a.val).card = 1)
    (hq : ∀ y ∈ fiber k, y ≠ a.val → y ≠ b.val → ¬ X.Active k y)
    (hc : base k - 6 + Mandate.exitFee X k ≤ c) :
    Remainder d X r w v k c := by
  have hd := down hm.1 hm.2.1
  obtain ⟨P,hP,hp⟩ := local_plan h hw r
  have hz := valid_plan h hw _ hP (hp.safe hd (hm.plain_prices hg))
  have hx : Hybrid.Signal X P k a.val := ⟨_,.inr rfl,.inr hs⟩
  have hy := Hybrid.pair_state (v:=v) h hw hd hz ha.ne hq hx
  have hu := Hybrid.strict_pair h hw hd (fun _ => hm.2.1 k hk) hz ha.ne hy (cycle_service X ho ha)
  apply Remainder.mono (c:=4 * ((fiber k).card : ℝ) - 6 + Hybrid.toll X P v k)
  · exact hu
  unfold base Mandate.exitFee at hc
  unfold Hybrid.toll
  split <;> linarith

theorem pivot_invoice (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hg : TwoConnected G) (ho : C.Ordinary k) (hk : k ≠ r)
    (L : X.Pivot k) (ha : C.packing.Adj (X.a L.e) (X.a L.d))
    (hs : (Labelled.inc X.a X.b (X.a L.e) \ X.insideAt k (X.a L.e)).card = 1)
    (hc : base k ≤ c) :
    Remainder d X r w v k c := by
  apply adjacent_invoice (a:=⟨_,L.left⟩) (b:=⟨_,L.right⟩) h hw hm hg ho hk ha hs L.inactive
  norm_num [Mandate.exitFee,L.size]
  linarith

end Poly.Layout.Physical
