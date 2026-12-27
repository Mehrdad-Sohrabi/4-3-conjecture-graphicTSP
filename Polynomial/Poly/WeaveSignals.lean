import Poly.WeaveDelivered

/-! # Detecting the two-terminal state from either side of a gate -/
namespace Poly.Weave.Hybrid
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts
open Gap.Missing

variable {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)} {v : Fin n}
  {a b : ↥(fiber k)}

def Signal (X : Wiring C.packing G) (P : Fin n → Finset X.Wire)
    (k : C.Piece) (v : Fin n) :=
  ∃ T, (T = X.insideAt k v ∨ T = inc X.a X.b v \ X.insideAt k v) ∧
    ((T = P v ∧ T.Nonempty) ∨ T.card = 1)

theorem flag_side {B : X.Wire → Bool} {T : Finset X.Wire}
    (he : Even ((inc X.a X.b v).filter fun e => B e).card)
    (ht : T = X.insideAt k v ∨ T = inc X.a X.b v \ X.insideAt k v) :
    flag (X.insideAt k v) B = flag T B := by
  rcases ht with rfl|rfl
  · rfl
  have hs : X.insideAt k v ⊆ inc X.a X.b v := filter_subset _ _
  have hh : ((inc X.a X.b v).filter fun e => B e).card =
      ((X.insideAt k v).filter fun e => B e).card +
      ((inc X.a X.b v \ X.insideAt k v).filter fun e => B e).card := by
    simp only [card_filter]
    rw [add_comm,sum_sdiff hs]
  rw [hh,Nat.even_add] at he
  unfold flag
  simp only [← Nat.not_even_iff_odd,he]

theorem pair_state (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Outer.Bundled (encoding h hw) P l) (hn : a ≠ b)
    (hq : ∀ y ∈ fiber k, y ≠ a.val → y ≠ b.val → ¬ X.Active k y)
    (hp : Signal X P k a.val) : PairState (C:=C) k d w v l a b := by
  let B := (encoding h hw).row l
  have hb : Accounts.Law X.a X.b (weight l) B := (order_independent X).symm.law hz.accounts
  refine ⟨fun i => flag (X.insideAt k a.val) (B i),?_,?_⟩
  · obtain ⟨T,hT,hf⟩ := hp
    have he (i) : flag (X.insideAt k a.val) (B i) = flag T (B i) :=
      flag_side (hb.even i a.val) hT
    simp only [he]
    rcases hf with ⟨rfl,ht⟩|hf
    · exact hz.frequencies _ ht
    obtain ⟨e,rfl⟩ := card_eq_one.mp hf
    have hug (i) : flag {e} (B i) = B i e := by
      unfold flag
      rw [card_filter,Finset.sum_singleton]
      cases hh : B i e <;> decide
    simp only [hug]
    exact hb.marginal e
  intro i y hy
  have hx : Tracks X (fun e => B i (.inr e)) (rowAt G d w v l i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  exact hx.gated (B:=B i) (u:=install (graphInput G,d) w (name d C k)
    (a.val.val,b.val.val,a.val.val)) (fun _ => rfl) (hb.even i)
    rfl rfl (Subtype.val_injective.ne hn) hq y hy

end Poly.Weave.Hybrid
