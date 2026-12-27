import Poly.InsideBlocker

/-! # Charging only the two exit labels if every row contains an exit -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Gap.Labelled Gap.Accounts Gap.Ear.Wiring Poly.Unlock.Register
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)}

theorem no_reserve (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Outer.Bundled (encoding h hw) P l) (t : Trio)
    (hh : ∀ i, ∃ e ∈ X.outs k, (encoding h hw).row l i e = true) (v : Fin n) :
    let u := install (graphInput G,d) w (name d C k) t
    let R := rowAt G d w v l
    ∑ i, weight l i * (3 * ((Weave.pay (R i) u).length : ℝ)) ≤ 2*((X.outs k).card : ℝ) := by
  intro u R
  let B := (encoding h hw).row l
  have hw' : Accounts.Law X.a X.b (weight l) B :=
    (order_independent X).symm.law hz.accounts
  have hx (i) : Tracks X (fun e => B i (.inr e)) (R i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have hs : elems n u.1.1.verts = fiber k := (vertex_spec h k).2
  have he (i) : Weave.pay (R i) u = Weave.outgoing (R i) u.1.1.verts := by
    unfold Weave.pay
    dsimp only
    refine ite_eq_right ?_
    intro ha
    have hb := (Bool.and_eq_true _ _).mp ha
    obtain ⟨e,ha,he⟩ := hh i
    obtain ⟨f,hf,rfl⟩ := outlet_label ha
    have hp : 0 < (Weave.outgoing (R i) u.1.1.verts).length := by
      rw [out_count hx hs]
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,hf,by simp [B,he]⟩
    simp [List.isEmpty_iff.mp hb.1] at hp
  simp only [he]
  rw [← out_card]
  exact (out_mean (r:=R) (u:=u) hx hs (fun e => hw'.marginal (.inr e))).le

theorem pair_no_reserve (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hk : k ≠ r) (ha : IsolatedSites X k a b)
    (h₂ : (Slots.neigh (Contraction.inside k) a).card = 2)
    (hh : ∀ i, ∃ e ∈ X.outs k, (encoding h hw).row l i e = true) :
    InnerEarns d X w v l k (base k - 4 + 2*((X.outs k).card : ℝ)) := by
  have ho := down hm.1 hm.2.1
  obtain ⟨s,hf,hp⟩ := pair_state (v:=v) h hw ho hz ha.1 ha.2.2 (inside_signal ha.2.1 (hi _ a.property))
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,_⟩ := released (v:=v) h hw ho (fun _ => hm.2.1 k hk) hz t
  have hg := ThinPair.bridgeless (C:=C) (k:=k) (a:=a) (b:=b) (.inl h₂)
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  apply Earns.registered_choice (a:=a) (b:=b) (f:=Unlock.Basic.weak) h (.inr (.inl rfl))
  exact earns_weak (u:=install (graphInput G,d) w (name d C k) t) (r:=rowAt G d w v l)
    (room_inside h k) hu (room_full h k) (packing_codes h) rfl rfl ha.1 hg hd h₂
    hz.accounts.prob s hf hp (no_reserve h hw ho hz t hh v)

theorem pivot_hit (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hk : k ≠ r) (ho : C.Ordinary k) (L : X.Pivot k)
    (hh : ∀ i, ∃ e ∈ X.outs k, (encoding h hw).row l i e = true) :
    InnerEarns d X w v l k (base k) := by
  apply InnerEarns.mono (pair_no_reserve h hw hm hz hi hk (pivot_sites hm L).isolated
    (Mandate.ordinary_degree ho _) hh)
  rw [L.size]
  push_cast
  linarith

end Poly.Layout.Physical
