import Poly.PairRunIncome

/-! # Integer credits and structural sufficient conditions for two-site rows -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Poly.PairRun
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)} {z : ℝ}

theorem two_credit (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (hs : IsolatedSites X k a b) {m : ℕ} (hc : Credit (C:=C) k a b m) :
    InnerEarns d X w v l k (Wiring.base k - m + Mandate.exitFee X k) := by
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k := fun _ => hm.2.1 k hk
  obtain ⟨s,ht,hp⟩ := pair_state (v:=v) h hw ho hz hs.1 hs.2.2 (inside_signal hs.2.1 (hi _ a.property))
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  let p : Layout.Input := (graphInput G,d)
  let i := name d C k
  have hmem : t ∈ Weave.trials (vertices d i) := installed
    ((mem_cell h k _).mpr (mem_fiber.mp a.property))
    ((mem_cell h k _).mpr (mem_fiber.mp b.property))
    ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  obtain ⟨hu,hf⟩ := released h hw ho he hz t
  have hfee : toll X P v k ≤ Mandate.exitFee X k := by
    unfold toll Mandate.exitFee
    split <;> linarith
  exact announced (p:=p) (i:=i) (w:=w) (t:=t) hmem
    (income (u:=install p w i t) (r:=rowAt G d w v l) (weight:=weight l)
      (room_inside h k) (packing_codes h) hu (room_full h k) ord rfl rfl hs.1 hc
      hz.accounts.prob s ht hp (hf.trans hfee))

theorem two_site_choice (hs : Mandate.TwoSite X k z) :
    ∃ a b, IsolatedSites X k a b := by
  obtain ⟨W,p,a,_,hne,hx,hq,_⟩ := hs
  exact ⟨W.atPos p,W.atPos a,W.atPos.injective.ne hne,hx,hq⟩

theorem two_odd (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (hs : Mandate.TwoSite X k z) (hh : Odd (fiber k).card) (ho : (X.outs k).card = 1) :
    InnerEarns d X w v l k (Wiring.base k - 1) := by
  obtain ⟨a,b,ht⟩ := two_site_choice hs
  have hc : Credit (C:=C) k a b 5 :=
    .inr (.inl ⟨rfl,odd_misses ht.1 (by rwa [Fintype.card_coe])⟩)
  apply InnerEarns.mono (two_credit h hw hm hk hz hi ord ht hc)
  norm_num [Mandate.exitFee,ho]
  linarith
theorem two_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (hs : Mandate.TwoSite X k z)
    (hc : Wiring.base k - 4 + Mandate.exitFee X k ≤ z ∨
      Odd (fiber k).card ∧ Wiring.base k - 5 + Mandate.exitFee X k ≤ z ∨
      (∃ a b, IsolatedSites X k a b ∧
       ((Contraction.inside k).Adj a b ∨
        Even (fiber k).card ∧ Misses (Contraction.inside k) a b)) ∧
        Wiring.base k - 6 + Mandate.exitFee X k ≤ z) :
    InnerEarns d X w v l k z := by
  obtain ⟨a,b,ht⟩ := two_site_choice hs
  rcases hc with hc|⟨hh,hc⟩|⟨⟨x,y,ht',ha⟩,hc⟩
  · exact InnerEarns.mono (two_credit (m:=4) h hw hm hk hz hi ord ht (.inl rfl))
      (by simpa using hc)
  · exact InnerEarns.mono (two_credit (m:=5) h hw hm hk hz hi ord ht
      (.inr (.inl ⟨rfl,odd_misses ht.1 (by rwa [Fintype.card_coe])⟩))) (by simpa using hc)
  rcases ha with ha|⟨hh,hs⟩
  · have ho := down hm.1 hm.2.1
    have hp := pair_state (v:=v) h hw ho hz ht'.1 ht'.2.2 (inside_signal ht'.2.1 (hi _ x.property))
    apply InnerEarns.mono (strict_pair h hw ho (fun _ => hm.2.1 k hk) hz ht'.1 hp
      (cycle_service X ord ha))
    unfold Wiring.base Mandate.exitFee at hc
    unfold toll;split <;> linarith
  exact InnerEarns.mono (two_credit (m:=6) h hw hm hk hz hi ord ht'
    (.inr (.inr ⟨rfl,hs,by rwa [Fintype.card_coe]⟩))) (by simpa using hc)

end Poly.Layout.Physical
