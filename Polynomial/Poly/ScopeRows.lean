import Poly.ScopeLaw
import Poly.WeaveFare
import Poly.WeaveDelivered
import Poly.WeaveSignals
import Poly.WeaveLeaf
import Poly.InsideState
import Poly.MarkMeans
import Poly.MarkRimPay
import Poly.InsideClosed
import Poly.InsidePair
import Poly.InsidePool
import Poly.CycleRunSpoke
import Poly.CycleRunOnly
import Poly.InsideTrio
import Poly.PairRunCases
import Poly.PairRunOdd
import Poly.ArcHostCenter
import Poly.RelayDirect

noncomputable section

namespace Poly.Weave.Hybrid
open Poly.Layout.Physical.Remote
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts

variable {P : Fin n → Finset X.Wire} {u : Station}

variable {I : Type} [Fintype I] {p : I → ℝ} {r : I → Common}
  {B : I → X.Wire → Bool} {v : Fin n}


theorem s_fare (hz : Poly.Layout.Physical.Remote.Trace X k p B)
    (hh : ∀ i a, (P a).card = 2 → ∃ e ∈ P a, B i e = true)
    (hx : ∀ i, Tracks X (fun e => B i (.inr e)) (r i).2.2)
    (hv : ∀ i, (r i).1 = v.val)
    (hs : elems n u.1.1.verts = fiber k)
    (ho : v ∉ fiber k → X.Outlet k) :
    ∑ i, p i * (3 * ((pay (r i) u).length : ℝ)) ≤
      2*((X.outs k).card : ℝ) + (if v ∉ fiber k ∧ ¬ Held X P k then 2 else 0) := by
  have hm (e : ↥X.labels) :
      (∑ i, if B i (.inr e) then p i else 0) = 2/3 := hz.link e
  rw [← out_card]
  split
  next h =>
    exact reserve_mean (u:=u) (r:=r) hx hs hz.pos hz.prob hm
      (card_pos.mp (by rw [out_card];exact (ho h.1).2))
  next h =>
    have he (i) : pay (r i) u = outgoing (r i) u.1.1.verts := by
      unfold pay
      dsimp only
      refine ite_eq_right ?_
      intro ha
      obtain ⟨hb,hd⟩ := (Bool.and_eq_true _ _).mp ha
      have hn : v ∉ fiber k := by
        intro hv'
        have hmem : (r i).1 ∈ u.1.1.verts := by
          rw [hv]
          exact mem_elems.mp (hs.symm ▸ hv')
        simp [hmem] at hd
      have held : Held X P k := of_not_not (fun ht => h ⟨hn,ht⟩)
      obtain ⟨a,_,hc,ha⟩ := held
      obtain ⟨e,he,hb'⟩ := hh i a hc
      obtain ⟨f,hf,rfl⟩ := outlet_label (ha he)
      have hp : 0 < (outgoing (r i) u.1.1.verts).length := by
        rw [out_count hx hs]
        exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,hf,by simp [hb']⟩
      simp [List.isEmpty_iff.mp hb] at hp
    simp only [he,add_zero]
    exact (out_mean (r:=r) (u:=u) hx hs hm).le


end Poly.Weave.Hybrid

namespace Poly.Weave.Hybrid
open Poly.Layout.Physical.Remote
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts
open Poly.Unlock.Register Poly.Coupling.Physical Gap.Slots Gap.Shore

variable {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)} {v : Fin n}


theorem s_released (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Scoped h hw P l k) (t : Trio) :
    let u := install (graphInput G,d) w (name d C k) t
    let r := rowAt G d w v l
    (∀ i, Permitted G (fiber k) v X.level (r i) u) ∧
      ∑ i, weight l i * (3 * ((pay (r i) u).length : ℝ)) ≤ toll X P v k := by
  intro u r
  have hx (i) : Tracks X (fun e => (encoding h hw).row l i (.inr e)) (r i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  constructor
  · intro i
    refine permit (hx i) rfl (room_inside h k) (ho k) ?_
    by_cases hv : v ∈ fiber k
    · exact .inl hv
    exact .inr (first_exit h hw ho (card_pos.mp (by rw [out_card];exact (he hv).2)))
  exact s_fare (u:=u) (r:=r) (hz.accounts)
    hz.hits hx (fun _ => rfl) (vertex_spec h k).2 he

variable {a b : ↥(fiber k)}

theorem s_strict_pair (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Scoped h hw P l k) (hn : a ≠ b)
    (hs : PairState (C:=C) k d w v l a b)
    (ht : Unlock.Seam.Serves (Contraction.inside k) a b) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) := by
  obtain ⟨s,hm,hp⟩ := hs
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := s_released h hw ho he hz t
  apply Earns.registered_pair (a:=a) (b:=b) h
  exact earns (u:=install (graphInput G,d) w (name d C k) t) (r:=rowAt G d w v l)
    (room_inside h k) hu (room_full h k) (packing_codes h) rfl rfl hn ht
    hz.accounts.prob s hm hp hf


theorem s_weak_pair (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Scoped h hw P l k) (hn : a ≠ b)
    (hs : PairState (C:=C) k d w v l a b)
    (hg : ConnectedOn (Contraction.inside k) univ 2) (hd : Subcubic (Contraction.inside k))
    (h₂ : (Slots.neigh (Contraction.inside k) a).card = 2) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 4 + toll X P v k) := by
  obtain ⟨s,hm,hp⟩ := hs
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := s_released h hw ho he hz t
  apply Earns.registered_choice (a:=a) (b:=b) (f:=Unlock.Basic.weak) h (.inr (.inl rfl))
  exact earns_weak (u:=install (graphInput G,d) w (name d C k) t) (r:=rowAt G d w v l)
    (room_inside h k) hu (room_full h k) (packing_codes h) rfl rfl hn hg hd h₂
    hz.accounts.prob s hm hp hf


end Poly.Weave.Hybrid

namespace Poly.Weave.Hybrid
open Poly.Layout.Physical.Remote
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


theorem s_pair_state (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Scoped h hw P l k) (hn : a ≠ b)
    (hq : ∀ y ∈ fiber k, y ≠ a.val → y ≠ b.val → ¬ X.Active k y)
    (hp : Signal X P k a.val) : PairState (C:=C) k d w v l a b := by
  let B := (encoding h hw).row l
  have hb : Poly.Layout.Physical.Remote.Trace X k (weight l) B := hz.accounts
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
    apply hb.marginal e
    have hi : e ∈ inc X.a X.b a.val := by
      have ht : ({e} : Finset X.Wire) ⊆ inc X.a X.b a.val := by
        rcases hT with ht|ht <;> rw [ht]
        · exact filter_subset _ _
        exact sdiff_subset
      exact ht (mem_singleton_self _)
    rcases (mem_filter.mp hi).2 with he|he
    · exact .inl (he.symm ▸ a.property)
    exact .inr (.inl (he.symm ▸ a.property))
  intro i y hy
  have hx : Tracks X (fun e => B i (.inr e)) (rowAt G d w v l i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  exact hx.gated (B:=B i) (u:=install (graphInput G,d) w (name d C k)
    (a.val.val,b.val.val,a.val.val)) (fun _ => rfl) (hb.even i)
    rfl rfl (Subtype.val_injective.ne hn) hq y hy


end Poly.Weave.Hybrid

namespace Poly.Weave.Hybrid
open Poly.Layout.Physical.Remote
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts
open Poly.Unlock.Register Poly.Coupling.Physical Gap.Slots Gap.Shore

variable {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)} {v : Fin n}

variable {a b : ↥(fiber k)}

theorem s_leaf_pair (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Scoped h hw P l k) (hn : a ≠ b)
    (hs : PairState (C:=C) k d w v l a b)
    (ht : Unlock.Bud.Supplied (Contraction.inside k) a b) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) := by
  obtain ⟨s,hm,hp⟩ := hs
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := s_released h hw ho he hz t
  apply Earns.registered_choice (a:=a) (b:=b) (f:=Unlock.Bud.solve) h (.inr (.inr rfl))
  exact earns_leaf (u:=install (graphInput G,d) w (name d C k) t) (r:=rowAt G d w v l)
    (room_inside h k) hu (room_full h k) (packing_codes h) rfl rfl hn ht
    hz.accounts.prob s hm hp hf


end Poly.Weave.Hybrid

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Accounts Gap.Circle


theorem s_three_inputs (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (W : Wheel G k) (hs : (X.activeSet W).card = 3) (v : Fin n) :
    ∃ (a b c : ↥(fiber k)) (s : Idx l → Fin 3),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ j, (∑ i, if s i = j then weight l i else 0) = 1/3) ∧
      ∀ i, ∀ y ∈ fiber k, Even (threeNeed
        (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))
        (s i) y.val + Weave.exitsAt (rowAt G d w v l i).2.2 y.val) := by
  let B := (encoding h hw).row l
  have hb : Poly.Layout.Physical.Remote.Trace X k (weight l) B := hz.accounts
  have he : Equipped (X.requestAt k) (fiber k) (weight l) B := by
    constructor
    · intro i y hy
      rw [← hi y hy]
      exact hz.hits i y
    intro y hy
    rw [← hi y hy]
    exact hz.frequencies y
  have hp (i : Idx l) : 0 < weight l i := by
    have h₁ := hz.valid.positive _ (l.cells.get_mem i)
    have h₂ := hz.valid.den_pos
    unfold weight
    positivity
  obtain ⟨x,y,z,hx,hy,hh⟩ := ordered_triple hs
  have ha := X.mark_law W he (x:=x) (by rw [hh];simp)
  have hy' := X.mark_law W he (x:=y) (by rw [hh];simp)
  have hc := X.mark_law W he (x:=z) (by rw [hh];simp)
  obtain ⟨hsat,hm⟩ := three_saturated hp hb.prob ha hy' hc
    (fun i => X.trichotomy W (B i) (hb.even i) hh hx hy)
  refine ⟨W.atPos x,W.atPos y,W.atPos z,(fun i => omitted (X.mark W (B i) x) (X.mark W (B i) y)),W.atPos.injective.ne hx.ne,
    W.atPos.injective.ne (hx.trans hy).ne,W.atPos.injective.ne hy.ne,hm,?_⟩
  intro i t ht
  have ht' : Tracks X (fun e => B i (.inr e)) (rowAt G d w v l i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have hm' := ht'.marked (B:=B i) (fun _ => rfl) t ht (hb.even i t)
  refine Nat.even_add.mpr (Iff.trans ?_ (Nat.even_add.mp hm'))
  rw [← Nat.not_odd_iff_even,← Nat.not_odd_iff_even]
  exact not_congr (wheel_flags W hx hy hh (B i) (hb.even i) (hsat i) t ht)


end Poly.Layout.Physical

namespace Poly.Layout.Mandate
open Poly.Layout.Physical.Remote
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
open Poly.Weave

variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}
  {u : Station} {r : I → Common}


theorem s_external_mean (hx : ∀ i, Tracks X (fun e => B i (.inr e)) (r i).2.2)
    (hs : elems n u.1.1.verts = fiber k) (hw : Poly.Layout.Physical.Remote.Trace X k p B) (he : X.Outlet k) :
    ∑ i, p i * (3 * ((Poly.Weave.pay (r i) u).length : ℝ)) ≤ externalBound X k := by
  unfold externalBound
  split
  · rename_i h
    have hh (i : I) : (Poly.Weave.pay (r i) u).length ≤ 2 := by
      have he := X.spoke_even h.1 (B i) (hw.even i)
      have hu := card_filter_le (X.outs k) (fun e => B i e = true)
      rw [h.2] at hu
      unfold Poly.Weave.pay
      dsimp only
      split
      · simp
      rw [selected_count hx hs]
      obtain ⟨z,hz⟩ := he
      omega
    have hb := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (show ((Poly.Weave.pay (r i) u).length : ℝ) ≤ 2 by exact_mod_cast hh i)
        (by norm_num : (0:ℝ) ≤ 3)) (hw.pos i)
    exact hb.trans (by rw [← sum_mul,hw.prob]; norm_num)
  rw [exitFee,← leaving_card]
  exact reserve_mean hx hs hw.pos hw.prob (fun e => hw.link e)
    (card_pos.mp (by rw [leaving_card];exact he.2))


end Poly.Layout.Mandate

namespace Poly.Layout.Mandate
open Poly.Layout.Physical.Remote
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
open Poly.Weave


open Poly.Coupling.Physical Gap.Assembly
variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}
  {u : Station} {r : I → Common} {v : Fin n} {rank : Fin n → ℕ}

open Poly.Unlock.Register
variable {A : Rows} 


theorem s_closed_earns (hx : ∀ i, Tracks X (fun e => B i (.inr e)) (r i).2.2)
    (hr : ∀ i, Permitted M (fiber k) v rank (r i) u)
    (hw : Poly.Layout.Physical.Remote.Trace X k p B) (he : X.Outlet k)
    (ht : ClosedSite X k c) (ho : C.Ordinary k)
    (z : Inside M (fiber k) u.1.1)
    (hf : Full z C.packing) (hp : Codes A C.packing) :
    Earns M (fiber k) v rank r p (withRim (A,u)) c := by
  obtain ⟨W,hzero,hc⟩ := ht
  obtain ⟨y,hy,hs⟩ := withRim_read z hf hp ho
  obtain ⟨ht,hl⟩ := closed_rim ho
  have hh := (s_external_mean hx z.sites hw he).trans (external_le X k)
  refine ⟨fun i => 3 * (Gap.length (Shore.m (inside k)) + (pay (r i) u).length),?_,?_⟩
  · intro i
    have hr' : Permitted M (fiber k) v rank (r i) (withRim (A,u)) :=
      ⟨z,(hr i).root,(hr i).crossing,(hr i).descends,(hr i).reserve⟩
    refine usable hr' (w:=y) hs hy ?_ ht.conn
    intro a
    have ha := (hx i).marked (B:=B i) (fun _ => rfl) a.val a.property (hw.even i a.val)
    have hm : Even (Accounts.marks X.a X.b (fiber k) (B i) a.val) := by
      apply X.quiet (B i) (hw.even i)
      intro hv hact
      obtain ⟨b,hb,_⟩ := X.physical_site W hv hact
      rw [hzero] at hb
      contradiction
    exact (ht.even a).add ((Nat.even_add.mp ha).mp hm)
  simp only [hl,mul_add,sum_add_distrib]
  rw [←sum_mul,hw.prob]
  linarith


end Poly.Layout.Mandate

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


theorem s_closed_rows (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (hz : Scoped h hw P l k)
    (he : X.Outlet k) (ord : C.Ordinary k) {z : ℝ}
    (hc : Mandate.ClosedSite X k z) : InnerEarns d X w v l k z := by
  let B := (encoding h hw).row l
  let R := rowAt G d w v l
  let u := rawStation (graphInput G,d) w (name d C k)
  have hb : Poly.Layout.Physical.Remote.Trace X k (weight l) B := hz.accounts
  have hx (i) : Tracks X (fun e => B i (.inr e)) (R i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have hp (i) : Permitted G (fiber k) v X.level (R i) u :=
    permit (hx i) rfl (room_inside h k) (ho k)
      (.inr (first_exit h hw ho (card_pos.mp (by rw [out_card]; exact he.2))))
  exact Mandate.s_closed_earns hx hp hb he hc ord (room_inside h k) (room_full h k) (packing_codes h)


end Poly.Layout.Physical

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)}


theorem s_internal_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    {m : ℕ} (hd : InternalLevel X k m) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 2 * (m:ℝ) + toll X P v k) := by
  obtain ⟨a,b,hs,ht⟩ := hd
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  have hp := s_pair_state (v:=v) h hw ho hz hs.1 hs.2.2 (inside_signal hs.2.1 (hi _ a.property))
  rcases ht with ⟨rfl,ht⟩|⟨rfl,ht⟩
  · rw [show 2 * ((2:ℕ):ℝ) = 4 by norm_num]
    have hb := ht.bridgeless
    have hc := (show Subcubic C.packing from C.subcubic).part (fiber k)
    rcases ht with ht|ht
    · exact s_weak_pair h hw ho he hz hs.1 hp hb hc ht
    exact s_weak_pair h hw ho he hz hs.1.symm (reverse_state hp) hb hc ht
  rw [show 2 * ((3:ℕ):ℝ) = 6 by norm_num]
  rcases ht with ht|ht
  · exact s_leaf_pair h hw ho he hz hs.1 hp ht
  exact s_leaf_pair h hw ho he hz hs.1.symm (reverse_state hp) ht


end Poly.Layout.Physical

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


theorem s_internal_due_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (hd : InternalDue X r k) :
    InnerEarns d X w v l k (limit r k) := by
  obtain ⟨m,hd,hc⟩ := hd
  apply InnerEarns.mono (s_internal_rows h hw hm hv hz hi hd)
  apply le_trans (internal_price hv m)
  have he := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add] at he
  unfold internalPrice
  linarith


end Poly.Layout.Physical

namespace Poly.CycleRun
open Poly.Layout.Physical.Remote
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Poly.Weave Poly.Weave.Hybrid
variable {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)} {v : Fin n}
  {a b c : ↥(fiber k)}


theorem s_three_paid (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (hz : Scoped h hw P l k)
    (hx : X.OnlyOut k) (h₃ : (X.outs k).card = 3) (t : Trio) :
    ∑ i, weight l i * (3 * ((pay (rowAt G d w v l i)
      (install (graphInput G,d) w (name d C k) t)).length : ℝ)) ≤ 6 := by
  let B := (encoding h hw).row l
  let u := install (graphInput G,d) w (name d C k) t
  let g := rowAt G d w v l
  have hb : Poly.Layout.Physical.Remote.Trace X k (weight l) B := hz.accounts
  have hd (i) : Tracks X (fun e => B i (.inr e)) (g i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have hm (i) : (pay (g i) u).length ≤ 2 := by
    have he : (outgoing (g i) u.1.1.verts).length =
        ((X.outs k).filter fun e => B i e).card := by
      rw [out_count (r:=g) (u:=u) hd (vertex_spec h k).2 i,← card_filter]
      refine card_bij (fun e _ => Sum.inr e) ?_ ?_ ?_
      · intro e he
        obtain ⟨hm,hs⟩ := mem_filter.mp he
        have ha := (mem_filter.mp hm).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha,
          fun h' => X.unequal e ((mem_fiber.mp ha).trans (mem_fiber.mp h').symm)⟩,hs⟩
      · exact fun _ _ _ _ eq => Sum.inr.inj eq
      intro e he
      obtain ⟨hm,hs⟩ := mem_filter.mp he
      obtain ⟨f,hf,rfl⟩ := outlet_label hm
      exact ⟨f,mem_filter.mpr ⟨hf,hs⟩,rfl⟩
    unfold pay
    dsimp only
    split
    · exact le_rfl
    rw [he]
    obtain ⟨z,hz'⟩ := X.spoke_even hx (B i) (hb.even i)
    have hh := card_filter_le (X.outs k) (fun e => B i e = true)
    omega
  have hi (i) : 3 * ((pay (g i) u).length : ℝ) ≤ 6 := by
    have ht : ((pay (g i) u).length : ℝ) ≤ 2 := by exact_mod_cast hm i
    linarith
  exact (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hi i) (hb.pos i)).trans
    (by rw [← sum_mul,hb.prob,one_mul])


end Poly.CycleRun

namespace Poly.CycleRun
open Poly.Layout.Physical.Remote
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Poly.Weave Poly.Weave.Hybrid
variable {I : Type} [Fintype I] {μ : I → ℝ} {z : I → Common} {F : Fin n → ℕ}
  {S : Finset (Fin n)} {p : Layout.Input} {v : Fin n} {i : ℕ} {t : Trio} {q : ℝ}


variable {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)} {a b c : ↥(fiber k)}

theorem s_trio_invoice_at (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Scoped h hw P l k) (ord : C.Ordinary k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s : Idx l → Fin 3) (ht : ∀ j, (∑ i, if s i = j then weight l i else 0) = 1/3)
    (hp : ∀ i, ∀ y ∈ fiber k, Even (threeNeed
      (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))
      (s i) y.val + Weave.exitsAt (rowAt G d w v l i).2.2 y.val))
    {fee : ℝ}
    (hf : ∑ i, weight l i * (3 * ((pay (rowAt G d w v l i)
      (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))).length : ℝ)) ≤ fee) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 6 + fee) := by
  let t : Trio := (a.val.val,b.val.val,c.val.val)
  let u := install (graphInput G,d) w (name d C k) t
  obtain ⟨hu,_⟩ := s_released h hw ho he hz t
  have hc : u.1.1.IsConnected :=
    (cell_strong h ord).connected (room_inside h k).wf (B:=∅) (by simp) (by simp)
  obtain ⟨hJ,hB⟩ := installed_kernel (w:=w) h ord ab ac bc
  have hi : t ∈ trials (vertices d (name d C k)) := installed
    ((mem_cell h k _).mpr (mem_fiber.mp a.property))
    ((mem_cell h k _).mpr (mem_fiber.mp b.property))
    ((mem_cell h k _).mpr (mem_fiber.mp c.property))
  have hcell : u.1.1.card = (fiber k).card := cell_size h k
  have hx := Earns.trio (u:=u) (r:=rowAt G d w v l) (weight:=weight l) hu hz.accounts.prob hc hJ hB s ht hp hf
  rw [hcell] at hx
  exact accepted (p:=(graphInput G,d)) (i:=name d C k) (w:=w) (t:=t) hi hx


theorem s_trio_invoice (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Scoped h hw P l k) (ord : C.Ordinary k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s : Idx l → Fin 3) (ht : ∀ j, (∑ i, if s i = j then weight l i else 0) = 1/3)
    (hp : ∀ i, ∀ y ∈ fiber k, Even (threeNeed
      (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))
      (s i) y.val + Weave.exitsAt (rowAt G d w v l i).2.2 y.val)) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) :=
  s_trio_invoice_at h hw ho he hz ord ab ac bc s ht hp
    (s_released h hw ho he hz (a.val.val,b.val.val,c.val.val)).2


theorem s_trio_invoice_only (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Scoped h hw P l k) (ord : C.Ordinary k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s : Idx l → Fin 3) (ht : ∀ j, (∑ i, if s i = j then weight l i else 0) = 1/3)
    (hp : ∀ i, ∀ y ∈ fiber k, Even (threeNeed
      (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))
      (s i) y.val + Weave.exitsAt (rowAt G d w v l i).2.2 y.val))
    (hx : X.OnlyOut k) (h₃ : (X.outs k).card = 3) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (Wiring.base k) := by
  simpa only [sub_add_cancel,Wiring.base] using
    s_trio_invoice_at h hw ho he hz ord ab ac bc s ht hp
      (s_three_paid (v:=v) h hw ho hz hx h₃ (a.val.val,b.val.val,c.val.val))


end Poly.CycleRun

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


theorem s_internal_trio (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (ord : C.Ordinary k) {z : ℝ} (hs : Mandate.ThreeSite X k z) :
    InnerEarns d X w v l k z := by
  obtain ⟨W,hW,hc⟩ := hs
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k := fun _ => hm.2.1 k hk
  obtain ⟨a,b,c,s,hab,hac,hbc,ht,hp⟩ := s_three_inputs h hw ho hz hi W hW v
  rcases hc with hc|⟨hx,h₃,hc⟩
  · have hx := CycleRun.s_trio_invoice h hw ho he hz ord hab hac hbc s ht hp
    apply InnerEarns.mono hx
    unfold toll
    unfold Wiring.base Mandate.exitFee at hc
    split <;> linarith
  exact InnerEarns.mono (CycleRun.s_trio_invoice_only h hw ho he hz ord hab hac hbc s ht hp hx h₃) hc


end Poly.Layout.Physical

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Poly.PairRun
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)} {z : ℝ}


theorem s_two_credit (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (hs : IsolatedSites X k a b) {m : ℕ} (hc : Credit (C:=C) k a b m) :
    InnerEarns d X w v l k (Wiring.base k - m + Mandate.exitFee X k) := by
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k := fun _ => hm.2.1 k hk
  obtain ⟨s,ht,hp⟩ := s_pair_state (v:=v) h hw ho hz hs.1 hs.2.2 (inside_signal hs.2.1 (hi _ a.property))
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  let p : Layout.Input := (graphInput G,d)
  let i := name d C k
  have hmem : t ∈ Weave.trials (vertices d i) := installed
    ((mem_cell h k _).mpr (mem_fiber.mp a.property))
    ((mem_cell h k _).mpr (mem_fiber.mp b.property))
    ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  obtain ⟨hu,hf⟩ := s_released h hw ho he hz t
  have hfee : toll X P v k ≤ Mandate.exitFee X k := by
    unfold toll Mandate.exitFee
    split <;> linarith
  exact announced (p:=p) (i:=i) (w:=w) (t:=t) hmem
    (income (u:=install p w i t) (r:=rowAt G d w v l) (weight:=weight l)
      (room_inside h k) (packing_codes h) hu (room_full h k) ord rfl rfl hs.1 hc
      hz.accounts.prob s ht hp (hf.trans hfee))


theorem s_two_odd (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (hs : Mandate.TwoSite X k z) (hh : Odd (fiber k).card) (ho : (X.outs k).card = 1) :
    InnerEarns d X w v l k (Wiring.base k - 1) := by
  obtain ⟨a,b,ht⟩ := two_site_choice hs
  have hc : Credit (C:=C) k a b 5 :=
    .inr (.inl ⟨rfl,odd_misses ht.1 (by rwa [Fintype.card_coe])⟩)
  apply InnerEarns.mono (s_two_credit h hw hm hk hz hi ord ht hc)
  norm_num [Mandate.exitFee,ho]
  linarith

theorem s_two_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Scoped h hw P l k)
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
  · exact InnerEarns.mono (s_two_credit (m:=4) h hw hm hk hz hi ord ht (.inl rfl))
      (by simpa using hc)
  · exact InnerEarns.mono (s_two_credit (m:=5) h hw hm hk hz hi ord ht
      (.inr (.inl ⟨rfl,odd_misses ht.1 (by rwa [Fintype.card_coe])⟩))) (by simpa using hc)
  rcases ha with ha|⟨hh,hs⟩
  · have ho := down hm.1 hm.2.1
    have hp := s_pair_state (v:=v) h hw ho hz ht'.1 ht'.2.2 (inside_signal ht'.2.1 (hi _ x.property))
    apply InnerEarns.mono (s_strict_pair h hw ho (fun _ => hm.2.1 k hk) hz ht'.1 hp
      (cycle_service X ord ha))
    unfold Wiring.base Mandate.exitFee at hc
    unfold toll;split <;> linarith
  exact InnerEarns.mono (s_two_credit (m:=6) h hw hm hk hz hi ord ht'
    (.inr (.inr ⟨rfl,hs,by rwa [Fintype.card_coe]⟩))) (by simpa using hc)


end Poly.Layout.Physical

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Gap.Circle.Stem Gap.Missing Gap.Links
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)} {z : ℝ}


theorem s_odd_income (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (W : Wheel G k) (ht : Three W.rim) :
    InnerEarns d X w v l k (Wiring.base k - 5 + Mandate.exitFee X k) := by
  rcases Mandate.odd_entry (X:=X) W ht le_rfl with hs|hs|hs
  · exact s_two_rows h hw hm hk hz hi ord hs (.inr (.inl ⟨ht.1,le_rfl⟩))
  · exact s_internal_trio h hw hm hk hz hi ord hs
  exact s_closed_rows h hw (down hm.1 hm.2.1) hz (hm.2.1 k hk) ord hs


theorem s_odd_income_one (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (W : Wheel G k) (ht : Three W.rim) (ho : (X.outs k).card = 1) :
    InnerEarns d X w v l k (Wiring.base k - 1) := by
  apply InnerEarns.mono (s_odd_income h hw hm hk hz hi ord W ht)
  norm_num [Mandate.exitFee,ho]
  linarith


theorem s_odd_income_two (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (ord : C.Ordinary k)
    (W : Wheel G k) (ht : Three W.rim) (ho : (X.outs k).card = 2) :
    InnerEarns d X w v l k (Wiring.base k + 1) := by
  apply InnerEarns.mono (s_odd_income h hw hm hk hz hi ord W ht)
  norm_num [Mandate.exitFee,ho]
  linarith


end Poly.Layout.Physical

namespace Poly.ArcHost
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Poly.Layout.Physical Poly.Unlock.Register
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)} {u : Station}


theorem s_released_full (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Scoped h hw P l k)
    (hu : u.2.1 = firstExit (graphInput G,d) w (name d C k)) :
    let U := augment (graphInput G,d) (name d C k) u
    let R := rowAt G d w v l
    (∀ i, Permitted G (fiber k) v X.level (R i) U) ∧
    ∑ i, weight l i * (3 * ((pay (R i) U).length : ℝ)) ≤ toll X P v k := by
  intro U R
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k := fun _ => hm.2.1 k hk
  let V := install (graphInput G,d) w (name d C k) (0,0,0)
  obtain ⟨hv,hf⟩ := s_released h hw ho he hz (0,0,0)
  have hV : U.1.1.verts = V.1.1.verts := rfl
  have hE : U.2.1 = V.2.1 := hu
  constructor
  · intro i
    exact ⟨fullRoom_inside h k,(hv i).root,(hv i).crossing,(hv i).descends,
      by rw [hE];exact (hv i).reserve⟩
  have hp (i) : pay (R i) U = pay (R i) V := by simp only [pay,hV,hE]
  simp only [hp]
  exact hf


theorem s_center_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hk : k ≠ r) (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y) (hp : CenterPair X k a b)
    (hu : u.2.1 = firstExit (graphInput G,d) w (name d C k)) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (augment (graphInput G,d) (name d C k) u) (Wiring.base k) := by
  let p : Layout.Input := (graphInput G,d)
  let i := name d C k
  let z := fullRoom_inside h k
  have hc : Codes (localPacking p i) ((inside k).comap (numbering z)) :=
    (locate_station z).codes
      (show Codes (packing d) (C.packing.comap (Equiv.refl (Fin n))) from packing_codes h)
  obtain ⟨B,hB,hT⟩ := ArcRun.center_table (numbering z) hc hp
  have hs := hp.1.isolated
  obtain ⟨s,hs',hx⟩ := s_pair_state (v:=v) h hw (down hm.1 hm.2.1) hz hs.1 hs.2.2
    (inside_signal hs.2.1 (hi _ a.property))
  obtain ⟨h₁,h₂⟩ := fresh_rows p i u hB
  obtain ⟨hv,hf⟩ := s_released_full (v:=v) (u:=u) h hw hm hk hz hu
  obtain ⟨q,hq,he⟩ := pair_earns (u:=augment p i u) (r:=rowAt G d w v l) (weight:=weight l)
    z hv (fullRoom_full h k) hs.1 hT h₁ h₂ hz.accounts.prob s hs' hx hf
  refine ⟨q,hq,he.trans ?_⟩
  unfold Wiring.base toll
  rw [hp.2.1]
  split <;> push_cast <;> linarith


end Poly.ArcHost

namespace Poly.Layout.Physical.Remote
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}


theorem s_direct (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ)
    (hp : rootOf d X w r v k P)
    (hz : Scoped h hw Q l k)
    (hi : name d C k ∈ arms (job d C r) w → ∀ i ∈ fiber k, Q i = X.requestAt k i)
    (hd : ¬ (Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) →
      ∀ i ∈ fiber k, Q i = P i)
    (hs : name d C k ∈ targets (job d C r) w → ∃ i ∈ fiber k, Q i = X.outs k)
    (ht : name d C k ∉ pick (job d C r) w v.val l) :
    ∃ R ⊆ ({v} : Finset (Fin n)),
      Mode d (flipList (job d C r) w) X k R (invoice X r k) Q := by
  have ho := down hm.1 hm.2.1
  by_cases hu : name d C k ∈ targets (job d C r) w
  · exact ⟨∅,empty_subset _,pivot_mode h hw hm hb hu (hs hu)⟩
  obtain ⟨hn,he⟩ := not_or.mp (fun hh => ht ((pick_iff h hw hz.valid.den_pos).mpr ⟨hh,hu⟩))
  have hc : limit r k ≤ invoice X r k := by
    by_contra! hn'
    obtain ⟨hk,ord,h₁,W,hW⟩ := need_discount hb hn'
    have ha := (arms_iff (r:=r) h hw (ho k)).mpr ⟨Cover.Installed.closed_circle X ord,h₁⟩
    exact he ⟨hk,s_odd_income_one h hw hm hk hz (hi ha) ord W hW h₁⟩
  by_cases ha : name d C k ∈ arms (job d C r) w
  · obtain ⟨hh,h₁⟩ := (arms_iff h hw (ho k)).mp ha
    have hk : k ≠ r := by
      rintro rfl
      simp [hm.1] at h₁
    exact ⟨∅,empty_subset _,mode_append (Loans.mode_mono (arm_free hk hh h₁ (ho k)
      (List.mem_append.mpr (.inr ha))) hc) hu⟩
  obtain ⟨R,hR,hR'⟩ := hp.resolve_left hn
  exact ⟨R,hR,mode_append
    (Loans.mode_mono (mode_append (switch_local hR' (hd (not_or.mpr ⟨hn,ha⟩))) ha) hc) hu⟩


end Poly.Layout.Physical.Remote

end
