import Poly.ScopeRows
import Poly.RedRunRows
import Poly.RedRunPaid
import Poly.RedRunState
import Poly.RedRunTriple
import Poly.RedRunWeakRows
import Poly.RedRunWeakCases
import Poly.RedRunWideRows
import Poly.RedManyState
import Poly.RedManyRows
import Poly.RedManyInstall
import Poly.RedRunMasterRows
import Poly.RedRunDualRows
import Poly.RedRunBill
import Poly.RedRunFits

noncomputable section

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Poly.Unlock Poly.Outer.Direct


theorem s_red_closed_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hs : activeVertices X k = ∅) (ha : (Contraction.inside k).Adj a b)
    (hh : Bud.Supplied (Contraction.inside k) a b) :
    RedEarns d X w v l k (4 * ((fiber k).card : ℝ) - 4 + toll X P v k) := by
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  have he : v ∉ fiber k → X.Outlet k := fun h =>
    hm.2.1 k (fun he => h (mem_fiber.mpr (hv.trans he.symm)))
  have ho := down hm.1 hm.2.1
  obtain ⟨hu,hf⟩ := s_released h hw ho he hz t
  have ht : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed ((mem_cell h k _).mpr (mem_fiber.mp a.property))
      ((mem_cell h k _).mpr (mem_fiber.mp b.property))
      ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  apply red_registered ht
  refine red_earns (u:=install (graphInput G,d) w (name d C k) t)
    (r:=rowAt G d w v l) (room_inside h k) (packing_codes h) rfl rfl ha hh
    (room_full h k) hu hz.accounts.prob ?_ hf
  let B := (encoding h hw).row l
  have hb : Poly.Layout.Physical.Remote.Trace X k (weight l) B := hz.accounts
  intro i y hy
  have hx : Tracks X (fun e => B i (.inr e)) (rowAt G d w v l i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have h₁ := hx.marked (B:=B i) (fun _ => rfl) y hy (hb.even i y)
  apply (Nat.even_add.mp h₁).mp
  apply X.quiet (B i) (hb.even i)
  intro hv ha
  have hh : y ∈ activeVertices X k := mem_filter.mpr ⟨hy,ha⟩
  simp [hs] at hh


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


open Poly.Outer.Direct Gap.Ear.Wiring


theorem s_red_inactive_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k) (hs : activeVertices X k = ∅)
    (hp : (X.outs k).card = 2 → Held X P k) :
    RedEarns d X w v l k (limit r k) := by
  obtain ⟨hr,h₀,he,_⟩ := red_inactive_shape hm ha ho hs
  obtain ⟨a,b,ha',hh⟩ := red_inactive_supply hm hr h₀ hs
  apply RedEarns.mono (s_red_closed_rows h hw hm hv hz hs ha' hh)
  rw [toll,limit,h₀,base]
  by_cases hk : k = r
  · subst k
    simp [hm.1,mem_fiber.mpr hv]
  rw [ite_eq_right hk]
  by_cases he' : (X.outs k).card = 2
  · simp [hp he',he']
    linarith
  have hz : ((X.outs k).card : ℝ) ≤ 1 := by exact_mod_cast (show (X.outs k).card ≤ 1 by omega)
  split <;> push_cast <;> linarith


theorem s_red_inactive_gate (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k) (hs : activeVertices X k = ∅)
    (hp : GateAt X P k) : RedEarns d X w v l k (limit r k) :=
  s_red_inactive_rows h hw hm hv hz ha ho hs
    (fun he => hp.held.mpr (red_can_hold hm ha ho hs he))


theorem s_red_inactive_root (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l r)
    (ha : Mandate.Remaining X r r) (hs : activeVertices X r = ∅) :
    RedEarns d X w v l r (limit r r) := by
  have ho : ¬C.Ordinary r := by
    intro hh
    obtain ⟨_,_,hc,_⟩ := ha.resolve_right (by rintro (h|h) <;> exact h.1 rfl)
    exact hc.2.1 (Cover.Installed.closed_circle X hh)
  exact s_red_inactive_rows h hw hm hv hz ha ho hs (by simp [hm.1])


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

open Poly.Outer.Direct

variable {T : Fin n → Finset X.Wire}


theorem s_red_state (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hz : Scoped h hw P l k) (ht : GateAt X T k)
    (hp : ∀ i ∈ fiber k, P i = redReq (X:=X) T (X.requestAt k) i)
    (hn : (X.outs k).card ≤ 3) (ha : ActivePair X k a b) :
    PairState (C:=C) k d w v l a b := by
  have ho := down hm.1 hm.2.1
  rcases red_leave_one ht hn ha.1 with hh|hh
  · exact s_pair_state h hw ho hz ha.1 ha.2.2.2 (inside_signal ha.2.1
      (by rw [hp _ a.property,redReq,ite_eq_left hh]))
  exact reverse_state (s_pair_state h hw ho hz ha.1.symm
    (fun i hi h₁ h₂ => ha.2.2.2 i hi h₂ h₁) (inside_signal ha.2.2.1
      (by rw [hp _ b.property,redReq,ite_eq_left hh])))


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

open Poly.Outer.Direct

variable {T : Fin n → Finset X.Wire}

open Gap.Ear.Wiring Gap.Cover Gap.Slots


theorem s_red_triple_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (ho : ¬ C.Ordinary k) (hh : ThreeCalls X k) (ht : GateAt X T k)
    (hp : ∀ i ∈ fiber k, P i = redReq (X:=X) T (X.requestAt k) i) :
    RedEarns d X w v l k (limit r k) := by
  have he := hh.1
  have hk : k ≠ r := by rintro rfl; simp [hm.1] at he
  have htri : X.ProtectedTriple k :=
    (hm.2.2.2.2 k hk ho).resolve_left (fun hx => by have := hx.1.2.2.1; omega)
  have hg := red_held ht (Mandate.hold_triple (hm.2.2.2.1 k) htri).1 hp
  have hi : toll X P v k = 6 := by norm_num [toll,hg,he]
  obtain ⟨a,b,ha,hd,hs⟩ := red_triple_pair hm htri hh.2.le
  have ho' := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k := fun _ => hm.2.1 k hk
  have hstate := s_red_state (v:=v) h hw hm hz ht hp he.le ha
  by_cases h₀ : C.allowance k = 0
  · have h₁ := s_leaf_pair h hw ho' hx hz ha.1 hstate (hs h₀)
    apply RedEarns.mono (redStation_include h₁)
    rw [hi,limit,base,ite_eq_right hk,h₀]
    push_cast
    linarith
  have hb := Poly.Layout.Physical.ThinPair.bridgeless (C:=C) (k:=k) (a:=a) (b:=b) (.inl hd)
  have hc := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have h₁ := s_weak_pair h hw ho' hx hz ha.1 hstate hb hc hd
  apply RedEarns.mono (redStation_include h₁)
  have hf : (1:ℝ) ≤ C.allowance k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀
  rw [hi,limit,base,ite_eq_right hk]
  linarith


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


open Poly.Unlock Poly.Outer.Direct

open Gap.Shore Gap.Adaptive Gap.Slots


theorem s_red_weak_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i) (ha : ActivePair X k a b)
    (hc : Mandate.Critical C k) (hd : (neigh (Contraction.inside k) a).card = 3)
    (hr : Removable (Contraction.inside k) a) (he : internalDemand X r k ≤ C.allowance k + 2) :
    RedWeakEarns d X w v l k (limit r k) := by
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  have hp := s_pair_state (v:=v) h hw ho hz ha.1 ha.2.2.2 (inside_signal ha.2.1 (hi _ a.property))
  obtain ⟨s,hp,hq⟩ := hp
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := s_released h hw ho hx hz t
  have ht : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed ((mem_cell h k _).mpr (mem_fiber.mp a.property))
      ((mem_cell h k _).mpr (mem_fiber.mp b.property))
      ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  have hd' := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hm' := member_twoConnected C.subcubic k
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by
    rw [Fintype.card_coe]
    exact Wiring.three k (Wiring.nonplain_ring k hc.1)
  have hb := Source.base (hm'.connected hn) (hm'.bridgeless hn)
  have h₁ := red_earns_weak (u:=install (graphInput G,d) w (name d C k) t)
    (r:=rowAt G d w v l) (room_inside h k) hu (room_full h k) (packing_codes h)
    rfl rfl ha.1 hb hd' hd hr hz.accounts.prob s hp hq hf
  apply RedWeakEarns.mono (red_weak_registered ht h₁)
  have h₂ := internal_price (P:=P) (X:=X) (k:=k) hv 2
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr he
  rw [Nat.cast_add] at h₃
  unfold internalPrice at h₂
  push_cast at h₂ h₃
  linarith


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


open Poly.Unlock Poly.Outer.Direct

open Gap.Shore Gap.Adaptive Gap.Slots Gap.Ear.Wiring


theorem s_red_weak_cases (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i) (ha : ActivePair X k a b)
    (hc : Mandate.Critical C k) (he : internalDemand X r k ≤ C.allowance k + 2)
    (hh : ¬LockedSites (Contraction.inside k) a b) :
    RedWeakEarns d X w v l k (limit r k) := by
  have hd (i : ↥(fiber k)) :
      (neigh (Contraction.inside k) i).card = 2 ∨ (neigh (Contraction.inside k) i).card = 3 := by
    rw [X.vertex_measure k Subset.rfl i]
    exact X.degree_range k (nonplain_ring k hc.1) i i.property
  have ht (h₁ : Physical.ThinPair (C:=C) k a b) : InternalDue X r k :=
    ⟨2,⟨a,b,ha.isolated,.inl ⟨rfl,h₁⟩⟩,he⟩
  rcases hd a with da|da
  · exact (s_internal_due_rows h hw hm hv hz hi (ht (.inl da))).red.weak
  rcases hd b with db|db
  · exact (s_internal_due_rows h hw hm hv hz hi (ht (.inr db))).red.weak
  by_cases ht : Removable (Contraction.inside k) a
  · exact s_red_weak_rows h hw hm hv hz hi ha hc da ht he
  have h₁ : Removable (Contraction.inside k) b := by_contra fun h₂ => hh ⟨da,db,ht,h₂⟩
  have h₂ : ActivePair X k b a := ⟨ha.1.symm,ha.2.2.1,ha.2.1,
    fun i hi h₁ h₂ => ha.2.2.2 i hi h₂ h₁⟩
  exact s_red_weak_rows h hw hm hv hz hi h₂ hc db h₁ he


theorem s_red_exceptional (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i) (ha : ActivePair X k a b)
    (hc : Mandate.Critical C k) (he : (X.outs k).card ≤ 2) (hx : C.Exceptional k) :
    RedWeakEarns d X w v l k (limit r k) := by
  have h₄ : Fintype.card ↥(fiber k) = 4 := by
    rw [Fintype.card_coe]
    exact (quartet (C.exceptional_cycle hx).1).1
  have hm' := member_twoConnected C.subcubic k
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by omega
  have hb := Source.base (hm'.connected hn) (hm'.bridgeless hn)
  refine s_red_weak_cases h hw hm hv hz hi ha hc ?_ (unlocked_four hb h₄ ha.1)
  have := C.exceptional_allowance hx
  by_cases hk : k = r
  · subst k
    simp [internalDemand,hm.1]
  rw [internalDemand,ite_eq_right hk]
  omega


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


open Poly.Unlock Poly.Outer.Direct

open Gap.Shore Gap.Adaptive Gap.Slots


theorem s_red_wide_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i) (ha : ActivePair X k a b)
    (hh : RedSupplied (Contraction.inside k) a b)
    (he : internalDemand X r k ≤ C.allowance k + 3) :
    RedWideEarns d X w v l k (limit r k) := by
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  have hp := s_pair_state (v:=v) h hw ho hz ha.1 ha.2.2.2 (inside_signal ha.2.1 (hi _ a.property))
  obtain ⟨s,hp,hq⟩ := hp
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := s_released h hw ho hx hz t
  have ht : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed ((mem_cell h k _).mpr (mem_fiber.mp a.property))
      ((mem_cell h k _).mpr (mem_fiber.mp b.property))
      ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  have h₁ := Unlock.Register.red_wide_earns (u:=install (graphInput G,d) w (name d C k) t)
    (r:=rowAt G d w v l) (room_inside h k) hu (room_full h k) (packing_codes h)
    rfl rfl ha.1 hh hz.accounts.prob s hp hq hf
  apply RedWideEarns.mono (red_wide_registered ht h₁)
  have h₂ := internal_price (P:=P) (X:=X) (k:=k) hv 3
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr he
  rw [Nat.cast_add] at h₃
  unfold internalPrice at h₂
  push_cast at h₂ h₃
  linarith


end Poly.Layout.Physical

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Gap.Accounts Gap.Circle Gap.Missing
private def mFlag (X : Wiring C.packing G) (k : C.Piece) (B : X.Wire → Bool) (x : Fin n) :=
  flag (X.insideAt k x) B

private theorem mFlag_true (B : X.Wire → Bool) (x : Fin n) :
    mFlag X k B x = true ↔ Odd (Accounts.marks X.a X.b (fiber k) B x) := by
  simp only [mFlag,flag,Accounts.marks,Wiring.insideAt,decide_eq_true_eq]

private theorem mFlag_law {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}
    (h : Equipped (X.requestAt k) (fiber k) p B) {x} (hx : x ∈ activeVertices X k) :
    Circle.Marginal p (fun i => mFlag X k (B i) x) (2/3) := by
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  have hg := h.2 x hm
  unfold Wiring.requestAt at hg
  simp only [ite_eq_left he] at hg
  apply hg
  obtain ⟨e,_,_,_,hh,_⟩ := he
  exact ⟨_,of_decide_eq_true hh⟩

private theorem mFlag_sat {x y z : Fin n}
    (B : X.Wire → Bool) (hb : ∀ y, Even (Gap.Source.chosen X.a X.b B y))
    (hs : activeVertices X k = {x,y,z}) (hx : x ≠ y) (hz : x ≠ z) (hy : y ≠ z) :
    Saturated (mFlag X k B x) (mFlag X k B y) (mFlag X k B z) ∨
    (mFlag X k B x = false ∧ mFlag X k B y = false ∧ mFlag X k B z = false) := by
  have he : Even (Accounts.marks X.a X.b (fiber k) B x +
      (Accounts.marks X.a X.b (fiber k) B y + Accounts.marks X.a X.b (fiber k) B z)) := by
    apply tri_even _ hx hz hy (even_total (fun e => (X.physical e).ne))
    intro v hva hvb hvc
    apply X.quiet _ hb
    intro hv h
    have hi : v ∈ activeVertices X k := mem_filter.mpr ⟨hv,h⟩
    rw [hs,mem_insert,mem_insert,mem_singleton] at hi
    grind
  rw [Nat.even_add,Nat.even_add] at he
  have hh (v) := mFlag_true (k:=k) B v
  simp only [← Nat.not_even_iff_odd] at hh
  unfold Circle.Saturated
  cases ha : mFlag X k B x <;> cases hb' : mFlag X k B y <;> cases hc : mFlag X k B z <;>
    first | decide | (have := hh x;have := hh y;have := hh z;grind)

private theorem mFlag_odd {x y z : Fin n}
    (B : X.Wire → Bool) (hb : ∀ y, Even (Gap.Source.chosen X.a X.b B y))
    (hs : activeVertices X k = {x,y,z}) (t : Fin n) :
    Odd (Accounts.marks X.a X.b (fiber k) B t) ↔
      (t = x ∧ mFlag X k B x) ∨ (t = y ∧ mFlag X k B y) ∨ (t = z ∧ mFlag X k B z) := by
  simp_rw [mFlag_true]
  by_cases h : t ∈ activeVertices X k
  · rw [hs,mem_insert,mem_insert,mem_singleton] at h
    grind
  have hx : Even (Accounts.marks X.a X.b (fiber k) B t) :=
    X.quiet B hb _ (fun ht ha => h (mem_filter.mpr ⟨ht,ha⟩))
  rw [hs,mem_insert,mem_insert,mem_singleton] at h
  rw [← Nat.not_even_iff_odd]
  tauto


theorem s_many_three_inputs (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Scoped h hw P l k)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hs : (activeVertices X k).card = 3) (v : Fin n) :
    ∃ (a b c : Fin n) (s : Idx l → Fin 3),
      a ∈ activeVertices X k ∧ b ∈ activeVertices X k ∧ c ∈ activeVertices X k ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ j, (∑ i, if s i = j then weight l i else 0) = 1/3) ∧
      ∀ i, ∀ y ∈ fiber k, Even (threeNeed
        (install (graphInput G,d) w (name d C k) (a.val,b.val,c.val))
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
  obtain ⟨x,y,z,hx,hz',hy,hh⟩ := card_eq_three.mp hs
  have mx : x ∈ activeVertices X k := by rw [hh];simp
  have my : y ∈ activeVertices X k := by rw [hh];simp
  have mz : z ∈ activeVertices X k := by rw [hh];simp
  obtain ⟨hsat,hm⟩ := three_saturated hp hb.prob
    (mFlag_law he mx) (mFlag_law he my) (mFlag_law he mz)
    (fun i => mFlag_sat (B i) (hb.even i) hh hx hz' hy)
  refine ⟨x,y,z,(fun i => omitted (mFlag X k (B i) x) (mFlag X k (B i) y)),
    mx,my,mz,hx,hz',hy,hm,?_⟩
  intro i t ht
  have ht' : Tracks X (fun e => B i (.inr e)) (rowAt G d w v l i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have hm' := ht'.marked (B:=B i) (fun _ => rfl) t ht (hb.even i t)
  refine Nat.even_add.mpr (Iff.trans ?_ (Nat.even_add.mp hm'))
  rw [← Nat.not_odd_iff_even,← Nat.not_odd_iff_even]
  exact not_congr ((trio_odd x y z t hx hz' hy _ _ _ (hsat i)).trans
    (mFlag_odd (B i) (hb.even i) hh t).symm)


end Poly.Layout.Physical

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


private theorem cut_trio {S : Finset (Fin n)}
    {level : Fin n → ℕ} {I : Type} [Fintype I] {rs : I → Common}
    {wt : I → ℝ} {z : ℝ} {u : Station} {s : Trio} {Y : Finset ℕ}
    (hu : ∀ i, Permitted G S v level (rs i) u)
    (hn : ∑ i, wt i = 1)
    (hc : (cut3 u.1.1 s).IsConnected)
    (hj : Cut.Kernel (trioKernel ((cut3 u.1.1 s,u.1.2),u.2.1,[])))
    (hb : Cut.Block (trioKernel ((cut3 u.1.1 s,u.1.2),u.2.1,[])) Y)
    (q : I → Fin 3)
    (ht : ∀ j, (∑ i, if q i = j then wt i else 0) = 1 / 3)
    (hp : ∀ i, ∀ y ∈ S, Even (threeNeed u (q i) y.val + Weave.exitsAt (rs i).2.2 y.val))
    (hf : ∑ i, wt i * (3 * ((pay (rs i) u).length : ℝ)) ≤ z) :
    Earns G S v level rs wt ((cut3 u.1.1 s,u.1.2),u.2.1,[])
      (4 * (u.1.1.card : ℝ) - 6 + z) :=
  Earns.trio (u:=((cut3 u.1.1 s,u.1.2),u.2.1,[])) (r:=rs) (weight:=wt)
    (fun i => permitted3 (hu i) u.1.2 s) hn hc hj hb q ht hp hf


theorem s_red_three_invoice (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i)
    (hs : (activeVertices X k).card = 3) (hh : ThreeTrim d X k) :
    RedEarns3 d X w v l k (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) := by
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k := fun h =>
    hm.2.1 k (fun he => h (mem_fiber.mpr (hv.trans he.symm)))
  obtain ⟨a,b,c,z,ma,mb,mc,ab,ac,bc,ht,hp⟩ := s_many_three_inputs h hw ho hz hi hs v
  let t : Trio := (a.val,b.val,c.val)
  let H := room (graphInput G,d) (name d C k)
  obtain ⟨s,hsk,hb,hd,ha⟩ := hh
  let J := cut3 H s
  let u := install (graphInput G,d) w (name d C k) t
  have mem (i) (hi : i ∈ activeVertices X k) : i.val ∈ J.verts :=
    (mem_cell h k _).mpr (mem_fiber.mp (mem_filter.mp hi).1)
  have hi' : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed (mem _ ma) (mem _ mb) (mem _ mc)
  refine red_three_registered (X:=X) (k:=k) (s:=s) (t:=t) hi' hsk ?_
  obtain ⟨hu,hf⟩ := s_released h hw ho he hz t
  have hwf : J.WF := ⟨(room_inside h k).wf.1,
    fun e he => (room_inside h k).wf.2 e (List.mem_filter.mp he).1⟩
  have hc : J.IsConnected := hb.connected hwf (B:=∅) (by simp) (by simp)
  obtain ⟨hJ,hB⟩ := CycleRun.many_hub hwf hb hd (ha _ ma) (ha _ mb) (ha _ mc)
    (mem _ ma) (mem _ mb) (mem _ mc)
    (fun e => ab (Fin.ext e)) (fun e => ac (Fin.ext e)) (fun e => bc (Fin.ext e))
  have hcell : u.1.1.card = (fiber k).card := CycleRun.cell_size h k
  have hx := cut_trio (u:=u) (s:=s) (rs:=rowAt G d w v l) (wt:=weight l) (z:=toll X P v k)
    hu hz.accounts.prob hc hJ hB z ht hp hf
  rw [hcell] at hx
  exact hx


theorem s_red_three_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (_ha : Mandate.Remaining X r k) (_ho : ¬ C.circlePart k)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i)
    (hs : (activeVertices X k).card = 3) (hh : ThreeTrim d X k)
    (hf : k = r ∨ (X.outs k).card ≤ C.allowance k + 2) :
    RedEarns3 d X w v l k (limit r k) := by
  obtain ⟨q,hq,hc⟩ := s_red_three_invoice h hw hm hv hz hi hs hh
  refine ⟨q,hq,hc.trans ?_⟩
  unfold limit Wiring.base toll
  by_cases he : k = r
  · subst k
    have hm' : v ∈ fiber r := mem_fiber.mpr hv
    simp [hm.1,hm']
    linarith [Nat.cast_nonneg (α:=ℝ) (C.allowance r)]
  have hn : ((X.outs k).card : ℝ) ≤ C.allowance k + 2 := by exact_mod_cast hf.resolve_left he
  rw [ite_eq_right he]
  split <;> linarith


end Poly.Layout.Physical

namespace Poly.Layout.Physical
open Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Shore Gap.Slots Poly.CycleRun


theorem s_red_three_thin_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.circlePart k)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i)
    (hs : (activeVertices X k).card = 3) (hh : ActiveThin X k)
    (hf : k = r ∨ (X.outs k).card ≤ C.allowance k + 2) :
    RedEarns3 d X w v l k (limit r k) :=
  s_red_three_rows h hw hm hv hz ha ho hi hs (three_trim_of_thin h hs hh) hf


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


open Poly.Unlock Poly.Outer.Direct

open Gap.Shore Gap.Adaptive Gap.Slots



theorem s_red_wide_state (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hp : PairState (C:=C) k d w v l a b) (ha : ActivePair X k a b)
    (hh : RedSupplied (Contraction.inside k) a b)
    (he : 4 * ((fiber k).card : ℝ) - 6 + toll X P v k ≤ limit r k) :
    RedWideEarns d X w v l k (limit r k) := by
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  obtain ⟨s,hp,hq⟩ := hp
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := s_released h hw ho hx hz t
  have ht : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed ((mem_cell h k _).mpr (mem_fiber.mp a.property))
      ((mem_cell h k _).mpr (mem_fiber.mp b.property))
      ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  have h₁ := Unlock.Register.red_wide_earns (u:=install (graphInput G,d) w (name d C k) t)
    (r:=rowAt G d w v l) (room_inside h k) hu (room_full h k) (packing_codes h)
    rfl rfl ha.1 hh hz.accounts.prob s hp hq hf
  exact (red_wide_registered ht h₁).mono he


theorem s_red_weak_state (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hp : PairState (C:=C) k d w v l a b) (ha : ActivePair X k a b)
    (hc : Mandate.Critical C k) (hd : (neigh (Contraction.inside k) a).card = 3)
    (hr : Removable (Contraction.inside k) a) (he : 4 * ((fiber k).card : ℝ) - 4 + toll X P v k ≤ limit r k) :
    RedWeakEarns d X w v l k (limit r k) := by
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  obtain ⟨s,hp,hq⟩ := hp
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := s_released h hw ho hx hz t
  have ht : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed ((mem_cell h k _).mpr (mem_fiber.mp a.property))
      ((mem_cell h k _).mpr (mem_fiber.mp b.property))
      ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  have hd' := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hm' := member_twoConnected C.subcubic k
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by
    rw [Fintype.card_coe]
    exact Wiring.three k (Wiring.nonplain_ring k hc.1)
  have hb := Source.base (hm'.connected hn) (hm'.bridgeless hn)
  have h₁ := red_earns_weak (u:=install (graphInput G,d) w (name d C k) t)
    (r:=rowAt G d w v l) (room_inside h k) hu (room_full h k) (packing_codes h)
    rfl rfl ha.1 hb hd' hd hr hz.accounts.prob s hp hq hf
  exact (red_weak_registered ht h₁).mono he


theorem s_red_core_state (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hp : PairState (C:=C) k d w v l a b) (ha : ActivePair X k a b)
    (hh : RedOneSupplied (Contraction.inside k) a b)
    (he : 4 * ((fiber k).card : ℝ) - 4 + toll X P v k ≤ limit r k) :
    RedCoreEarns d X w v l k (limit r k) := by
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  obtain ⟨s,hp,hq⟩ := hp
  let t : Trio := (a.val.val,b.val.val,a.val.val)
  obtain ⟨hu,hf⟩ := s_released h hw ho hx hz t
  have ht : t ∈ Weave.trials (vertices d (name d C k)) :=
    Weave.installed ((mem_cell h k _).mpr (mem_fiber.mp a.property))
      ((mem_cell h k _).mpr (mem_fiber.mp b.property))
      ((mem_cell h k _).mpr (mem_fiber.mp a.property))
  have h₁ := Unlock.Register.red_core_earns (u:=install (graphInput G,d) w (name d C k) t)
    (r:=rowAt G d w v l) (room_inside h k) hu (room_full h k) (packing_codes h)
    rfl rfl ha.1 hh hz.accounts.prob s hp hq hf
  exact (red_core_registered ht h₁).mono he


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


open Poly.Unlock Poly.Outer.Direct

open Gap.Shore Gap.Adaptive Gap.Slots Gap.Ear.Wiring


theorem s_red_unlocked_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (hp : PairState (C:=C) k d w v l a b) (ha : ActivePair X k a b)
    (hc : Mandate.Critical C k)
    (hh : ¬LockedSites (Contraction.inside k) a b)
    (he : 4 * ((fiber k).card : ℝ) - 4 + toll X P v k ≤ limit r k) :
    RedCoreEarns d X w v l k (limit r k) := by
  have hd (i : ↥(fiber k)) :
      (neigh (Contraction.inside k) i).card = 2 ∨ (neigh (Contraction.inside k) i).card = 3 := by
    rw [X.vertex_measure k Subset.rfl i]
    exact X.degree_range k (nonplain_ring k hc.1) i i.property
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  have hb := X.internal_connected k (nonplain_ring k hc.1)
  have ht := (show Subcubic C.packing from C.subcubic).part (fiber k)
  rcases hd a with da|da
  · have h₁ := s_weak_pair h hw ho hx hz ha.1 hp hb ht da
    exact (RedEarns.mono (redStation_include h₁) he).core
  rcases hd b with db|db
  · have h₁ := s_weak_pair h hw ho hx hz ha.1.symm (reverse_state hp) hb ht db
    exact (RedEarns.mono (redStation_include h₁) he).core
  by_cases ht : Removable (Contraction.inside k) a
  · exact (s_red_weak_state h hw hm hv hz hp ha hc da ht he).wide.final.core
  have h₁ : Removable (Contraction.inside k) b := by_contra fun h₂ => hh ⟨da,db,ht,h₂⟩
  have h₂ : ActivePair X k b a := ⟨ha.1.symm,ha.2.2.1,ha.2.1,
    fun i hi h₁ h₂ => ha.2.2.2 i hi h₂ h₁⟩
  exact (s_red_weak_state h hw hm hv hz (reverse_state hp) h₂ hc db h₁ he).wide.final.core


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


open Poly.Unlock Poly.Outer.Direct

open Gap.Shore Gap.Adaptive Gap.Slots Gap.Ear.Wiring

variable {T : Fin n → Finset X.Wire}


theorem s_red_dual_pair (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k)
    (hs : (activeVertices X k).card = 2) (ht : GateAt X T k)
    (hp : ∀ i ∈ fiber k, P i = redReq (X:=X) T (X.requestAt k) i)
    (he : (X.outs k).card ≤ 2) :
    RedCoreEarns d X w v l k (limit r k) := by
  obtain ⟨a,b,hh⟩ := two_active_vertices hs
  have hc := (ring_shape ha ho).1
  have hs' := s_red_state (v:=v) h hw hm hz ht hp (by omega) hh
  obtain ⟨h₆,h₄⟩ := red_pair_prices (P:=P) hm hv he
  by_cases hx : C.Exceptional k
  · have hsize : Fintype.card ↥(fiber k) = 4 := by
      rw [Fintype.card_coe]
      exact (quartet (C.exceptional_cycle hx).1).1
    have hb := X.internal_connected k (nonplain_ring k hc.1)
    exact s_red_unlocked_rows h hw hm hv hz hs' hh hc (unlocked_four hb hsize hh.1)
      (h₄ fun h₀ => by have := C.exceptional_allowance hx; omega)
  by_cases hf : X.EffectiveCorners k
  · by_cases hb : TwinBarrier (C:=C) k a b
    · have hi : RedSupplied (Contraction.inside k) a b := by
        intro m f A hA
        exact RedTwin.supplied hc.1 hx hf hh hb f hA
      exact (s_red_wide_state h hw hm hv hz hs' hh hi h₆).final.core
    have ho' := down hm.1 hm.2.1
    have hu : v ∉ fiber k → X.Outlet k :=
      fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
    have hl := s_leaf_pair h hw ho' hu hz hh.1 hs' (ring_run_supply hc.1 hx hf hh hb)
    exact (RedEarns.mono (redStation_include hl) h₆).core
  obtain ⟨⟨c,hc'⟩,hu⟩ := red_closed_alternative hm ha ho he hx hf
  have hprice := h₄ (fun h₁ h₂ => red_held ht (hu h₁ h₂) hp)
  by_cases hl : LockedSites (Contraction.inside k) a b
  · exact s_red_core_state h hw hm hv hz hs' hh (red_one_supplied hc.1 hx hc' hh hl) hprice
  exact s_red_unlocked_rows h hw hm hv hz hs' hh hc hl hprice


theorem s_red_dual_small (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k) (hp : RingDual X k P)
    (hs : (activeVertices X k).card ≤ 2) :
    RedCoreEarns d X w v l k (limit r k) := by
  rcases hp with ⟨hi,hg⟩|⟨hh,T,ht,hp⟩|⟨hn,hh,_⟩
  · exact (s_red_inactive_gate h hw hm hv hz ha ho hi hg).core
  · by_cases he : (X.outs k).card ≤ 2
    · exact s_red_dual_pair h hw hm hv hz ha ho hh ht hp he
    have hk : k ≠ r := by rintro rfl; simp [hm.1] at he
    have ht' := (hm.2.2.2.2 k hk ho).resolve_left (fun h => he h.1.2.2.1)
    exact (s_red_triple_rows h hw hm hv hz ho ⟨red_protected_count ht',hh⟩ ht hp).core
  have := active_count_ne_one X k
  have h₁ := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  omega


end Poly.Layout.Physical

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


theorem s_collect_dual_small (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Scoped h hw P l k)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.Ordinary k) (hp : RingDual X k P)
    (hs : (activeVertices X k).card ≤ 2) :
    Collect redCoreStation d X w v l k (limit r k) :=
  include_core h (s_red_dual_small h hw hm hv hz ha ho hp hs)


end Poly.Layout.Physical.Remote

end
