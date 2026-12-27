import Poly.UnlockLeafStation

/-! # Strict terminal offers including quiet cubic eliminations -/
namespace Poly.Unlock.Bud
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM
open Finset Gap Gap.Shore Gap.Slots Gap.Source Gap.Source.Leaf Gap.Adaptive
open Poly.Unlock.Seam Poly.Block Poly.Trim
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r a : V}

theorem from_remove (h : Remove.Wins G r a) : Supplied G r a := by
  intro n f A hA
  obtain ⟨B,hb,ht⟩ := h f hA
  apply table_names f
  apply choose_spec hA
  exact ⟨B,List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hb)),table_good ht⟩

open Gap.Ear Gap.Ear.Wiring Gap.Contraction Gap.Accounts Gap.Missing
variable {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {p q : ↥(fiber k)}

theorem cubic (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : p ≠ q)
    (dp : (neigh (inside k) p).card = 3) (dq : (neigh (inside k) q).card = 3)
    (hq : ∀ v, Inner p q v → ¬ X.Active k v.val)
    (he : Removable (inside k) p ∨ Removable (inside k) q) :
    Supplied (inside k) p q := by
  by_cases haway : ∀ S : Finset ↥(fiber k), p ∉ S → q ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2
  · exact supplied (Seam.ring hr hex hne (X.cubic_outside (X.active_corners ha) hne hq) haway)
  push Not at haway
  obtain ⟨S,hps,hqs,i,hi,hc,hcut⟩ := haway
  have hs : Rich (inside k) S := ⟨hcut,i,hi,hc⟩
  obtain ⟨Z,hZ,hm⟩ := X.shrink_rich (nonplain_ring k hr) hs hps
  have h₁ : p.val ∉ Z := fun h => hps (by simpa using hZ h)
  have h₂ : q.val ∉ Z := fun h => hqs (by simpa using hZ h)
  have hq' (v : V) (hv : v ∈ Z) : ¬ X.Active k v :=
    hq ⟨v,hm.sub.1 hv⟩ ⟨fun he => h₁ (congrArg Subtype.val he ▸ hv),
      fun he => h₂ (congrArg Subtype.val he ▸ hv)⟩
  obtain ⟨x,y,a,b,hxy,ha,hb,hx,hy,hh⟩ := X.prepare_quiet hr hex ha hm hq'
  have hp' : p ∉ Blocks.shore (fiber k) Z := mt Blocks.mem_shore.mp h₁
  have hq'' : q ∉ Blocks.shore (fiber k) Z := mt Blocks.mem_shore.mp h₂
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  apply from_remove
  rcases he with he|he
  · exact Remove.removable (X.minimal_shore hm) hd hp' hq'' hne dp he hxy ha hb hx hy hh
  exact Remove.Wins.flip (Remove.removable (X.minimal_shore hm) hd hq'' hp' hne.symm dq he hxy ha hb hx hy hh)

theorem quiet_or_disjoint (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : p ≠ q)
    (hq : ∀ v, Inner p q v → ¬ X.Active k v.val) :
    Supplied (inside k) p q ∨
      ∃ S T, Rich (inside k) S ∧ Rich (inside k) T ∧ Disjoint S T ∧
        p ∉ S ∧ p ∉ T ∧ q ∉ S ∧ q ∉ T := by
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hk := nonplain_ring k hr
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by rw [Fintype.card_coe];exact three k hk
  have hc := member_twoConnected C.subcubic k
  have hb := Source.base (hc.connected hn) (hc.bridgeless hn)
  have deg₂ (i j : ↥(fiber k)) (hij : i ≠ j) (h : (neigh (inside k) i).card ≠ 3) :
      (neigh (inside k) i).card = 2 := by
    have hl := hb {i} i (mem_univ _) (mem_singleton_self _) j (mem_univ _)
      (mt mem_singleton.mp hij.symm)
    rw [Shore.singleton] at hl
    have hu : (neigh (inside k) i).card ≤ 3 := hd i
    omega
  by_cases dp : (neigh (inside k) p).card = 3
  · by_cases dq : (neigh (inside k) q).card = 3
    · by_cases he : Removable (inside k) p ∨ Removable (inside k) q
      · exact .inl (cubic X hr hex ha hne dp dq hq he)
      have hall (v : ↥(fiber k)) (hv : C.Corner v.val) : (neigh (inside k) v).card = 3 := by
        by_cases h : v = p
        · exact h.symm ▸ dp
        by_cases h' : v = q
        · exact h'.symm ▸ dq
        exact X.cubic_outside (X.active_corners ha) hne hq v hv h h'
      exact .inr (two_rich hb (quiet_fork hk hall dp) (quiet_fork hk hall dq)
        (mt Or.inl he) (mt Or.inr he))
    have h' : Serves (inside k) q p := Seam.quiet X hr hex ha hne.symm (deg₂ q p hne.symm dq)
      (fun v hv => hq v ⟨hv.2,hv.1⟩)
    exact .inl (from_remove (Remove.Wins.flip (Remove.use_whole (G:=inside k) (p:=q) (q:=p) h')))
  exact .inl (supplied (Seam.quiet X hr hex ha hne (deg₂ p q hne dp) hq))

end Poly.Unlock.Bud
