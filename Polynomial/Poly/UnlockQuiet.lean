import Poly.UnlockShore
import Poly.UnlockBlendTime
import Poly.UnlockPrepare

/-! # The strict terminal machine for an arbitrary quiet thin piece -/
namespace Gap.Ear.Wiring
open Poly.Unlock Poly.Unlock.Seam Poly.Trim GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

theorem terminal_table {n : ℕ} (f : Fin n ≃ ↥(fiber k)) {A : Rows}
    (hA : Codes A ((inside k).comap f)) (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : p ≠ q) (dp : (neigh (inside k) p).card = 2)
    (hq : ∀ v, Inner p q v → ¬ X.Active k v.val) :
    Table f (inside k) p q (whole (A,coords f p,coords f q)) := by
  by_cases haway : ∀ S : Finset ↥(fiber k), p ∉ S → q ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2
  · have hh := (member_machine (s:=p) (t:=q)).2 f hA hr hex hne
      (X.cubic_outside (X.active_corners ha) hne hq) haway
    apply table_names f
    apply choose_spec hA
    exact ⟨_,List.mem_cons_self,table_good hh⟩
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
  have cuts := all_edges (X.minimal_shore hm).size hxy ha hb hx hy
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by
    rw [Fintype.card_coe]
    exact three k (nonplain_ring k hr)
  have hc := member_twoConnected C.subcubic k
  exact shore_wins hA (Source.base (hc.connected hn) (hc.bridgeless hn)) hd hne dp.le
    (X.minimal_shore hm).size ha hb hp' hq'' hxy hx hy cuts hh

theorem terminal_machine :
    RunsInPolyTime ERoute EP whole ∧
    ∀ {n : ℕ} (f : Fin n ≃ ↥(fiber k)) {A : Rows}, Codes A ((inside k).comap f) →
      C.RingMember k → ¬ C.Exceptional k → X.EffectiveCorners k → p ≠ q →
      (neigh (inside k) p).card = 2 → (∀ v, Inner p q v → ¬ X.Active k v.val) →
      Table f (inside k) p q (whole (A,coords f p,coords f q)) :=
  ⟨runsInPolyTime_of_computableInPolyTime whole_time,fun f => X.terminal_table f⟩

end Gap.Ear.Wiring
