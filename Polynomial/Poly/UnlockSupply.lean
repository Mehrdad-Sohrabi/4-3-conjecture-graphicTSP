import Poly.UnlockDetached
import Poly.UnlockCubic

/-! # A uniform terminal supplier with explicit physical witnesses
The same input yields a strict candidate, a weak fallback and the list
of strict candidates on induced sides. In the quiet case the only
alternative to a verified strict pair is certified by two disjoint
entries of the computed list. -/
namespace Poly.Unlock
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Trim Poly.Unlock.Seam
open Finset Gap Gap.Adaptive Gap.Slots Gap.Shore Gap.Source
open Gap.Ear Gap.Ear.Wiring Gap.Contraction Gap.Accounts Gap.Missing
open scoped Classical

abbrev Stock := Trim.Pair × Trim.Pair × List Detached.Entry
abbrev EStock := encPair EP (encPair EP (encList Detached.EEntry))

def supply (r : Route) : Stock := (Bud.solve r,Basic.weak r,Detached.list r.1)

theorem supply_time : ComputableInPolyTime supply ERoute EStock :=
  Bud.solve_time.prod (Basic.weak_time.prod (Detached.list_time.comp (fst _ _)))

theorem supply_machine : RunsInPolyTime ERoute EStock supply :=
  runsInPolyTime_of_computableInPolyTime supply_time

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {p q : ↥(fiber k)}
    {n : ℕ} (f : Fin n ≃ ↥(fiber k)) {A : Rows}

theorem single_shore (hA : Codes A ((inside k).comap f))
    (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hq : ∀ v, Inner p q v → ¬ X.Active k v.val)
    {S : Finset ↥(fiber k)} (hs : Rich (inside k) S) (hp' : p ∉ S) (hq' : q ∉ S) :
    ∃ U ⊆ S, Shore.d (inside k) U = 2 ∧ Detached.Realized f (inside k) U (Detached.list A) := by
  obtain ⟨Z,hZ,hm⟩ := X.shrink_rich (nonplain_ring k hr) hs hp'
  have h₁ : p.val ∉ Z := fun h => hp' (by simpa using hZ h)
  have h₂ : q.val ∉ Z := fun h => hq' (by simpa using hZ h)
  have hq'' (v : V) (hv : v ∈ Z) : ¬ X.Active k v :=
    hq ⟨v,hm.sub.1 hv⟩ ⟨fun he => h₁ (congrArg Subtype.val he ▸ hv),
      fun he => h₂ (congrArg Subtype.val he ▸ hv)⟩
  obtain ⟨x,y,a,b,hxy,ha',hb,hx,hy,hh⟩ := X.prepare_quiet hr hex ha hm hq''
  have hz := X.minimal_shore hm
  refine ⟨_,?_,hz.size,Detached.realize hA hz.base hz.size hxy ha' hb hx hy hh⟩
  intro v hv
  simpa using hZ (Blocks.mem_shore.mp hv)

theorem quiet_supply (hA : Codes A ((inside k).comap f))
    (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : p ≠ q)
    (hq : ∀ v, Inner p q v → ¬ X.Active k v.val) :
    let out := supply (A,coords f p,coords f q)
    Table f (inside k) p q out.1 ∨
      ∃ S T, Disjoint S T ∧ p ∉ S ∧ p ∉ T ∧ q ∉ S ∧ q ∉ T ∧
        d (inside k) S = 2 ∧ d (inside k) T = 2 ∧
        Detached.Realized f (inside k) S out.2.2 ∧ Detached.Realized f (inside k) T out.2.2 := by
  rcases Bud.quiet_or_disjoint X hr hex ha hne hq with h|⟨S,T,hs,ht,hdis,hps,hpt,hqs,hqt⟩
  · exact .inl (h f hA)
  obtain ⟨U,hu,du,bu⟩ := single_shore X f hA hr hex ha hq hs hps hqs
  obtain ⟨W,hw,dw,bw⟩ := single_shore X f hA hr hex ha hq ht hpt hqt
  exact .inr ⟨U,W,(hdis.mono_left hu).mono_right hw,mt (@hu p) hps,mt (@hw p) hpt,
    mt (@hu q) hqs,mt (@hw q) hqt,du,dw,bu,bw⟩

end Poly.Unlock
