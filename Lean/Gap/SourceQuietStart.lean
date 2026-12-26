import Gap.SourceMixedRing
import Gap.SourceTwoQuiet
import Gap.AdaptiveMobile
import Gap.AdaptiveHot

/-! Transfer the two-site patch to a selected ear wiring. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

theorem quiet_data (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hz : Narrow X.a X.b (fiber k) Z)
    (hquiet : ∀ v ∈ Z, ¬ X.Active k v) :
    Quiet (inside k) (X.face k).Effective (Blocks.shore (fiber k) Z) :=
  ⟨X.minimal_shore hz,fun _ hi h => hquiet _ (Blocks.mem_shore.mp hi)
    (X.active_face C.subcubic h),X.quiet_ends hr hex ha hz hquiet⟩

theorem fare_patch (hd : X.Down k)
    (hout : X.outs k = {i,j}) (hi : X.a i = p.val) (hj : X.a j = q.val) (hne : p ≠ q)
    {S : Finset ↥(fiber k)} (hz : Quiet (inside k) (X.face k).Effective S)
    (hp : p ∉ S) (hq : q ∉ S)
    (he : Start (inside k) (X.face k).Effective S p q) :
    X.ReadyFare k ∅ (base k) := by
  have heq : i ≠ j := fun h => hne (Subtype.ext (hi.symm.trans ((congrArg X.a h).trans hj)))
  obtain ⟨e,rfl,_⟩ := X.face_exit (show i ∈ X.outs k by simp [hout])
  obtain ⟨d,rfl,hqd,_⟩ := X.face_exit (show j ∈ X.outs k by simp [hout])
  have hq' : Exit (X.face k) q d := ⟨hqd.incident,hqd.site.trans (Subtype.ext hj)⟩
  have hs := (show Subcubic C.packing from C.subcubic).part (fiber k)
  exact @fare_of_quote V _ _ G C X k p q d e hd hout hi hj heq
    (@Quiet.mobile C.Piece ↥(fiber k) ↥X.labels _ _ _ _ _ (inside k) p q (X.face k) d S
      hz hs hp hq hne hq' he e)


theorem fare_hot (hk : C.RingMember k) (hn : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hq' : (neigh (inside k) q).card = 3)
    (hhot : ∀ S, p ∉ S → q ∉ S → Rich (inside k) S → ∃ v ∈ S, (X.face k).Effective v)
    (h₀ : ∃ S, p ∉ S ∧ q ∉ S ∧ Rich (inside k) S)
    (ho : X.Down k) (hout : X.outs k = {i,j}) (hi : X.a i = p.val) (hj : X.a j = q.val)
    (hne : p ≠ q) (hl : X.Away k (C.owner (X.b i)) (C.owner (X.b j)))
    :
    X.ReadyFare k ∅ (base k) := by
  have he' : i ∈ X.outs k := by rw [hout];simp
  have hd' : j ∈ X.outs k := by rw [hout];simp
  have heq : i ≠ j := fun h => hne (Subtype.ext (hi.symm.trans ((congrArg X.a h).trans hj)))
  have hnp : ¬ Contraction.Plain k := fun h =>
    hne (Subtype.ext (h _ _ (mem_fiber.mp p.property) (mem_fiber.mp q.property)))
  have h₃ : 3 ≤ Fintype.card ↥(fiber k) := by rw [Fintype.card_coe];exact three k hnp
  have h₂ := member_twoConnected C.subcubic k
  have hs : Subcubic C.packing := C.subcubic
  obtain ⟨e,rfl,hpe,hte⟩ := X.face_exit he'
  obtain ⟨d,rfl,hqd,htd⟩ := X.face_exit hd'
  have hp : Exit (X.face k) p e := ⟨hpe.incident,hpe.site.trans (Subtype.ext hi)⟩
  have hq : Exit (X.face k) q d := ⟨hqd.incident,hqd.site.trans (Subtype.ext hj)⟩
  have hlink : (X.face k).Linked p q := ⟨e,d,_,_,hp.site,hq.site,hte,htd,hl⟩
  have hr : Mobile X.firstEnd X.lastEnd k
      (Assessed X.firstEnd X.lastEnd (Quote (inside k) (X.face k) p q d e)) := by
    exact Source.mobile_hot (V:=↥(fiber k)) (D:=↥X.labels) (X:=C.Piece)
      (G:=inside k) (L:=X.face k) (h₂.connected h₃) (h₂.bridgeless h₃) (hs.part _)
      (ring_pair (C:=C) hnp) (fun i hi hu =>
      X.face_active i.property (X.active_corners ha i (mem_filter.mp hi).2 hu)) (ring_triangle hk hn) hq' hhot h₀
      hne hlink hq hp
  exact @fare_of_quote V _ _ G C X k p q d e ho hout hi hj heq hr

end Gap.Ear.Wiring
