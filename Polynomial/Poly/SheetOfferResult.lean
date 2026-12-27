import Poly.SheetOfferPages
import Poly.SheetOfferThin
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}

open Gap.Source Gap.Links Gap.Labelled Gap.Circle.Stem

theorem sheets_from_sinks (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hl : X.LinkedExits k) (hu : ExitShape X r k p q)
    (hq : (Missing.ports X.a X.b (fiber k) q.val).card = 1) (hk : k ≠ r)
    (hr : RedSinks X k p q) :
    let j := job d C r
    let i := name d C k
    ∃ s ∈ skips3 (room j.1 i), regionCheck j w i s = true ∧ ∃ L : List Sheet,
      (L=[] ∨ (∃ u, L=[u]) ∨ (∃ u v, L=[u,v] ∧ ∀ a ∈ u.1.1, a ∉ v.1.1)) ∧
      (∀ u ∈ L, u ∈ sheets j.1 w i ∧ checkedQuiet j w i (localDrop j w i s) u = true) ∧
      canDualWith j w i (localDrop j w i s) L.length = true := by
  intro j i
  obtain ⟨s,hs,hy,hz⟩ := red_sinks h hw ho hl hu hq hk hr
  refine ⟨s,hs,hy,?_⟩
  rcases hz with hx|⟨hd,hx,U,hu'⟩
  · exact ⟨[],.inl rfl,by simp,hx⟩
  obtain ⟨u,hl'⟩ := Offer.single h hw r ho hu (D:=[]) (by intro _ _ _ _; simp) hu'
  have he : localDrop j w i s = [] := hd
  rw [he]
  exact ⟨[u],hl'.1,hl'.2,hx⟩

set_option maxHeartbeats 850000 in
theorem sheets_from_options (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hu : ExitShape X r k p q) (hr : RedOptions X k p q) :
    let j := job d C r
    let i := name d C k
    ∃ s ∈ skips3 (room j.1 i), Cut.Strong (cut3 (room j.1 i) s) 2 ∧ ∃ L : List Sheet,
      (L=[] ∨ (∃ u, L=[u]) ∨ (∃ u v, L=[u,v] ∧ ∀ a ∈ u.1.1, a ∉ v.1.1)) ∧
      (∀ u ∈ L, u ∈ sheets j.1 w i ∧ checkedQuiet j w i (localDrop j w i s) u = true) ∧
      canTrimWith j w i (localDrop j w i s) L.length = true := by
  intro j i
  obtain ⟨c,hc,hopt⟩ := hr
  have hn : ¬Contraction.Plain k :=
    fun hn => hc.1 (Subtype.ext (hn _ _ (mem_fiber.mp c.property) (mem_fiber.mp p.property)))
  have hb := X.internal_connected k hn
  have h₃ := Gap.Ear.Wiring.three k hn
  obtain ⟨sf,hsf,hfull,hd⟩ := region_full h w r k
  have hstrong : Cut.Strong (cut3 (room j.1 i) sf) 2 :=
    (sub_strong h k sf).mpr (by rw [hfull];exact hb)
  have hsafe : Offer.SafePatches h hw p q (localDrop j w i sf) := by
    intro _ _ _ _
    change _ ∉ localDrop (job d C r) w (name d C k) sf
    rw [hd]
    simp
  dsimp only at hopt
  rcases hopt with ht|⟨ht,ha⟩|ha
  · obtain ⟨s,hs,hy,ht₁,ht₂⟩ := thin_skip h ht
    refine ⟨s,hs,hy,[],.inl rfl,by simp,
      canTrimWith_of_order h hw ho hy h₃ hu hc 0 ∅ (empty_subset _) (by simp) (fun _ => ht₁) ?_⟩
    intro hne _
    rwa [ite_eq_right hne] at ht₂
  · rcases ht with he|ht|ht
    · obtain ⟨L,hL,hc'⟩ := Offer.one h hw r ho hu hsafe ha
      exact ⟨sf,hsf,hstrong,L,hL.1,hL.2,
        canTrimWith_of_order h hw ho hstrong h₃ hu hc L.length {c.val}
          (singleton_subset_iff.mpr c.property) (by rwa [card_singleton])
          (fun hh => (hh (mem_singleton_self _)).elim) (fun hne => (hne he).elim)⟩
    · obtain ⟨s,hs,hy,h₁,h₂⟩ := Offer.thin_site h hb ht
      have hd' : Offer.SafePatches h hw p q (localDrop j w i s) :=
        fun _ hs => Offer.safe_site h hw r hy h₂ hs (fun hh => hs.2.2.1 c hh hc.2.2)
      obtain ⟨L,hL,hc'⟩ := Offer.one h hw r ho hu hd' ha
      exact ⟨s,hs,hy,L,hL.1,hL.2,
        canTrimWith_of_order h hw ho hy h₃ hu hc L.length {q.val}
          (singleton_subset_iff.mpr q.property) (by rwa [card_singleton])
          (fun _ => h₁) (fun _ hh => (hh (mem_singleton_self _)).elim)⟩
    obtain ⟨s,hs,hy,h₁,h₂⟩ := Offer.thin_site h hb ht
    have hd' : Offer.SafePatches h hw p q (localDrop j w i s) :=
      fun _ hs => Offer.safe_site h hw r hy h₂ hs hs.2.1
    obtain ⟨L,hL,hc'⟩ := Offer.one h hw r ho hu hd' ha
    exact ⟨s,hs,hy,L,hL.1,hL.2,
      canTrimWith_of_order h hw ho hy h₃ hu hc L.length {c.val}
        (singleton_subset_iff.mpr c.property) (by rwa [card_singleton])
        (fun hh => (hh (mem_singleton_self _)).elim) (fun _ _ => h₁)⟩
  obtain ⟨L,hL,hc'⟩ := Offer.two h hw r ho hu hsafe ha
  have hcard : ({c.val,q.val} : Finset (Fin n)).card ≤ 2 := by
    exact (card_insert_le _ _).trans (le_of_eq (by rw [card_singleton]))
  exact ⟨sf,hsf,hstrong,L,hL.1,hL.2,
    canTrimWith_of_order h hw ho hstrong h₃ hu hc L.length {c.val,q.val}
      (insert_subset c.property (singleton_subset_iff.mpr q.property)) (hcard.trans hc')
      (fun hh => (hh (by simp)).elim) (fun _ hh => (hh (by simp)).elim)⟩

end Poly.Layout.Physical.Remote
