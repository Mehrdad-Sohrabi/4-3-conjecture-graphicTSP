import Poly.AllAvailable
import Poly.AllPlans
import Poly.DualRunDraft
import Poly.RedRunStageDraft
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

namespace All
open Gap.Labelled Gap.Circle.Stem

theorem leaf_clean (h : Recorded d C) (hw : Written d C X w) (hd : Downward X)
    (hn : (fiber k).Nonempty) (he : All.pickList d C w r k = [])
    {F : Fin n → ℕ} {A B : X.Wire → Fin n} (hb : LeafWork X r k F P A B) :
    Clean h hw P r k := by
  unfold Clean
  rw [he]
  refine ⟨by simp,?_⟩
  intro i hi hne
  have hm : (P i).Nonempty := by
    obtain ⟨e,he⟩ := hne
    exact ⟨e.val,(mem_filter.mp he).2⟩
  obtain ⟨hc,hh,e,f,x,y,he,hf,hx,hy,ho⟩ := (hb.draft hd hn).1 _ hi hm
  refine ⟨?_,fun g hg => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hh (mem_filter.mp hg).2)).2⟩,
    ⟨e,by simp⟩,⟨f,by simp⟩,x,y,?_,?_,hx,hy,?_⟩
  · rw [← hc]
    refine card_bij (fun e _ => e.val) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ he => Subtype.ext he) ?_
    intro g hg
    exact ⟨⟨g,by simp⟩,mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩
  · simpa [Outer.Pruned.restrict] using he
  · simpa [Outer.Pruned.restrict] using hf
  intro U hu
  exact ho U (fun m => hu ⟨m,by simp⟩)

theorem plain_plan (h : Recorded d C) (hw : Written d C X w)
    {D : List ℕ} {A : List Sheet} (he : All.pickList d C w r k = D)
    (hl : patches (job d C r) w (name d C k) = A)
    (hs : Remote.Offer.Pages (job d C r) w (name d C k) D A)
    (hv : ∀ i, ∀ e ∈ P i, ((encoding h hw).idx e).val ∉ D)
    (hb : Mandate.Draft G (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val)
      (fiber k) X.level (decide (k = r)) (limit r k + 2 * A.length)
      (Outer.Pruned.restrict (encoding h hw) D P)) :
    Clean h hw P r k ∧ Plans h hw r k P := by
  subst D
  subst A
  exact ⟨⟨fun i _ => hv i,hb.1⟩,.inl ⟨hs,hb⟩⟩

set_option maxHeartbeats 520000 in
theorem certify (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hx : ∀ k, Leaves d C w r k → Mandate.Remaining X r k) (hk : Selected d C w r k) :
    Supports X k (subGraph d C k (chosen (job d C r) w (name d C k)).1) ∧
    ∃ P, Outer.Requests (encoding h hw) (tickets (job d C r) w (name d C k)) P ∧
      Clean h hw P r k ∧ Plans h hw r k P := by
  have hd := Physical.down hm.1 hm.2.1
  obtain ⟨hl,hc,hs⟩ := (pruneEligible_iff h hw).mp hk
  have ho : ¬ C.Ordinary k := fun h => hc (Cover.Installed.closed_circle X h)
  have ha := hx k hl
  have hn := nonplain_ring k (ring_shape ha ho).1.1
  have h₃ := Gap.Ear.Wiring.three k hn
  obtain ⟨o,hcho,hm'⟩ : ∃ o, chosen (job d C r) w (name d C k) = o ∧
      o ∈ options (job d C r) w (name d C k) :=
    ⟨_,rfl,chosen_mem (available h hw hm hl ha ho hs)⟩
  rw [hcho]
  let D := localDrop (job d C r) w (name d C k) o.1
  let L := o.2.2
  have hd' : All.pickList d C w r k = D := by
    unfold All.pickList All.selection
    rw [hcho]
  have hsel : selection (job d C r) w (name d C k) = D := hd'
  obtain ⟨_,hz⟩ := (options_iff (r:=r) (k:=k) h).mp hm'
  rcases hz with ⟨h₀,hy,hb,hp⟩|⟨h₁,hy,hb,hp⟩|⟨h₂,hy,hb,hp⟩|⟨h₄,hy,hb,_,hkeep⟩
  · have hT : tickets (job d C r) w (name d C k) = localTickets (job d C r) w D := by
      simp [tickets,hcho,hsel,h₀]
    have hL : patches (job d C r) w (name d C k) = L := by
      simp [patches,hcho,h₀,L]
    obtain ⟨P,hP,hv,ht⟩ := local_ticket_spec h hw r D
    have hr := (canTrimWith_iff (k:=k) (r:=r) (A:=D) (b:=L.length) h).mp hb
    have hy' := sub_member h hw r k o.1 hy h₃
    have hs' := (liveTape h hw D).draft_total (liveFits h hw hd k D)
      (fun e => X.physical e.val) hy' (ht k) hr.1 hr.2
    exact ⟨.inl ((sub_strong h k o.1).mp hy),P,by rw [hT]; exact hP,
      plain_plan (r:=r) (k:=k) h hw (D:=D) hd' hL hp hv hs'⟩
  · have hT : tickets (job d C r) w (name d C k) = dualTicketsWith (job d C r) w (name d C k) D L.length := by
      simp [tickets,hcho,hsel,h₁,L]
    have hL : patches (job d C r) w (name d C k) = L := by
      simp [patches,hcho,h₁,L]
    obtain ⟨P,hP,hv,ht⟩ := dual_draft_with h hw hd r k D L.length
    exact ⟨.inr ((regionCheck_iff (r:=r) (s:=o.1) h hw (hd k)).mp hy),P,by rw [hT]; exact hP,
      plain_plan (r:=r) (k:=k) h hw (D:=D) hd' hL hp hv (ht hb)⟩
  · have hT : tickets (job d C r) w (name d C k) = stageTickets (job d C r) w (name d C k) D := by
      simp [tickets,hcho,hsel,h₂]
    have hL : patches (job d C r) w (name d C k) = [] := by
      simp [patches,hcho,h₂,hp]
    obtain ⟨P,hP,hv,ht⟩ := stage_draft h hw hd r k D
    refine ⟨.inl ((sub_strong h k o.1).mp hy),P,by rw [hT]; exact hP,
      plain_plan (r:=r) (k:=k) h hw (D:=D) hd' hL (Remote.Offer.empty _ _ _ _) hv ?_⟩
    simpa only [List.length_nil,Nat.cast_zero,mul_zero,add_zero] using ht hb
  have hT : tickets (job d C r) w (name d C k) = leafRows (job d C r) w (name d C k) := by
    simp [tickets,hcho,h₄]
  have hL : patches (job d C r) w (name d C k) = [leafAward (job d C r) w (name d C k)] := by
    simp [patches,hcho,h₄]
  have hD : All.pickList d C w r k = [] := by
    rw [hd']
    unfold D
    rw [hkeep,stage_drop]
  have hkr : k ≠ r := by
    change (name d C k != name d C r && !(LeafSearch.bids checkedLeafPass (job d C r) w (name d C k)).isEmpty) = true at hb
    rw [Bool.and_eq_true,bne_iff_ne,(name_inj h).ne_iff] at hb
    exact hb.1
  obtain ⟨P,hP,Z,x,y,e,f,hz,F,A,B,hwork,hpass⟩ := leaf_award h hw hd hb
  exact ⟨.inl ((sub_strong h k o.1).mp hy),P,by rw [hT]; exact hP,
    leaf_clean h hw hd (card_pos.mp ((by decide : 0 < 3).trans_le h₃)) hD hwork,
    .inr ⟨hD,hkr,_,hL,Z,x,y,e,f,hz,F,A,B,hwork,hpass⟩⟩

end All
end Poly.Layout.Physical.Remote
