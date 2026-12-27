import Poly.DualRunInterior
import Poly.DualRunCut
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
open Gap.Source Gap.Slots

theorem drop_pin (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k)
    (r : C.Piece) (p : ↥(fiber k)) :
    (row (dropTable (job d C r) w) p.val.val).isEmpty = false ↔ ∃ e ∈ X.outs k, X.a e = p.val := by
  rw [List.isEmpty_eq_false_iff,ne_eq,dropTable]
  change (¬ row (ramps (graph (graphInput G,d) w.1) (physicalRanks d w)) p.val.val = []) ↔ _
  rw [(tape h hw).empty_iff (lists_drops h hw p.val),←ne_eq,ne_empty_iff_nonempty]
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨ha,hl⟩ := (mem_filter.mp he).2
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,ha.symm ▸ p.property,?_⟩,ha⟩
    exact fun hb => hl.ne (X.level_eq k hb p.property)
  rintro ⟨e,he,ha⟩
  obtain ⟨_,hi,hj⟩ := mem_filter.mp he
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,ha,by rw [←ha];exact ho e hi hj⟩⟩

theorem regionCheck_iff (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k) {s : Trio} :
    regionCheck (job d C r) w (name d C k) s = true ↔
    ∃ p q : ↥(fiber k), Region (subGraph d C k s) p q ∧
      (∃ e ∈ X.outs k, X.a e = p.val) ∧ (∃ e ∈ X.outs k, X.a e = q.val) := by
  have H := room_read h k s
  let J := cut3 (room (graphInput G,d) (name d C k)) s
  have hd := Shore.down ((show Subcubic C.packing from C.subcubic).part (fiber k)) (sub_le h k s)
  change twoPins (order d) J (dropTable (job d C r) w) = true ↔ _
  simp only [twoPins,List.any_eq_true,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true']
  constructor
  · rintro ⟨i,hi,j,hj,⟨⟨⟨hn,hp⟩,hq⟩,hc⟩,hs⟩
    obtain ⟨p,rfl⟩ := (H.names _).mp hi
    obtain ⟨q,rfl⟩ := (H.names _).mp hj
    have hn' : p ≠ q := fun he => hn (by rw [he])
    obtain ⟨⟨hl,hr⟩,hu⟩ := (central_iff H p q).mp hc
    exact ⟨p,q,⟨hn',hd,hu,hl,hr,(cut_iff h k s p q hn').mp hs⟩,
      (drop_pin h hw ho r p).mp hp,(drop_pin h hw ho r q).mp hq⟩
  rintro ⟨p,q,hg,hp,hq⟩
  exact ⟨_,H.named p,_,H.named q,
    ⟨⟨⟨H.inj.ne hg.distinct,(drop_pin h hw ho r p).mpr hp⟩,(drop_pin h hw ho r q).mpr hq⟩,
     (central_iff H p q).mpr ⟨⟨hg.left,hg.right⟩,hg.inside⟩⟩,(cut_iff h k s p q hg.distinct).mpr hg.cuts⟩

end Poly.Layout.Physical.Remote
