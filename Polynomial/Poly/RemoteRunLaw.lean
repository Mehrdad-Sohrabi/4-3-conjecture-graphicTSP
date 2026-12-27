import Poly.RemoteRunRows
import Poly.RemoteRunTime

/-! # The joint law on the redirected graph

All conclusions below read bits using the *original* physical indices.
Every selected pair is hit, and off the list the previous gates remain
equipped. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Poly.Kernel
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

theorem bundled (ho : Downward X) (hL : Oriented h hw r S L)
    (hq : Outer.Requests (encoding h hw) T P) (hb : Bundle P X.a X.b) :
    Outer.Bundled (code ho hL) (req L P)
      (Outer.joint (graphOn (job d C r) w S,rowsOn (job d C r) w S T)) := by
  have ha := same L
  have hl (e) : left L e ≠ right L e := by
    have hn := (Batch.valid L).loopless e
    rcases ha e with ⟨hi,hj⟩|⟨hi,hj⟩ <;> rw [hi,hj]
    · exact hn
    exact hn.symm
  have he : Bundle (req L P) (Batch.source L) X.b :=
    Batch.register L (fun _ => P) C.subcubic (fun _ _ => hb)
  exact (requests ho hL hq).bundle hl (ha.bundled he) (ha.robust (Batch.valid L).solid)

variable {ho : Downward X} {hL : Oriented h hw r S L} {p : Coupling.Law (List Bool)}

theorem law (hz : Outer.Bundled (code ho hL) (req L P) p) :
    Accounts.Law (Batch.source L) X.b (weight p) ((encoding h hw).row p) :=
  (same L).symm.law hz.accounts

theorem equip (hz : Outer.Bundled (code ho hL) (req L P) p) (k : C.Piece) :
    Equipped (Batch.requests L (fun _ => P) k) (fiber k) (weight p) ((encoding h hw).row p) :=
  hz.localize fun _ hv => by rw [req,show C.owner _ = k from mem_fiber.mp hv]

theorem original (hz : Outer.Bundled (code ho hL) (req L P) p) (hl : L k = none) :
    Equipped P (fiber k) (weight p) ((encoding h hw).row p) :=
  hz.localize fun _ hv => same_req hl hv

theorem hit (hz : Outer.Bundled (code ho hL) (req L P) p) (hl : L k ≠ none)
    (i : Idx p) : ∃ e ∈ X.outs k, (encoding h hw).row p i e = true := by
  obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp hl
  have he : req L P (X.a l.e) = X.outs k := by
    rw [changed_req hl l.left,Pivot.request,ite_eq_left rfl]
  have ht := hz.hits i (X.a l.e)
  rw [he] at ht
  exact ht l.size

end Poly.Layout.Physical.Remote
