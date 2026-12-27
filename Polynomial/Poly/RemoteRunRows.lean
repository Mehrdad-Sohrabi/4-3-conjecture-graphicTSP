import Poly.RemoteRunGraph

/-! # Interpretation of every modified gate row -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

noncomputable def req (L : ∀ k, Option (X.Pivot k)) (P : Fin n → Finset X.Wire) :=
  fun i : Fin n => Batch.requests L (fun _ => P) (C.owner i) i

theorem same_req (hl : L k = none) (hv : v ∈ fiber k) :
    req L P v = P v := by
  rw [req,show C.owner v = k from mem_fiber.mp hv,Batch.requests,hl]
  rfl

theorem changed_req {l : X.Pivot k} (hl : L k = some l) (hv : v ∈ fiber k) :
    req L P v = l.request (Batch.source L) v := by
  rw [req,show C.owner v = k from mem_fiber.mp hv,Batch.requests,hl]
  rfl

theorem on_row (ho : Downward X) (hL : Oriented h hw r S L)
    (hq : Outer.Requests (encoding h hw) T P) (hv : v ∈ fiber k) :
    (newTape ho hL).Lists (row (rowsOn (job d C r) w S T) v.val) (req L P v) := by
  let H := graph (graphInput G,d) w.1
  let K := graphOn (job d C r) w S
  let R := dropTable (job d C r) w
  let D := newTape ho hL
  have hn : H.verts.length = n := by rw [(tape h hw).verts];simp
  change D.Lists (row (replace d R S H K T) v.val) (req L P v)
  rw [replace,hn,row_range]
  simp only [← name_owner h,show C.owner v = k from mem_fiber.mp hv,
    List.contains_iff_mem,hL.marked]
  cases hl : L k with
  | none =>
    rw [same_req hl hv]
    exact hq.mem v
  | some l =>
    have hh := hL.located hl
    have ha : port d R (name d C k) = (X.a l.e).val := hh.left
    have hb : otherPort d R (name d C k) = (X.a l.d).val := hh.right
    rw [changed_req hl hv,Pivot.request]
    simp only [Option.isSome_some,ite_true,ha,hb,beq_iff_eq,Fin.val_injective.eq_iff]
    by_cases he : v = X.a l.e
    · subst v
      rw [ite_eq_left rfl,ite_eq_left rfl,l.eq]
      rw [show slot R (X.a l.e).val = D.pos l.e from hh.first,
        show slot R (X.a l.d).val = D.pos l.d from hh.last]
      exact D.listed_pair
    rw [ite_eq_right he,ite_eq_right he]
    by_cases hd : v = X.a l.d
    · subst v
      have ht : D.Lists (stays H d (X.a l.d).val) (X.insideAt k (X.a l.d)) :=
        lists_stays h hw hv
      have hs : Mandate.safe K (X.a l.d).val (stays H d (X.a l.d).val) = true ↔
          l.active (Batch.source L) := D.safe_iff ht
      simp only [ite_true,true_and,hs]
      split
      · exact ht
      simp [Mandate.Tape.Lists]
    simp [hd,Mandate.Tape.Lists]

theorem requests (ho : Downward X) (hL : Oriented h hw r S L)
    (hq : Outer.Requests (encoding h hw) T P) :
    Outer.Requests (code ho hL) (rowsOn (job d C r) w S T) (req L P) :=
  ⟨fun v => on_row ho hL hq (k:=C.owner v) (mem_fiber.mpr rfl)⟩

end Poly.Layout.Physical.Remote
