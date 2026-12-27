import Poly.RemoteFixLine
import Poly.RemoteFixColor

/-! # The component of one initial edge distinguishes the two arcs -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Poly.Kernel Gap.Labelled Gap.Circle.Stem
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

variable {ho : Downward X} {hL : Oriented h hw r S L} {p : Coupling.Law (List Bool)}
    {Q : Rows} {l : X.Pivot k}

theorem side_ok (h : Recorded d C) (hw : Written d C X w) (l : X.Pivot k) :
    let H := graph (graphInput G,d) w.1
    let D := fun e => side H d (name d C k) (X.a l.e).val (X.a l.d).val ((tape h hw).pos e)
    ∀ i j : Bool, ∀ v ∈ fiber k, Even (Accounts.marks X.a X.b (fiber k)
      (fun e => if D e then i else j) v) ↔ (i = j ∨ (v = X.a l.e ↔ v = X.a l.d)) := by
  intro H D
  let a := X.a l.e
  let b := X.a l.d
  let A := line H d (name d C k) a.val b.val
  let t := (stays H d a.val).headD 0
  let T := tape h hw
  let reach := component A (Outer.indices H) t
  have hu (e : X.Wire) : T.pos e ∈ Outer.indices H := (T.positions _).mpr ⟨_,rfl⟩
  have hd (e : X.Wire) : D e = true ↔ T.pos e ∈ reach := List.contains_iff_mem
  apply local_color l
  · intro v hv ha hb e he f hf
    apply Bool.eq_iff_iff.mpr
    rw [hd,hd]
    constructor
    · exact fun hr => Layout.closed (hu f) (.inr ⟨_,hr,(linked h hw a b e f).mpr
        ⟨v,hv,ha,hb,he,hf⟩⟩)
    exact fun hr => Layout.closed (hu e) (.inr ⟨_,hr,(linked h hw a b f e).mpr
      ⟨v,hv,ha,hb,hf,he⟩⟩)
  have hs : T.Lists (stays H d a.val) (X.insideAt k a) := lists_stays h hw l.left
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (X.insideAt k a).card by rw [l.two _ l.left];decide)
  obtain ⟨e,he,het⟩ := (hs t).mp (head_witness 0 ⟨_,(T.member hs).mpr hg⟩)
  have hx : D e = true := (hd _).mpr (by unfold reach;rw [←het]; exact comp_self (hu e))
  obtain ⟨Y,hy⟩ := X.color l.left l.right
  have hp (f) (hf : T.pos f ∈ reach) : Y f = Y e := by
    have hz := Layout.sound (p:=((A,t),Outer.indices H))
      (fun i => ∃ g, T.pos g = i ∧ Y g = Y e)
      (fun i _ hi => ⟨e,het.trans hi.symm,rfl⟩)
      (by
        rintro i hi _ ⟨g,rfl,hg⟩ hadj
        obtain ⟨u,rfl⟩ := (T.positions _).mp hi
        obtain ⟨v,hv,ha,hb,hg',hu'⟩ := (linked (k:=k) h hw a b g u).mp hadj
        have hev := (hy v).mpr (iff_of_false ha hb)
        exact ⟨u,rfl,(constant_at l hv hev hu' hg').trans hg⟩)
      _ hf
    obtain ⟨g,hg,hg'⟩ := hz
    exact T.injective hg ▸ hg'
  intro hn
  have hy' : Even (Accounts.marks X.a X.b (fiber k) Y a) := by
    obtain ⟨f,g,hfg,hset⟩ := card_eq_two.mp (l.two _ l.left)
    apply (pair_even Y hfg hset).mpr
    have aux (u) (hu : u ∈ X.insideAt k a) : Y u = Y e :=
      hp _ ((hd _).mp ((constant_at l l.left hn hu he).trans hx))
    exact (aux f (by rw [hset];simp)).trans (aux g (by rw [hset];simp)).symm
  exact l.ne ((hy a).mp hy' |>.mp rfl)

end Poly.Layout.Physical.Remote
