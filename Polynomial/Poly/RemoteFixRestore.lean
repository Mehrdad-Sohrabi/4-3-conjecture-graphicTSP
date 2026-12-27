import Poly.RemoteFixRead
import Poly.RemoteFixSignals
import Poly.RemoteFixPath

/-! # Correctness of the polynomial restoration on all selected members -/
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

open Poly.Weave.Hybrid

theorem marginal_choice {I : Type} [Fintype I] {p : I → ℝ} {f : I → Bool → Bool}
    (hm : ∀ b, Circle.Marginal p (fun i => f i b) (2 / 3)) (b : Bool) :
    Circle.Marginal p (fun i => if b then f i true else f i false) (2 / 3) := by
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> apply hm

theorem bit_spec (ho : Downward X) (hL : Oriented h hw r S L)
    (hq : Outer.Requests (code ho hL) Q (req L P))
    (hz : Outer.Bundled (code ho hL) (req L P) p) (k : C.Piece) :
    let F := bitFamily h hw r S Q p k
    let B := (encoding h hw).row p
    (∀ e, X.a e ∈ fiber k → Circle.Marginal (weight p) (fun i => F i e) (2/3)) ∧
      (∀ i v, v ∈ fiber k → (Even (Accounts.marks X.a X.b (fiber k) (F i) v) ↔
        Even (Redirect.across X X.a v (B i)))) ∧ (L k = none → F = B) := by
  intro F B
  have hw' := (law hz).restrict (fiber k)
  cases hl : L k with
  | none =>
    have hf : F = B := by
      funext i e
      simp only [F,bitFamily,fill,List.contains_iff_mem,hL.marked,hl,Option.isSome_none,
        Bool.false_eq_true,ite_false]
      rfl
    rw [hf]
    refine ⟨fun e he => hw'.marginal _ (mem_fiber.mpr
      (((Batch.valid L).same e).trans (mem_fiber.mp he))),?_,fun _ => rfl⟩
    intro i v hv
    have hs := (Batch.valid L).still hv (Batch.unchanged L hl)
    rw [(Batch.valid L).balance hv (hw'.even i v),Redirect.across_still hs]
  | some l =>
    let f := fun i => pulse d (dropTable (job d C r) w) Q (name d C k) (state p i)
    let H := graph (graphInput G,d) w.1
    let D := fun e => side H d (name d C k) (X.a l.e).val (X.a l.d).val ((tape h hw).pos e)
    have heq : F = fun i e => if D e then f i true else f i false := by
      funext i e
      simp only [F,bitFamily,fill,List.contains_iff_mem,hL.marked,hl,Option.isSome_some,
        ite_true,(hL.located hl).left,(hL.located hl).right]
      change f i (D e) = _
      cases D e <;> rfl
    obtain ⟨hm,he⟩ := signals hq hz hl
    rw [heq]
    refine ⟨?_,?_,by simp⟩
    · intro e _
      exact marginal_choice (f:=f) hm (D e)
    intro i v hv
    have hd := side_ok h hw l (f i true) (f i false) v hv
    have ht := l.target (Batch.valid L) C.subcubic (Batch.moved L hl) hw' i v hv
    exact hd.trans ((or_congr (he i) Iff.rfl).trans ht.symm)

theorem restored (ho : Downward X) (hL : Oriented h hw r S L)
    (hq : Outer.Requests (code ho hL) Q (req L P))
    (hz : Outer.Bundled (code ho hL) (req L P) p) :
    ∃ F : C.Piece → Idx p → X.Wire → Bool,
      (∀ k e, X.a e ∈ fiber k → Circle.Marginal (weight p) (fun i => F k i e) (2/3)) ∧
      (∀ k i v, v ∈ fiber k → (Even (Accounts.marks X.a X.b (fiber k) (F k i) v) ↔
        Even (Redirect.across X X.a v ((encoding h hw).row p i)))) ∧
      (∀ k, L k = none → F k = (encoding h hw).row p) ∧
      ∀ i, (fun e => (mask (job d C r) w S Q (state p i)).getD ((encoding h hw).idx e).val false) =
        Batch.restore (X:=X) ((encoding h hw).row p) F i := by
  have hs := bit_spec ho hL hq hz
  exact ⟨bitFamily h hw r S Q p,fun k => (hs k).1,fun k => (hs k).2.1,
    fun k => (hs k).2.2,read_mask h hw r S Q p⟩

end Poly.Layout.Physical.Remote
