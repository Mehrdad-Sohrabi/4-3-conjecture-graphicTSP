import Poly.ScopeWide
import Poly.WideTime
import Poly.QuietSheetSpec

/-! # Adding terminal shore parities to the direct rounding rows -/
namespace Poly.Weave.Wide.Patched
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts



abbrev Catalog := (Job × Solution) × ℕ → List Remote.Sheet
abbrev EIndex := encPair EWJob encUnary
abbrev ESheets := encList Remote.ESheet

def increment (s : Remote.Sheet) (x : List Bool) (M : Piece (Fin n)) (u v : Fin n) :=
  if u.val ∈ s.1.1 ∧ v.val ∈ s.1.1 then
    s.mat n (x.getD s.1.2.1 false) u v + M u v else 0

def delta (L : List Remote.Sheet) (x : List Bool) (M : Piece (Fin n)) : Piece (Fin n) :=
  fun u v => (L.map fun s => increment s x M u v).sum

@[simp] theorem delta_nil (x : List Bool) (M : Piece (Fin n)) (u v : Fin n) :
    delta [] x M u v = 0 := rfl

@[simp] theorem delta_cons (s : Remote.Sheet) (L : List Remote.Sheet)
    (x : List Bool) (M : Piece (Fin n)) (u v : Fin n) :
    delta (s::L) x M u v = increment s x M u v + delta L x M u v := by
  simp [delta]

def overlay (n : ℕ) (L : List Remote.Sheet) (x : List Bool) (R : Rows) : Rows :=
  Unlock.fill n fun u v => matrixEntry R u v + (L.map fun s =>
    if s.1.1.contains u && s.1.1.contains v then
      matrixEntry (Unlock.Patches.select s.2 (x.getD s.1.2.1 false)) u v + matrixEntry R u v
    else 0).sum

theorem read_overlay (L : List Remote.Sheet) (x : List Bool) (R : Rows) (u v : Fin n) :
    tourMatrix n (overlay n L x R) u v =
      tourMatrix n R u v + delta L x (tourMatrix n R) u v := by
  rw [overlay,Unlock.read_fill]
  simp only [Bool.and_eq_true,List.contains_iff_mem,delta,increment,Remote.Sheet.mat,tourMatrix]
def entry (f : Desk → Station) (g : Catalog) (j : Job) (w : Solution) (s : Script) (tags : List ℕ) (x : List Bool) (k : ℕ) :=
  let p := j.1
  if tags.contains k then
    best (hostRows p.1,Hybrid.shared j w x)
      (offer (order p.2) (Hybrid.shared j w x) (f ((p,w),k)))
  else
    overlay (order p.2) (g ((named j,w),k)) x
      (Hybrid.copies p.2 w s.1.1 (change s.1.1 (compile p.2 s).2 x) k)

def output (f : Desk → Station) (g : Catalog) (j : Job) (w : Solution) (s : Script) (tags : List ℕ) (x : List Bool) :=
  extract (mgraphOfInput j.1.1) (Hybrid.merge j.1.2 (entry f g j w s tags x))


def run (f : Desk → Station) (g : Catalog) (j : Job) (w : Solution) (l : Law) (U tags : List ℕ) : Masks :=
  l.cells.map fun y => output f g j w ((graph j.1 w.1,[]),U) tags y.value



variable {I : Type} [Fintype I] {p : I → ℝ} {x : I → List Bool} {v : Fin n}
  {U tags : List ℕ} {A : Outer.Table} {q : ℝ}

def DirectPrice (L : List Remote.Sheet) (X : Wiring C.packing G) (v : Fin n)
    (d : Record) (U : List ℕ) (k : C.Piece) (p : I → ℝ) (x : I → List Bool)
    (B : I → X.Wire → Bool) (q : ℝ) :=
  ∃ R ⊆ ({v} : Finset (Fin n)), ∃ M : I → Piece (Fin n),
    (∀ i, Local G X.a X.b (fiber k) R X.level (B i) (M i)) ∧
    (∀ i a b, let N := charged X.a X.b (fiber k) (swap (family d X U) (B i))
      Even (M i a b + N a b + delta L (x i) N a b)) ∧
    ∑ i, p i * (3 * Gap.length (M i)) ≤ q

def Price (f : Desk → Station) (g : Catalog) (X : Wiring C.packing G) (v : Fin n)
    (d : Record) (w : Solution) (U tags : List ℕ) (k : C.Piece) (p : I → ℝ) (x : I → List Bool)
    (B : I → X.Wire → Bool) (q : ℝ) :=
  if name d C k ∈ tags then
    Earns G (fiber k) v X.level (fun i => Hybrid.shared ((graphInput G,d),v.val) w (x i))
      p (f (((graphInput G,d),w),name d C k)) q
  else DirectPrice (g ((job d C (C.owner v),w),name d C k)) X v d U k p x B q

theorem of_nil {B : I → X.Wire → Bool} (h : Hybrid.DirectPrice X v d U k p B q) :
    DirectPrice [] X v d U k p x B q := by
  obtain ⟨R,hR,M,hl,hp,hc⟩ := h
  exact ⟨R,hR,M,hl,fun i a b => hp i a b,hc⟩

end Poly.Weave.Wide.Patched
