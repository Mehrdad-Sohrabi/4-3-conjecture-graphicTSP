import Poly.LoansDefs

/-! # A second pass with exactly the same shared law -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open Poly.Weave Poly.Kernel

namespace Loans

def choices (a : Account) (root : ℕ) :=
  (pieces a.1.1.1.2).filter fun i => !(i == root) && cheap (a,i)

def tags (j : Job) (w : Solution) (v : ℕ) :=
  terminals j w ++ choices (((j.1,v),w),Outer.joint (recipe j w).1) j.2

def stage (z : Hybrid.Task) : Hybrid.Task :=
  (z.1,z.2.1,z.2.2 ++ choices (z.1,Outer.joint z.2.1.1) (named z.1.1).2)

def pass (j : Job) := execute (stage (prepare j))

end Loans

def loans (p : Input) := (List.range (order p.2)).flatMap (fun i => Loans.pass (p,i))

open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {d : Record} {w : Solution} {r : C.Piece}

theorem loans_tried (h : Recorded d C) (v : Fin n) {r : C.Piece}
    (hv : C.owner v = r) (he : w = layout (job d C r))
    (hb : Bounds C (Hybrid.run ((graphInput G,d),v.val) w (recipe (job d C r) w)
      (Loans.tags (job d C r) w v.val))) :
    Bounds C (loans (graphInput G,d)) := by
  have hq : named ((graphInput G,d),v.val) = job d C r := by rw [named,job,←hv,name_owner h]
  subst w
  refine more hb ?_
  intro x hx
  refine List.mem_flatMap.mpr ⟨v.val,List.mem_range.mpr (by rw [order_eq h]; exact v.isLt),?_⟩
  simp only [Loans.pass,execute,Loans.stage,prepare,hq]
  exact hx

end Poly.Layout.Physical
