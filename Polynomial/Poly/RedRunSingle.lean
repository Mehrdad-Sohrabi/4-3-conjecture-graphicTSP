import Poly.RedTwinAuction
import Poly.RedRunLocked

/-! # A single detour table for an interior pair and one untreated corner -/
namespace Poly.Unlock.RedSingle
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Unlock.Seam Poly.Unlock.Patches
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

def alone (A : Rows) : List (Sheet × Sheet) :=
  (Patches.sheets A).map fun s => (s,([],[]))

def mask (p : Trim.Pair) := (alone p.1).map fun z =>
  Patches.erase p.1.length p.2 z.1.1 z.2.1
def menu (p : Trim.Pair) := (alone p.1).map fun z =>
  Patches.paint p.1.length p.2 z.1 z.2
def menus (r : Route) := (RedTwin.initial r).flatMap fun M => mask (r.1,M)
def batch (r : Patches.Input) := r.2.flatMap fun M => menu (r.1.1,M)
def solve (r : Patches.Input) := Basic.weakSelect (r.1,crossPairs (batch r))
def run (r : Route) := solve (r,menus r)

theorem alone_time : ComputableInPolyTime alone Trim.ER (encList ED) := by
  have h := pool_time.comp Detached.list_time
  exact mapWithInput (f:=fun _ (s : Sheet) => (s,(([],[]) : Sheet))) h
    ((snd Trim.ER Patches.ES).prod (const (encOut:=Patches.ES) ([],[])))

theorem menus_time : ComputableInPolyTime menus ERoute (encList Trim.ER) :=
  flatMapWithInput (f:=fun r : Route => fun M => mask (r.1,M)) RedTwin.initial_time
    ((mask_by_time alone_time).comp ((fst ERoute Trim.ER).fst'.prod (snd _ _)))

theorem solve_time : ComputableInPolyTime solve Patches.EI Trim.EP :=
  Basic.weakSelect_time.comp ((fst _ _).prod
    (crossPairs_time.comp (batch_by_time (menu_by_time alone_time))))

theorem run_by_time {g : Patches.Input → Trim.Pair} {h : Route → List Rows}
    (hg : ComputableInPolyTime g Patches.EI Trim.EP)
    (hh : ComputableInPolyTime h ERoute (encList Trim.ER)) :
    ComputableInPolyTime (fun r => g (r,h r)) ERoute Trim.EP :=
  hg.comp ((id' (encIn:=ERoute)).prod hh)

theorem run_time : ComputableInPolyTime run ERoute Trim.EP :=
  run_by_time solve_time menus_time

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {L : List ℕ} {B : Trim.Pair}

omit [Fintype V] [DecidableEq V] in
theorem vacant (f : Fin n ≃ V) : Located f ∅ [] := ⟨by simp,by simp,by simp⟩

def row (A M : Rows) (L : List ℕ) (B : Trim.Pair) (p : Bool) :=
  Patches.paint A.length M (L,select B p) ([],[])

variable (s : Ticket f G A S u v L B)
include s

lemma listed (M : Rows) (p : Bool) : row A M L B p ∈ menu (A,M) :=
  List.mem_map.mpr ⟨((L,select B p),([],[])),List.mem_map.mpr ⟨_,s.listed p,rfl⟩,rfl⟩

lemma read (hA : Codes A (G.comap f)) (M : Rows) (p : Bool) :
    back f (row A M L B p) =
      joined (back f M) (s.state p) (back (vacant f).chart []) := by
  have hc (x : V) : coords f x = (f.symm x).val := rfl
  funext x y
  simp only [row,Patches.paint,hA.1,back,read_fill,← hc,joined]
  rw [Bud.slip_read s.numbering,Bud.slip_read (vacant f)]
  rfl

theorem route (hA : Codes A (G.comap f)) (M : Rows) (p : Bool)
    (hm : Exterior G S ∅ (back f M)) :
    let m := back f (row A M L B p)
    Physical G m ∧ ∀ x, Odd (deg m x) ↔ Odd (deg (back f M) x + charge u v p x) := by
  dsimp only
  rw [read s hA]
  have he : Physical (part G ∅) (back (vacant f).chart []) := by
    constructor
    · intro x; exact (notMem_empty _ x.property).elim
    · intro x; exact (notMem_empty _ x.property).elim
    · rintro U ⟨x,_⟩; exact (notMem_empty _ x.property).elim
  refine ⟨physical hm (s.physical p) he,fun x => ?_⟩
  have hs := even_charge s p x
  have hz : deg (Blocks.extend (back (vacant f).chart [])) x = 0 := by simp [deg_extend]
  rw [Nat.even_iff] at hs
  rw [degree,hz,Nat.odd_iff,Nat.odd_iff]
  omega

end Poly.Unlock.RedSingle
