import Poly.UnlockGap
import Poly.SuppressTour

/-! # Enumerating arm repairs from the two endpoint labels -/
namespace Poly.Unlock
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Poly.PrismCost Poly.Repair
open Gap Gap.Replacement

def sheet (r : Route) (x : ℕ) :=
  draw r.1.length (seek (sub (r.1,r.2.1,r.2.1) (x,r.2.2),r.2.1,x)).reverse

def transact (r : Route) (e : Edge) (B C : Rows) : Rows :=
  fill r.1.length fun i j =>
    link (Coupling.Ring.remove (matrixEntry B) r.2.1 r.2.2) e.1 e.2 2 i j -
      matrixEntry C i j

def patchBy (f : Route → Edge → Rows → Rows → Rows) (g : Route → ℕ → Rows) (r : Route) (x : ℕ) (B : Rows) (e : Edge) : Rows :=
  f (r.1,r.2.1,x) e B (g r x)
abbrev patch := patchBy transact sheet

def sheetsBy (f : Route → ℕ → Rows → Edge → Rows) (r : Route) (x : ℕ) (B : Rows) := B :: (pairs r.1).map (f r x B)
abbrev sheets := sheetsBy patch

def listed (G : MGraph) := (Suppress.menu G).map (Repair.mat G)

def minusOne (r : Route) (x : ℕ) : Route :=
  (omitEdge r.1 r.2.1 x,r.2.1,x)

def shortcutBy (f : Route → Trim.Pair) (r : Route) : List Rows :=
  [edges r.1,(f r).1,closeRow r (f r).2]
abbrev shortcut := shortcutBy trial

def poolBy (f : Route → List Rows) (g : Route → ℕ → Rows → List Rows) (r : Route) (x : ℕ) := f (minusOne r x) ++
  (listed (graph r.1)).flatMap (g r x)
abbrev pool := poolBy shortcut sheets

def expandedBy (f : Route → ℕ → List Rows) (r : Route) := ((List.range r.1.length).flatMap (f r)).map (duo r)
abbrev expanded := expandedBy pool

def gather (f g : Route → List Trim.Pair) (r : Route) := f r ++ g r ++ g (rev r)
abbrev all := gather search expanded
def solve (r : Route) := choose (r,all r)

abbrev EX := encPair ERoute encUnary
abbrev EB := encList ER

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {u : ℕ → Fin n}
    {p a x b c : Fin n} {A B : Rows}

theorem read_patch (ha : Codes A G) (h : Shortcut G p a x u k) :
    tourMatrix n (patch (A,p.val,a.val) x.val B (b.val,c.val)) =
      minus (link (Coupling.Ring.remove (tourMatrix n B) p x) b c 2) (trail u k) := by
  rw [patch,patchBy,transact]
  dsimp only
  rw [ha.1,read_fill]
  have hh : tourMatrix n (sheet (A,p.val,a.val) x.val) = read n (trail u k) := by
    simp only [sheet,h.locate ha,ha.1,read]
  funext i j
  rw [minus,← hh]
  simp [tourMatrix,link,Coupling.Ring.remove,Fin.val_inj]

end Poly.Unlock
