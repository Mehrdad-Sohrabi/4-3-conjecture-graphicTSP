import Poly.Shortcut

/-! # Compiling local two-state charges to one polynomial-time call
Each entry gives an edge index, its price when absent, and its price
when present. Repeated labels are allowed, including the three prices
of a hub and any additional per-incidence costs on its spokes.
-/
namespace Poly.Charges
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime Poly.Affine
abbrev Item := ℕ × ℚ × ℚ
abbrev Table := List Item
abbrev Input := MGraph × List ℕ × Table
abbrev encItem := encPair encUnary (encPair encRat encRat)
abbrev encTable := encList encItem
abbrev encIn := encPair encMGraph (encPair (encList encUnary) encTable)

def base (t : Table) : ℚ := (t.map (fun p => p.2.1)).sum
def change (t : Table) (i : ℕ) : ℚ :=
  (t.map fun p => if p.1 == i then p.2.2 - p.2.1 else 0).sum
def actual (t : Table) (b : List Bool) : ℚ :=
  (t.map fun p => if b.getD p.1 false then p.2.2 else p.2.1).sum
def budget (t : Table) : ℚ := (t.map (fun p => p.2.1 + 2*p.2.2)).sum
def fits (G : MGraph) (t : Table) := ∀ p ∈ t, p.1 < G.edges.length

def build (x : Input) : PriceInput :=
  (x.1,x.2.1, (List.range x.1.edges.length).map (change x.2.2))
def select (x : Input) : List Bool := chooseEven (build x)

@[fun_prop] theorem change_time {α : Type} {enc : α ↪ List Bool} {t : α → Table} {i : α → ℕ}
    (ht : ComputableInPolyTime t enc encTable) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => change (t x) (i x)) enc encRat := by
  unfold change
  unfold encTable encItem at ht
  polytime

theorem build_time : ComputableInPolyTime build encIn encPrice := by
  unfold build encIn encPrice
  polytime

theorem select_time : ComputableInPolyTime select encIn encBoolList :=
  chooseEven_time.comp build_time

theorem select_machine : RunsInPolyTime encIn encBoolList select :=
  runsInPolyTime_of_computableInPolyTime select_time

variable {G : MGraph} {t : Table}
def pricesFor (G : MGraph) (t : Table) (i : G.Edge) := change t i.val

theorem build_eq (G : MGraph) (D : List ℕ) (t : Table) :
    build (G,D,t) = (G,D,List.ofFn (pricesFor G t)) := by
  unfold build
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [pricesFor]

@[simp] theorem changes (p : Item) (t : Table) (i : ℕ) :
    change (p::t) i = (if p.1 = i then p.2.2 - p.2.1 else 0) + change t i := by
  simp [change]

theorem wsum_cons (p : Item) (hp : p.1 < G.edges.length) (t : Table)
    (u : G.Edge → Bool) :
    G.wsum (pricesFor G (p::t)) u =
      (if u ⟨p.1,hp⟩ then p.2.2 - p.2.1 else 0) + G.wsum (pricesFor G t) u := by
  let j : G.Edge := ⟨p.1,hp⟩
  have he (i : G.Edge) :
      (if u i then pricesFor G (p::t) i else 0) =
      (if j = i then (if u i then p.2.2 - p.2.1 else 0) else 0) +
      (if u i then pricesFor G t i else 0) := by
    simp only [pricesFor,changes,Fin.ext_iff,j]
    split_ifs <;> ring
  simp only [MGraph.wsum,he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,j]

end Poly.Charges
