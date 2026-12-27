import Poly.PruneTime
import Gap.Cover

/-! Unit marks, cycle peeling, and the one-pass switch procedure on vertex
lists. The search never enumerates subsets of vertices. -/
namespace Poly.Trim
open Gap Gap.Slots Finset
abbrev Rows := List (List ℕ)
abbrev SetUp := Rows × Rows × List ℕ
abbrev Pair := Rows × Rows
abbrev Input := Pair × List ℕ

def row (A : Rows) (i : ℕ) := A.getD i []
def neighbors (l : List ℕ) (A : Rows) (i : ℕ) :=
  l.filter fun j => (row A i).contains j
def peel (A : Rows) (s : List ℕ) (_ : ℕ) :=
  s.filter fun i =>
    let js := neighbors (List.range A.length) A i
    js.length == 2 && js.all fun j => (row A j).contains i && s.contains j

def core (A : Rows) := (List.range A.length).foldl (peel A) (List.range A.length)

def choose (x : SetUp) (s : List ℕ) :=
  (List.range x.1.length).map fun i => if s.contains i then row x.1 i else row x.2.1 i

def step (x : SetUp) (s : List ℕ) (i : ℕ) :=
  if x.2.2.contains i && (core (choose x s)).contains i then s.filter fun j => j != i
  else s

def finish (p : SetUp × List ℕ) :=
  choose p.1 (p.2.foldl (step p.1) p.2)

def pairs (s : List ℕ) (F : Rows) : Rows :=
  s.flatMap fun i => (s.filter fun j => i != j && !(row F i).contains j).map fun j => [i,j]

def pick (s : List ℕ) (F : Rows) (i : ℕ) :=
  if (row F i).isEmpty then (pairs s F).headD (s.take 2) else s.take 1

def other (s p : List ℕ) := [p.headD 0,(s.filter fun b => !p.contains b).headD 0]

def make (y : Input) : SetUp :=
  let f := fun i => neighbors y.2 y.1.1 i
  let g := fun i => pick (f i) y.1.2 i
  (y.2.map g,y.2.map (fun i => other (f i) (g i)),y.2.filter fun i => 2 < (f i).length)

def start (p : Pair) := (p,List.range p.1.length)
def run (p : Pair) := finish (make (start p),(start p).2)

variable {n : ℕ}

def elems (n : ℕ) (s : List ℕ) := (univ : Finset (Fin n)).filter fun i => i.val ∈ s
def marks (n : ℕ) (r : Rows) (i : Fin n) := elems n (row r i.val)
def Codes (A : Rows) (G : SimpleGraph (Fin n)) :=
  A.length = n ∧ ∀ i j : Fin n, j.val ∈ row A i.val ↔ G.Adj i j

@[simp] theorem mem_elems {s : List ℕ} {i : Fin n} : i ∈ elems n s ↔ i.val ∈ s :=
  by simp [elems]

@[simp] theorem mem_marks {r : Rows} {i j : Fin n} :
    j ∈ marks n r i ↔ j.val ∈ row r i.val := by simp [marks]

theorem row_range (f : ℕ → List ℕ) (i : Fin n) :
    row ((List.range n).map f) i.val = f i.val := by
  unfold row
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_range]

def Valid (n : ℕ) (s : List ℕ) : Prop := s.Nodup ∧ ∀ i ∈ s, i < n

theorem valid_range (n : ℕ) : Valid n (List.range n) :=
  ⟨List.nodup_range,fun _ h => List.mem_range.mp h⟩

theorem Valid.sub {s t : List ℕ} (h : Valid n s) (ht : t.Sublist s) : Valid n t :=
  ⟨h.1.sublist ht,fun i hi => h.2 i (ht.subset hi)⟩

theorem Valid.card {s : List ℕ} (h : Valid n s) : (elems n s).card = s.length := by
  have e : (elems n s).image Fin.val = s.toFinset := by
    ext k
    simp only [mem_image,mem_elems,List.mem_toFinset]
    exact ⟨fun ⟨i,hi,he⟩ => he ▸ hi,fun hk => ⟨⟨k,h.2 k hk⟩,hk,rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective,e,List.toFinset_card_of_nodup h.1]

theorem neighbors_eq (A : Rows) (i : Fin n) :
    elems n (neighbors (List.range n) A i.val) = marks n A i := by
  ext j
  simp [neighbors]

theorem neighbors_card (A : Rows) (i : Fin n) :
    (neighbors (List.range n) A i.val).length = (marks n A i).card := by
  rw [← neighbors_eq]
  exact (Valid.card ((valid_range n).sub (show (neighbors _ A i.val).Sublist _ from List.filter_sublist))).symm

theorem Codes.eq {A : Rows} {G : SimpleGraph (Fin n)} (h : Codes A G) (i : Fin n) :
    marks n A i = neigh G i := by
  ext j
  simp [h.2]

end Poly.Trim
