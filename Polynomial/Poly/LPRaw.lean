import Poly.LPEnumerate

namespace Poly.Face.Raw
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime GraphicTSP.PolyTime Cslib.Complexity
open Controller Adaptive

def pairs (n : ℕ) (f : ℕ → ℕ → ℤ) := many n (fun i => each n (f i))
def triples (n : ℕ) (f : ℕ → ℕ → ℕ → ℤ) := many n (fun t => pairs n (f t))
def row (n : ℕ) (f : ℕ → ℕ → ℤ) (g : ℕ → ℤ) (b : ℤ) : LinearInequality :=
  ⟨pairs n f ++ each n g,b⟩
def flow (n : ℕ) (f : ℕ → ℕ → ℤ) (g : ℕ → ℕ → ℕ → ℤ) (b : ℤ) : LinearInequality :=
  ⟨pairs n f ++ triples n g,b⟩

def E (i j u v : ℕ) : ℤ := if u = i ∧ v = j then 1 else 0
def F (t i j w u v : ℕ) : ℤ := if w = t ∧ u = i ∧ v = j then 1 else 0
def L (t i w u : ℕ) : ℤ := if w = t ∧ u = i then 1 else 0
def T (i u : ℕ) : ℤ := if u = i then 1 else 0

def adj (H : MGraph) (i j : ℕ) : Bool :=
  H.edges.contains (i,j) || H.edges.contains (j,i)

def weightRows (H : MGraph) (i j : ℕ) :=
  let n := H.card
  [flow n (fun u v => -E i j u v) (fun _ _ _ => 0) 0,
   flow n (E i j) (fun _ _ _ => 0) (if adj H i j then 1 else 0),
   flow n (fun u v => E i j u v - E j i u v) (fun _ _ _ => 0) 0]
def arcRows (n t i j : ℕ) :=
  [flow n (fun u v => -E i j u v) (F t i j) 0,
   flow n (fun _ _ => 0) (fun w u v => F t i j w u v + F t j i w u v) 0,
   flow n (fun _ _ => 0) (fun w u v => -F t i j w u v - F t j i w u v) 0]

def balance (n t i : ℕ) (b : Bool) :=
  if i = t then flow n (fun _ _ => 0) (fun _ _ _ => 0) 0 else
  if b then flow n (fun _ _ => 0) (fun w u _ => L t i w u) (if i = 0 then 2 else 0)
  else flow n (fun _ _ => 0) (fun w u _ => -L t i w u) (if i = 0 then -2 else 0)

def initData (H : MGraph) : Initial :=
  let n := H.card
  ((n*n+n*(n*n),
    many n (fun i => many n (weightRows H i)) ++
    (many n (fun t => many n (fun i => many n (arcRows n t i))) ++
    many n (fun t => many n (fun i => [balance n t i (finTwoEquiv 0),balance n t i (finTwoEquiv 1)])))),
    pairs n (fun _ _ => 1) ++ triples n (fun _ _ _ => 0))

def empty (n : ℕ) := row n (fun _ _ => 0) (fun _ => 0) 0
def ident (n i j : ℕ) := j + n*i
def contact (n i : ℕ) : Guard := ((false,false),each n (ident n i))

def edgeTemplates (n i j : ℕ) : List Template :=
  let g : List Guard := [((true,false),[ident n i j])]
  let u := row n (fun a b => -E i j a b) (fun _ => 0) 0
  let v := row n (E i j) (fun _ => 0) 1
  let w := row n (fun a b => E i j a b - E j i a b) (fun _ => 0) 0
  [(g,u,u),(g,v,v),(g,w,w),(g,row n (E i j) (fun _ => 0) 0,empty n)]

def vertexTemplates (n i : ℕ) : List Template :=
  let g : List Guard := [((false,true),each n (ident n i))]
  let u := row n (fun _ _ => 0) (fun a => -T i a) 0
  let v := row n (fun _ _ => 0) (T i) (n : ℤ)
  let w := row n (fun a _ => T i a) (fun a => -T i a) 2
  let z := row n (fun a _ => -T i a) (fun a => -T i a) (-2)
  [(g,u,u),(g,v,v),(g,w,w),(g,z,z),(g,row n (fun a _ => -T i a) (fun _ => 0) (-3),empty n)]

def triangle (n i j k : ℕ) : Template :=
  ([contact n i,contact n j,contact n k],
   if i ≠ j ∧ i ≠ k ∧ j ≠ k then
     row n (fun a b => E i j a b + E j k a b + E k i a b) (fun _ => 0) 2
   else empty n,empty n)

def table (n : ℕ) :=
  many n (fun i => many n (edgeTemplates n i)) ++
  (many n (vertexTemplates n) ++ many n (fun i => many n (fun j => each n (triangle n i j))))

def trials (bound : ℕ) (r : ℕ → LinearInequality) : Batch :=
  ((0,r 0), each (bound+1) fun k => (k,r k))
def noUse (n i j : ℕ) :=
  trials 1 (fun k => if k = 0 then row n (E i j) (fun _ => 0) 0 else empty n)
def takeEntry (n i j : ℕ) :=
  trials 2 (fun k => row n (fun a b => E i j a b + E i j a b) (fun _ => 0) k)
def options (n : ℕ) :=
  let b := n*n + 2*n
  trials b (fun k => row n (fun _ _ => 0) (fun _ => 1) k) ::
  trials b (fun k => row n (fun _ _ => 1) (fun _ => 0) k) ::
  (many n (fun i => each n (noUse n i)) ++ many n (fun i => each n (takeEntry n i)))
def make (H : MGraph) : Task :=
  (initData H,H.card*H.card+H.card,table H.card,options H.card)

end Poly.Face.Raw
