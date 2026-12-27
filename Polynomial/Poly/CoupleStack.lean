import Poly.Schedule
import Poly.CoupleEncode

/-!
# A uniform postfix evaluator for a whole split tree

Each leaf stores a law. Each internal vertex stores the code of its
boundary tests and splice. A polynomial space guard makes the running
time unconditional. It will be proved inactive for every valid tree
whose splice enlarges records by at most the encoded instruction size.
-/
namespace Poly.Coupling.Stack
open Poly.Splits Machine Turing.MultiTapeTM
variable {α ι : Type}

/-- `none` pushes the associated law, `some i` joins the top two stack
entries according to instruction `i`. -/
abbrev Instr (ι α : Type) := Option ι × Law α
abbrev Tape (ι α : Type) := List (Instr ι α)
abbrev Store (α : Type) := List (Law α)
abbrev encInstr (u : ι ↪ List Bool) (e : α ↪ List Bool) := encPair (encOption u) (encLaw e)
abbrev encTape (u : ι ↪ List Bool) (e : α ↪ List Bool) := encList (encInstr u e)
abbrev encStore (e : α ↪ List Bool) := encList (encLaw e)

def empty : Law α := ⟨0,[]⟩
def merge (z : Join α) (p q : Law α) := (couple z.left z.right p q).map z.splice
def reduce (op : ι → Join α) (s : Store α) (i : ι) : Store α :=
  merge (op i) (s.tail.headD empty) (s.headD empty) :: s.tail.tail

def next (op : ι → Join α) (s : Store α) (a : Instr ι α) : Store α :=
  a.1.elim (a.2 :: s) (reduce op s)

def atom (n : ℕ) := 2 * (2*n + 1 + n * (6*n + 3)) + 1

def step (op : ι → Join α) (e : α ↪ List Bool) (n : ℕ) (s : Store α) (a : Instr ι α) :=
  let t := next op s a
  if (encStore e t).length ≤ n * atom n then t else []

def execute (op : ι → Join α) (u : ι ↪ List Bool) (e : α ↪ List Bool)
    (t : Tape ι α) : Law α :=
  (t.foldl (step op e (encTape u e t).length) []).headD empty

variable (op : ι → Join α) (u : ι ↪ List Bool) (e : α ↪ List Bool)

def Modest :=
  ∀ i x y, (e ((op i).splice (x,y))).length ≤
    (e x).length + (e y).length + (u i).length + 1

inductive Compiled : Tape ι α → Law α → Prop where
  | base (p : Law α) (h : Valid p) : Compiled [(none,p)] p
  | join {a b : Tape ι α} {p q : Law α} (i : ι)
      (ha : Compiled a p) (hb : Compiled b q)
      (h : Same (op i).left (op i).right p q) :
      Compiled (a ++ b ++ [(some i,empty)]) (merge (op i) p q)

structure Compact (e : α ↪ List Bool) (n : ℕ) (p : Law α) : Prop where
  valid : Valid p
  rows : p.cells.length ≤ n
  den : p.den.size ≤ n
  width : ∀ z ∈ p.cells, (e z.value).length ≤ n

theorem law_size (p : Law α) : (encLaw e p).length =
    2*p.den.size + 1 + (encList (encCell e) p.cells).length := by
  change (encPair encNat (encList (encCell e)) (p.den,p.cells)).length = _
  rw [length_encPair]
  simp [encNat_apply,Nat.size_eq_bits_len]

theorem row_size (p : Law α) {z : Cell α} (hz : z ∈ p.cells) :
    (e z.value).length ≤ (encLaw e p).length := by
  have h := length_le_encList_of_mem (encCell e) hz
  rw [cell_size] at h
  rw [law_size]
  omega

theorem base_size (p : Law α) (hp : Valid p) :
    Compact e (encTape u e [(none,p)]).length p := by
  have h : (encLaw e p).length ≤ (encTape u e [(none,p)]).length :=
    (length_le_encPair_right (encOption u) (encLaw e) (none,p)).trans
      (length_le_encList_of_mem (encInstr u e) (List.mem_cons_self))
  constructor
  · exact hp
  · have := length_le_length_encList (encCell e) p.cells
    rw [law_size] at h
    omega
  · rw [law_size] at h
    omega
  exact fun z hz => (row_size e p hz).trans h

theorem join_size (i : ι) :
    (u i).length + 1 ≤ (encTape u e [(some i,empty)]).length := by
  rw [list_cons,length_encPair]
  simp
  omega

variable {op u e}

theorem compact_merge (h : Modest op u e) {m n k : ℕ}
    {p q : Law α} {i : ι} (a : Compact e m p) (b : Compact e n q)
    (hk : (u i).length + 1 ≤ k)
    (hs : Same (op i).left (op i).right p q) :
    Compact e (m+n+k) (merge (op i) p q) := by
  have c := correct a.valid b.valid hs
  constructor
  · exact c.valid.map _
  · rw [merge,Law.length_map]
    have := c.sparse
    have := a.rows
    have := b.rows
    omega
  · change (p.den * q.den).size ≤ _
    exact (Nat.size_mul_le _ _).trans ((Nat.add_le_add a.den b.den).trans (Nat.le_add_right _ _))
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  obtain ⟨⟨x,hx,he⟩,⟨y,hy,he'⟩,_⟩ := c.compatible w hw
  have hxy := h i w.value.1 w.value.2
  have h₁ := a.width x hx
  have h₂ := b.width y hy
  rw [he] at h₁
  rw [he'] at h₂
  change (e ((op i).splice w.value)).length ≤ _
  exact hxy.trans (by omega)

theorem Compiled.compact {t : Tape ι α} {p : Law α}
    (h : Compiled op t p) (hm : Modest op u e) : Compact e (encTape u e t).length p := by
  induction h with
  | base p hp => exact base_size u e p hp
  | join i _ _ hs ha hb =>
    rw [list_append,list_append]
    exact compact_merge hm ha hb (join_size u e i) hs

end Poly.Coupling.Stack
