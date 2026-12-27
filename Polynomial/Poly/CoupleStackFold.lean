import Poly.CoupleStack

/-! # Exact execution on every well-formed decomposition -/
namespace Poly.Coupling.Stack
open Poly.Splits Machine Turing.MultiTapeTM
variable {α ι : Type} {op : ι → Join α} {u : ι ↪ List Bool} {e : α ↪ List Bool}

theorem rows_size {xs : Rows α} {n : ℕ}
    (h : ∀ z ∈ xs, (e z.value).length ≤ n ∧ z.mass.size ≤ n) :
    (encList (encCell e) xs).length ≤ xs.length * (6*n+3) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x List.mem_cons_self
    specialize ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))
    rw [list_cons,cell_size,List.length_cons,Nat.succ_mul xs.length]
    omega

theorem Compact.push {m n : ℕ} {p : Law α} (h : Compact e m p) (hm : m ≤ n) (s : Store α) :
    (encStore e (p :: s)).length ≤ (encStore e s).length + atom n := by
  have hd := h.den.trans hm
  have hs : (encList (encCell e) p.cells).length ≤ n * (6*n+3) := by
    refine (rows_size ?_).trans (Nat.mul_le_mul_right _ (h.rows.trans hm))
    intro z hz
    exact ⟨(h.width z hz).trans hm,(Nat.size_le_size (h.valid.mass_bound hz)).trans hd⟩
  unfold encStore
  rw [list_cons,law_size,atom]
  omega

theorem Compiled.exec {t : Tape ι α} {p : Law α}
    (h : Compiled op t p) (hm : Modest op u e)
    {n : ℕ} (hn : (encTape u e t).length ≤ n)
    (s : Store α) (hs : (encStore e s).length + t.length * atom n ≤ n * atom n) :
    t.foldl (step op e n) s = p :: s := by
  induction h generalizing s with
  | base p hp =>
    have ht := (base_size u e p hp).push hn s
    simp only [List.length_singleton,one_mul] at hs
    exact ite_eq_left (ht.trans hs)
  | @join a b p q i ha hb hsame ia ib =>
    have hl := (Compiled.join i ha hb hsame).compact hm
    have ht := hl.push hn s
    rw [list_append,list_append] at hn
    simp only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul] at hs
    have hna : (encTape u e a).length ≤ n := by unfold encTape;omega
    have hnb : (encTape u e b).length ≤ n := by unfold encTape;omega
    have hp := (ha.compact hm).push (n:=n) hna s
    rw [List.foldl_append,List.foldl_append,ia hna s (by omega),
      ib hnb (p::s) (by omega)]
    have hb' : (encStore e (merge (op i) p q :: s)).length ≤ n * atom n := by omega
    simp only [List.foldl_cons,List.foldl_nil,step,next,Option.elim_some,reduce,
      List.tail_cons,List.headD_cons,hb',ite_true]

theorem Compiled.correct {t : Tape ι α} {p : Law α} (h : Compiled op t p)
    (hm : Modest op u e) : execute op u e t = p := by
  have hn := length_le_length_encList (encInstr u e) t
  unfold execute
  have hc := Nat.mul_le_mul_right (atom (encTape u e t).length) hn
  rw [h.exec hm le_rfl [] (by simpa [encStore] using hc)]
  rfl

/-- Only the operators occurring in the supplied tree need codes. -/
def Labeled (op : ι → Join α) : {k : ℕ} → {t : Tree k} → Task α t → Prop
  | _, _, .base _ => True
  | _, _, .glue2 a b z => Labeled op a ∧ Labeled op b ∧ ∃ i, op i = z
  | _, _, .glue3 a b z => Labeled op a ∧ Labeled op b ∧ ∃ i, op i = z

/-- Compilation of the task language of `Poly.Schedule` to postfix
instructions. The emitted program has exactly one instruction per node. -/
theorem compile {k : ℕ} {t : Tree k} {W B : ℕ} (q : Task α t) (h : Ready W B q)
    (hlabels : Labeled op q) :
    ∃ code : Tape ι α, code.length = t.nodes ∧ Compiled op code (Splits.run q).p := by
  induction q with
  | base p => exact ⟨_,rfl,.base p h.1⟩
  | glue2 a b z ha hb =>
    obtain ⟨hl,hr,i,hi⟩ := hlabels
    obtain ⟨x,hx,hx'⟩ := ha h.1 hl
    obtain ⟨y,hy,hy'⟩ := hb h.2.1 hr
    have hh := Compiled.join i hx' hy' (by rw [hi]; exact h.2.2)
    rw [hi] at hh
    exact ⟨_,by simp [hx,hy,Tree.nodes,Nat.add_assoc],hh⟩
  | glue3 a b z ha hb =>
    obtain ⟨hl,hr,i,hi⟩ := hlabels
    obtain ⟨x,hx,hx'⟩ := ha h.1 hl
    obtain ⟨y,hy,hy'⟩ := hb h.2.1 hr
    have hh := Compiled.join i hx' hy' (by rw [hi]; exact h.2.2)
    rw [hi] at hh
    exact ⟨_,by simp [hx,hy,Tree.nodes,Nat.add_assoc],hh⟩

end Poly.Coupling.Stack
