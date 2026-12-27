import Poly.CoupleRing

/-!
# An explicit list algorithm for all finite ring instances

Entries are labelled by two natural-number coordinates. The row order is
arbitrary, so long as every coordinate occurs exactly once. The labels
need only be injective. The algorithm preserves the row order.
-/

namespace Poly.Coupling.Ring

abbrev Row := (ℕ × ℕ) × ℕ
abbrev Raw := List Row
abbrev Request := (Raw × Raw) × ℕ × ℕ × ℕ

def put (p q : ℕ) (z : Row) : Row :=
  (z.1, z.2 + (if z.1 = (p,q) then 1 else 0) + (if z.1 = (q,p) then 1 else 0))

def takeOff (p q : ℕ) (z : Row) : Row :=
  (z.1, z.2 - (if z.1 = (p,q) then 1 else 0) - (if z.1 = (q,p) then 1 else 0))

def trim (a : ℕ) (z : Row) : Row :=
  (z.1, if z.1.1 = a ∨ z.1.2 = a then z.2 - 2 else z.2)

def sumRaw (m : Raw) := (m.map Prod.snd).sum

def prefer (m n : Raw) := if sumRaw m ≤ sumRaw n then m else n

def has (m : Raw) (p a : ℕ) := m.any (fun z => decide (z.1 = (p,a)) && decide (0 < z.2))

def react (m : Raw) (p a : ℕ) :=
  if has m p a then m.map (takeOff p a) else (m.map (trim a)).map (put p a)

def program (r : Request) : Raw × Raw :=
  let t := prefer r.1.1 (r.1.2.map (put r.2.1 r.2.2.2))
  (t,react t r.2.1 r.2.2.1)

variable {V : Type} [DecidableEq V] (e : V ↪ ℕ) (xs : List (V × V))
    (m n : Mat V) (p a q : V)

def record (m : Mat V) : Raw := xs.map (fun ij => ((e ij.1,e ij.2),m ij.1 ij.2))

theorem encode_put : (record e xs m).map (put (e p) (e q)) = record e xs (restore m p q) := by
  simp only [record,List.map_map]
  apply List.map_congr_left
  rintro ⟨i,j⟩ _
  simp only [Function.comp_apply,put,restore,Prod.mk.injEq,e.injective.eq_iff]
  split_ifs <;> grind

theorem encode_off : (record e xs m).map (takeOff (e p) (e a)) = record e xs (remove m p a) := by
  simp only [record,List.map_map]
  apply List.map_congr_left
  rintro ⟨i,j⟩ _
  simp only [Function.comp_apply,takeOff,remove,Prod.mk.injEq,e.injective.eq_iff]
  split_ifs <;> grind

theorem encode_trim : (record e xs m).map (trim (e a)) = record e xs (peel m a) := by
  simp [record,List.map_map,Function.comp_def,trim,peel]

theorem encode_has (hc : ∀ ij, ij ∈ xs) :
    has (record e xs m) (e p) (e a) = true ↔ 0 < m p a := by
  simp [has,record,List.any_eq_true,hc]

theorem encode_react (hc : ∀ ij, ij ∈ xs) :
    react (record e xs m) (e p) (e a) = record e xs (reopen m p a) := by
  simp only [react,reopen,encode_has e xs m p a hc,encode_off,encode_trim,encode_put]
  split <;> rfl

variable [Fintype V]

theorem encode_sum (hc : ∀ ij, ij ∈ xs) (hd : xs.Nodup) : sumRaw (record e xs m) = entries m := by
  have h : xs.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hc i)
  rw [sumRaw,record,List.map_map,← List.sum_toFinset _ hd,h,Fintype.sum_prod_type]
  rfl

theorem encode_prefer (hc : ∀ ij, ij ∈ xs) (hd : xs.Nodup) :
    prefer (record e xs m) (record e xs n) = record e xs (cheaper m n) := by
  rw [prefer,cheaper,encode_sum e xs m hc hd,encode_sum e xs n hc hd]
  split <;> rfl

/-- The same list program implements the proven repair on arbitrary
finite inputs. -/
theorem program_eq (hc : ∀ ij, ij ∈ xs) (hd : xs.Nodup) :
    program ((record e xs m,record e xs n),e p,e a,e q) =
    (record e xs (repair m n p a q).1,record e xs (repair m n p a q).2) := by
  simp only [program,repair,encode_put,encode_prefer e xs _ _ hc hd,encode_react e xs _ _ _ hc]

end Poly.Coupling.Ring
