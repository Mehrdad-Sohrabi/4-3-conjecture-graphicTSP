import Poly.LPTemplate

/-! Size of the complete schedule, including the classification tests. -/
namespace Poly.Face.Controller
open Adaptive Cslib.Complexity Turing.MultiTapeTM

def guardBits (n : ℕ) := 9 + (n+1) * (2*(n^3+n^2)+1)
def rowBits (n : ℕ) := 2*((n^2+n)*9)+1+(n+4)
def templBits (n : ℕ) := 2 * (3*(2*guardBits n+1)) + 1 + (2*rowBits n + 1 + rowBits n)
def matrixBits (n : ℕ) := (n^3+4*n^2+5*n) * (2*templBits n+1)
def scheduleBits (n d : ℕ) :=
  2*initialBits n + 1 + (2*(n^2+n) + 1 + (2*matrixBits n+1+inputBits n d))

variable {V : Type} [DecidableEq V] (a : Index V)

omit [DecidableEq V] in
theorem guard_length (g : Guard) (hl : g.2.length ≤ a.size + 1)
    (hi : ∀ i ∈ g.2, i < a.cells.size) :
    (EG g).length ≤ guardBits a.size := by
  have he : a.cells.size = a.size^3 + a.size^2 := by
    change a.size*a.size + a.size*(a.size*a.size) = _
    ring
  have hb := length_encList_le encUnary g.2 (b:=a.cells.size) (by
    intro i hh; simpa [encUnary_apply] using (hi i hh).le)
  rw [he] at hb
  have h₁ : (encPair encBool encBool g.1).length = 4 := by
    rcases g with ⟨⟨(_|_),(_|_)⟩,l⟩ <;> rfl
  rw [EG,length_encPair,h₁,guardBits]
  exact Nat.add_le_add_left (hb.trans (Nat.mul_le_mul_right _ hl)) _

omit [DecidableEq V] in
theorem guards_length (r : Label V) :
    (encList EG (guards a r)).length ≤ 3*(2*guardBits a.size+1) := by
  have hs (p : Bool × Bool) (i : V) :
      (EG (p,indices a i)).length ≤ guardBits a.size := by
    refine guard_length _ _ (by simp [indices]) ?_
    intro k hk
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hk
    exact (a.cells.atIndex.symm _).isLt
  have h : ∀ g ∈ guards a r, (EG g).length ≤ guardBits a.size := by
    rcases r with (⟨⟨i,j⟩,k⟩|⟨i,k⟩|⟨i,j,k⟩)
    · simp only [guards,List.forall_mem_singleton]
      refine guard_length _ _ (by simp) ?_
      simp only [List.forall_mem_singleton]
      exact (a.cells.atIndex.symm _).isLt
    · simp only [guards,List.forall_mem_singleton]
      exact hs _ _
    simp only [guards,List.forall_mem_cons]
    exact ⟨hs _ _,hs _ _,hs _ _,by simp⟩
  have hl : (guards a r).length ≤ 3 := by
    rcases r with (⟨⟨i,j⟩,k⟩|⟨i,k⟩|⟨i,j,k⟩) <;> simp [guards]
  exact (length_encList_le EG _ h).trans (Nat.mul_le_mul_right _ hl)

omit [DecidableEq V] in
private theorem cols_length : a.cols.size = a.size^2+a.size := by
  change a.size * a.size + a.size = _
  ring

theorem branch_length (r : Label V) (b : Bool) :
    (encLinearInequality (branch a r b)).length ≤ rowBits a.size := by
  have ht := small_coefficients (rows:=[]) (N:=0) (M:=0)
    (profile r b) a.size (by simp [Small]) (.inl r)
  rw [max_eq_left (by omega)] at ht
  have hb : |(branch a r b).bound| ≤ ((a.size + 3 : ℕ) : ℤ) := ht.2
  have hc : ∀ z ∈ (branch a r b).coeffs, |z| ≤ 3 := by
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact ht.1 _
  have hl : (encList encIntBin (branch a r b).coeffs).length ≤ (a.size^2+a.size)*9 := by
    refine (coeff_size hc).trans ?_
    simp [branch,cols_length]
  change (encPair (encList encIntBin) encIntBin
    ((branch a r b).coeffs,(branch a r b).bound)).length ≤ _
  rw [length_encPair,rowBits]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _) (int_size hb)

theorem templates_length : (encList ER (templates a)).length ≤ matrixBits a.size := by
  have h : ∀ r ∈ templates a, (ER r).length ≤ templBits a.size := by
    intro r hr
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
    simp only [ER,length_encPair,template,templBits]
    exact Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (guards_length a _)) _)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (branch_length a _ _)) _)
        (branch_length a _ _))
  have hl : (templates a).length = a.size^3+4*a.size^2+5*a.size := by
    rw [templates,List.length_ofFn]
    change a.size * a.size * 4 + (a.size * 5 + a.size * (a.size * a.size)) = _
    ring
  refine (length_encList_le ER _ h).trans ?_
  rw [hl]; exact le_rfl

variable [Fintype V]

theorem schedule_length (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (D : List (V × V)) :
    (EA (schedule a G s D)).length ≤ scheduleBits (Fintype.card V) D.length := by
  let c : Mask V := ⟨fun _ _ => false,fun _ => false⟩
  have hbatch := (length_le_encPair_right feasibilityInput (encList EB) (encode a c D)).trans
    (encode_size a c D)
  have hmat := templates_length a
  have hopt := objective_length a G s
  change (encList EB ((stages D).map (batch a (limit a.size D)))).length ≤ _ at hbatch
  simp only [EA,schedule,length_encPair,encUnary_apply,List.length_replicate,cols_length,
    scheduleBits] at hopt ⊢
  rw [← a.size_eq] at hopt ⊢
  omega

end Poly.Face.Controller
