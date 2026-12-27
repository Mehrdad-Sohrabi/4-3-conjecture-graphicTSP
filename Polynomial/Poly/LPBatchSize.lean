import Poly.LPBatch

/-! A polynomial bound for the full encoded input of the adaptive machine. -/
namespace Poly.Face.Adaptive
open Cslib.Complexity Turing.MultiTapeTM
variable {V : Type} [DecidableEq V]

def baseBits (n : ℕ) := wireSize (n^2+n) (n^3+4*n^2+5*n) (n+3)
def trialBits (n M : ℕ) := 2*(M+2)+1 + (2*((n^2+n)*9)+1+(M+4))
def groupBits (n M : ℕ) := 2*trialBits n M+1 + (M+3)*(2*trialBits n M+1)
def inputBits (n d : ℕ) :=
  2*baseBits n+1 + (2*d+2)*(2*groupBits n (d+2*n)+1)

variable (a : Index V)

omit [DecidableEq V] in
private theorem col_count : a.cols.size = a.size^2 + a.size := by
  change a.size * a.size + a.size = _
  ring

omit [DecidableEq V] in
private theorem row_count : (baseLabels a).size = a.size^3 + 4*a.size^2 + 5*a.size := by
  change a.size * a.size * 4 + (a.size * 5 + a.size * (a.size * a.size)) = _
  ring

theorem base_size (c : Mask V) :
    (feasibilityInput (base a c)).length ≤ baseBits a.size := by
  have h (i) : Tiny (a.size+3) (baseRow a.size c i) := by
    have hb := small_coefficients (rows := []) (N:=0) (M:=0) c a.size
      (by simp [Small]) (.inl i)
    rw [max_eq_left (by omega)] at hb
    exact hb
  refine (render_feasibility (B:=a.size+3) (baseLabels a).atIndex a.cols.atIndex
    (baseRow a.size c) h).trans ?_
  rw [col_count,row_count]
  exact le_rfl

theorem trial_size (g : Goal V) {k M : ℕ} (hk : k ≤ M+2) :
    (ET (trial a (g,k))).length ≤ trialBits a.size M := by
  have hs : Small 1 (M+2) [(g,k)] := by simp [Small,hk]
  let c : Mask V := ⟨fun _ _ => false,fun _ => false⟩
  have ht := small_coefficients c 0 hs (.inr 0)
  have h : Tiny (max (0 + 3) (M+2)) (extraRow (g,k)) := ht
  let row := (trial a (g,k)).2
  have hb : |row.bound| ≤ ((M+3 : ℕ) : ℤ) := h.2.trans (Int.ofNat_le.mpr (by omega))
  have hc : ∀ z ∈ row.coeffs, |z| ≤ 3 := by
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact h.1 _
  have hl : (encList encIntBin row.coeffs).length ≤ (a.size^2+a.size)*9 := by
    refine (coeff_size hc).trans ?_
    simp [row,trial,col_count]
  have hi := int_size hb
  change (encPair encUnary (encPair (encList encIntBin) encIntBin)
    (k,row.coeffs,row.bound)).length ≤ _
  rw [length_encPair]
  simp only [encUnary_apply,List.length_replicate,length_encPair,trialBits]
  omega

theorem batch_size (g : Goal V) (M : ℕ) :
    (EB (batch a M g)).length ≤ groupBits a.size M := by
  have hcap : cap M g ≤ M+2 := by cases g <;> simp [cap]
  have h (x : Trial) (hx : x ∈ (batch a M g).2) : (ET x).length ≤ trialBits a.size M := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    exact trial_size a g ((Nat.le_of_lt_succ (List.mem_range.mp hk)).trans hcap)
  have hl : (batch a M g).2.length ≤ M+3 := by simp [batch]; omega
  rw [EB,length_encPair,groupBits]
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (trial_size a g (Nat.zero_le _))) _)
    ((length_encList_le ET _ h).trans (Nat.mul_le_mul_right _ hl))

theorem encode_size (c : Mask V) (D : List (V × V)) :
    (EI (encode a c D)).length ≤ inputBits a.size D.length := by
  have h (b : Batch) (hb : b ∈ (encode a c D).2) :
      (EB b).length ≤ groupBits a.size (limit a.size D) := by
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hb
    exact batch_size a g _
  have hs := length_encList_le EB _ h
  have hl : (encode a c D).2.length = 2 * D.length + 2 := by
    simp [encode,stages]; omega
  rw [hl] at hs
  rw [EI,length_encPair,inputBits]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (base_size a c)) _) hs

end Poly.Face.Adaptive
