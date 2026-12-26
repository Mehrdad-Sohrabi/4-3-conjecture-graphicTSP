import Gap.JoinDualSafe

/-! # A connected replacement on the quiet shore with two sinks -/
noncomputable section
namespace Gap.Source.Dual
open Finset Sum Labelled Circle.Stem Slots Terminal Missing Gap.Source.Patch
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G H : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}
    {j k : E} {x y : ↥Z}

variable (h : Dual H c p a A B f)
include h

omit [Fintype X] in
theorem cut_patch (C : D ⊕ E → Bool)
    (hg : Good (L.tail A) (L.head B) (blocked A Z) (marked A) C)
    (hj : A j ∈ Z) (hj' : B j ∉ Z) (hlow : ∀ i ∈ Z, f (A j) ≤ f i)
    {n : ↥Z → ↥Z → ℕ} (hn : ∀ T, T.Nonempty → T ≠ univ → 0 < cut n T)
    (S : Finset V) (hs : S.Nonempty) (hp : p ∉ S) (ht : a ∉ S) :
    0 < cut (Blocks.extend n + matrix A B
      (strip A B Z (copies (feeBit A Z j) (C ∘ inr)))) S := by
  let M := strip A B Z (copies (feeBit A Z j) (C ∘ inr))
  have cross (e) (ha : A e ∈ S) (hb : B e ∉ S) (he : 0 < M e) :
      0 < cut (Blocks.extend n + matrix A B M) S :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,ha,sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨_,mem_compl.mpr hb,Nat.add_pos_right _ (matrix_uses A B M e he)⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S f hs
  by_cases hiz : i ∈ Z
  · by_cases hx : A j ∈ S
    · have hb : B j ∉ S := fun hb => (h.desc j).not_ge ((hlow i hiz).trans (hmin _ hb))
      exact cross _ hx hb (by cases hh : C (inr j) <;> simp [M,strip,copies,feeBit,hj,hj',hh])
    have he := hn (Blocks.shore Z S) ⟨⟨i,hiz⟩,Blocks.mem_shore.mpr hi⟩
      (fun he => hx (Blocks.mem_shore.mp
        (show (⟨A j,hj⟩ : ↥Z) ∈ Blocks.shore Z S by rw [he];simp)))
    by_contra! hz
    apply he.ne'
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    by_contra hne
    have hu' := Blocks.mem_shore.mp hu
    have hv' : v.val ∉ S := fun hr => mem_compl.mp hv (Blocks.mem_shore.mpr hr)
    have hn' : 0 < Blocks.extend n u.val v.val := by simpa [Blocks.extend] using Nat.pos_of_ne_zero hne
    exact hz.not_gt (sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,hu',sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨_,mem_compl.mpr hv',Nat.add_pos_left hn' _⟩⟩)
  obtain ⟨e,rfl,he⟩ := h.usable_off j C hg i ⟨ne_of_mem_of_not_mem hi hp,ne_of_mem_of_not_mem hi ht⟩ hiz
  exact cross _ hi (fun hb => (h.desc _).not_ge (hmin _ hb)) (by simpa [M,strip,hiz])

theorem patched (hle : H ≤ G) (C : D ⊕ E → Bool)
    (hg : Good (L.tail A) (L.head B) (blocked A Z) (marked A) C)
    (hj : A j ∈ Z) (hj' : B j ∉ Z) (hlow : ∀ i ∈ Z, f (A j) ≤ f i)
    (hcut : crossing A B Z = {j,k}) (hne : j ≠ k)
    (hx : tip A B Z j x.val) (hy : tip A B Z k y.val) (hxy : x ≠ y)
    (he : ∀ i ∈ Z, Even (L.load (C ∘ inl) i))
    {m n : ↥Z → ↥Z → ℕ} (hm : Tour (Blocks.part G Z) m)
    (hn : OpenTour (Blocks.part G Z) x y n) :
    BothOutcome G L p a (C ∘ inl)
      (Blocks.extend (Missing.state m n (C (inr j))) +
        matrix A B (strip A B Z (copies (feeBit A Z j) (C ∘ inr)))) := by
  let R := feeBit A Z j
  let M := copies R (C ∘ inr)
  let N := matrix A B (strip A B Z M)
  have base (i : V) : Even (deg (matrix A B M) i + L.load (C ∘ inl) i) := by
    have hh := (hg (inr i)).1
    rw [L.inside,Nat.even_add] at hh
    rw [matrix_degree _ _ _ h.loopless,Nat.even_add]
    exact (copies_parity _ _ _).trans hh.symm
  have h₀ (i) (hi : i ∈ Z) := (Nat.even_add.mp (base i)).mpr (he _ hi)
  have states := gate_state hm hn (C (inr j)) (fun i => deg N i.val)
    (two_loads R (C ∘ inr) h.loopless hcut hne hx hy hxy h₀)
  refine ⟨?_,?_,h.cut_patch C hg hj hj' hlow states.2.2.2,?_,
    L.project A B C (fun i => (hg i).1),?_⟩
  · intro i v
    simp only [Pi.add_apply]
    rw [matrix_symm]
    congr 1
    by_cases hi : i ∈ Z <;> by_cases hv : v ∈ Z <;> simp [Blocks.extend,hi,hv]
    exact states.1 _ _
  · intro i v hij
    have h₁ : Blocks.extend (Missing.state m n (C (inr j))) i v = 0 := by
      by_cases hi : i ∈ Z <;> by_cases hv : v ∈ Z <;> simp [Blocks.extend,hi,hv]
      exact states.2.1 ⟨i,hi⟩ ⟨v,hv⟩ hij
    simp only [Pi.add_apply,h₁,zero_add]
    apply sum_eq_zero
    intro e _
    have he := hle (h.host e)
    have hf := he.symm
    split_ifs <;> grind
  · intro i
    rw [total_degree]
    by_cases hi : i ∈ Z
    · rw [Nat.even_add]
      apply iff_of_true _ (he _ hi)
      have hh := states.2.2.1 ⟨i,hi⟩
      rw [← degree_in] at hh
      exact hh
    rw [degree_out _ _ hi,zero_add,external _ h.loopless hi]
    exact base i
  intro i hi hd
  have hd' : (inc (L.tail A) (L.head B) (inl i)).card = 3 := by
    simpa [chosen,hd] using L.outside A B (fun _ => true) i hi
  rw [← L.outside A B C i hi]
  exact (hg _).2.1 (by simp [blocked,pairs]) hd'

end Gap.Source.Dual
