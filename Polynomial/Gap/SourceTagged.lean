import Gap.SourceInactive
import Gap.Adjacent
import Gap.Subcubic

/-!
# An order retaining the single-use marginal of every physical edge

An edge of the simple host appears exactly once among the labels.
This lets a later replacement use its single-use event directly.
-/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D}

def Tagged (G : SimpleGraph V) (L : Exterior X V D) : Prop :=
  Program L.a L.b L.z fun I _ w C =>
    ∃ M : I → V → V → ℕ,
    (∀ i, Outcome G L (C i) (M i)) ∧
    (∀ i u v, G.Adj u v → M i u v ≤ 2) ∧
    (∀ u v, G.Adj u v → (∑ i, if M i u v = 1 then w i else 0) = 2/3) ∧
    ∑ i, w i * (3 * length (M i)) ≤ 4 * ((Fintype.card V : ℝ) - 1)

omit [Fintype V] in
theorem Plan.single (h : Plan G c p A B f)
    (hinj : ∀ d e, A d = A e → B d = B e → d = e) (m : E → ℕ) (e : E) :
    matrix A B m (A e) (B e) = m e := by
  rw [matrix,sum_eq_single_of_mem e (mem_univ _)]
  · simp [(h.loopless e).symm]
  intro d _ hne
  have hh : ¬ (A d = A e ∧ B d = B e) := fun h' => hne (hinj d e h'.1 h'.2)
  have := h.desc e
  have := h.desc d
  split_ifs <;> grind

theorem Plan.tagged (h : Plan G c p A B f)
    (hinj : ∀ d e, A d = A e → B d = B e → d = e)
    (hcov : ∀ i j, G.Adj i j → ∃ e, (A e = i ∧ B e = j) ∨ (A e = j ∧ B e = i))
    (hc : L.Effective c) : Tagged G L := by
  have hp (x) (hx : x ∈ pairs (X:=X) A) :
      ((inc (L.tail A) (L.head B) x).filter fun e => marked A x e).card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [marked_set,card_image_of_injective _ Sum.inr_injective]
    exact (mem_filter.mp hi).2
  apply Program.install L A B (Uniform.reach h.connected) (pairs A) (marked A)
    (by simp [pairs]) (h.expanded_loopless L) (h.expanded_safe L) (h.split_safe hc) hp
  intro I inst w C _ h₂ h₃ h₄
  obtain ⟨R,hR,hcovered⟩ := reserves A B c p h.loopless f h.desc h.source
    (fun i _ => h.degrees i) h.down h.up
  let U := fun i => C i ∘ (inr : E → D ⊕ E)
  let M := fun i => matrix A B (copies R (U i))
  refine ⟨M,
    fun i => h.realize R hcovered _ (h₃ i),?_,?_,?_⟩
  · intro i u v he
    obtain ⟨e,he⟩ := hcov u v he
    have hm : M i u v = copies R (U i) e := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h.single hinj _ _
      exact (matrix_symm _ _ _ _ _).trans (h.single hinj _ _)
    rw [hm]
    unfold copies
    split_ifs <;> decide
  · intro u v he
    obtain ⟨e,he⟩ := hcov u v he
    refine Eq.trans ?_ (h₄ (inr e))
    apply sum_congr rfl
    intro i _
    have hm : M i u v = copies R (U i) e := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h.single hinj _ _
      exact (matrix_symm _ _ _ _ _).trans (h.single hinj _ _)
    rw [hm]
    cases he' : C i (inr e) <;> cases hr : R e <;> simp [copies,U,he',hr]
  simp only [M,matrix_length,mul_sum]
  rw [sum_comm]
  exact le_trans (le_of_eq (sum_congr rfl fun e _ =>
    mean_price w U h₂ (fun q => h₄ (inr q)) R e)) hR

theorem tagged (hg : TwoConnected G) (hsub : Subcubic G) (hc : L.Effective c)
    (hcp : c ≠ p) (h₂ : (neigh G c).card = 2) : Tagged G L := by
  have hn : 3 ≤ Fintype.card V := by
    have := card_lt_univ_of_notMem (s := neigh G c) (x := c) (by simp)
    omega
  obtain ⟨f,hf,hd,hu⟩ := Terminal.st hg hcp (card_pos.mp (by omega))
  obtain ⟨E,inst,A,B,adj,hb,lt,hle,down,up,hinj,_⟩ := Slice.edge_order hg hn hf hd
  have h : Plan G c p A B f := by
    refine ⟨hcp,adj,hb,lt,(hle c).trans h₂.le,fun i => (hle i).trans (hsub i),down,?_⟩
    intro i hi hi'
    obtain ⟨j,hj,hij⟩ := hu i hi hi'
    obtain ⟨e,he,_⟩ := up _ _ hj hij
    exact ⟨e,he⟩
  apply h.tagged hinj _ hc
  intro i j hij
  rcases lt_or_gt_of_ne (hf.ne hij.ne) with he|he
  · obtain ⟨e,hb,ha⟩ := up i j hij he
    exact ⟨e,.inr ⟨ha,hb⟩⟩
  obtain ⟨e,hb,ha⟩ := up j i hij.symm he
  exact ⟨e,.inl ⟨ha,hb⟩⟩

end Gap.Source
