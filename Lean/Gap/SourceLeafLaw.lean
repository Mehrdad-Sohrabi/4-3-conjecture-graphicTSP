import Gap.SourceLeafParity

/-!
# Closing a branch from a strict two-terminal saving

Take p as the degree-two source in the outer graph and a as the sink.
The inner graph shares p. Its two-terminal bound saves exactly what
is needed to pay p's ordinary exit in addition to the reservation at a.
-/
noncomputable section
namespace Gap.Source.Leaf
open Finset Slots Blocks Replacement
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p a c x : V} {Y : Finset V}
    {L : Exterior X V D} {d e : D}

local notation "W" => (insert p Y)
local notation "K" => (part G W)
variable (h : Leaf G p c x Y)
include h

theorem assemble (hg : TwoConnected G) (hd : Subcubic G)
    (ha : a ∉ Y) (hpa : p ≠ a) (hl : L.Linked p a) (hi : ∀ i ∈ Y, ¬ L.Effective i)
    (c₀ c₁ : ↥W → ↥W → ℕ) (ht : Tour K c₀) (ho : OpenTour K (port p Y) h.tip c₁) :
    Program L.a L.b L.z fun I _ w B =>
      ∃ m : I → V → V → ℕ, (∀ i, Outcome G L (B i) (m i)) ∧
      ∑ i, w i * (3 * length (m i)) ≤
        4 * ((Fintype.card ↥Yᶜ : ℝ) - 1) + (length c₀ + 2 * length c₁) := by
  let q : ↥Yᶜ := ⟨a,mem_compl.mpr ha⟩
  have hneq : h.top ≠ q := fun e => hpa (congrArg Subtype.val e)
  have heff : (L.shrink h.top).Effective h.top := Exterior.keep_effective (v:=q) hl hneq
  apply Program.map (tagged (h.outer_two hg) (h.outer_subcubic hd) heff hneq h.top_degree)
  rintro I inst w B _ h₂ _ ⟨m,h₄,h₅,h₆,h₇⟩
  let k := fun i => m i h.top h.start
  have ex (i) : ∃ M, m i = link M h.top h.start (k i) ∧ M h.top h.start = 0 := by
    obtain ⟨M,he⟩ := Adjacent.withdraw (h₄ i).physical.symm h.virtual.ne (k i) le_rfl
    have hu : k i = link M h.top h.start (k i) h.top h.start :=
      congrFun (congrFun he h.top) h.start
    simp [link,h.virtual.ne.symm] at hu
    exact ⟨M,he,by omega⟩
  choose M hm hz using ex
  let n := fun i => chooseState c₀ c₁ (k i)
  let t := fun i => glue (M i) (n i) c x (k i)
  have huv (i) : Outcome G L (B i) (t i) := by
    have hm' := h₄ i
    rw [hm i] at hm'
    exact h.combine (h₅ _ _ _ h.virtual) hi hm' (hz i) (state_choice ht ho _)
  refine ⟨t,huv,?_⟩
  have hk := h₆ _ _ h.virtual
  have he : length c₀ + 2 * length c₁ =
      (∑ i, w i) * (3 * length c₀) +
      (∑ i, if k i = 1 then w i else 0) * (3 * (length c₁ - length c₀)) := by
    unfold k
    rw [h₂,hk]
    ring
  apply le_trans _ (add_le_add_left h₇ _)
  rw [he,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  unfold t
  rw [h.price,← hm i]
  by_cases h' : k i = 1 <;> simp [n,chooseState,h'] <;> ring

theorem law (hg : TwoConnected G) (hd : Subcubic G)
    (ha : a ∉ Y) (hpa : p ≠ a) (hl : L.Linked p a) (hi : ∀ i ∈ Y, ¬ L.Effective i)
    (hs : Strict K (port p Y) h.tip) (d e : D) : TwoLaw G L a p e d := by
  obtain ⟨c₀,c₁,ht,ho,hs⟩ := hs
  apply Program.map (h.assemble hg hd ha hpa hl hi c₀ c₁ ht ho)
  rintro I inst w B _ h₂ h₃ ⟨m,h₄,h₅⟩
  have hn : (Fintype.card ↥W : ℝ) + (Fintype.card ↥Yᶜ : ℝ) =
      Fintype.card V + (1 : ℝ) := by
    norm_cast
    rw [Fintype.card_coe,Fintype.card_coe,card_insert_of_notMem h.endpt,card_compl]
    have := card_le_univ Y
    omega
  refine ⟨m,?_,?_⟩
  · intro i
    have hh := h₄ i
    exact ⟨hh.physical.symm,hh.physical.supp,fun S hs ha _ =>
      hh.physical.conn S hs (fun h => ha (by rw [h]; simp)),hh.parity,hh.external,hh.saturation⟩
  have hr := mean_reserved h₂ (h₃ d)
  have he : (∑ i, w i * ((B i e).toNat : ℝ)) = 2/3 := by
    refine Eq.trans ?_ (h₃ e)
    exact sum_congr rfl fun i _ => by cases B i e <;> simp
  simp_rw [mul_left_comm (w _) 3,← mul_sum] at h₅ hr
  simp only [mul_add,sum_add_distrib]
  linarith

end Gap.Source.Leaf
