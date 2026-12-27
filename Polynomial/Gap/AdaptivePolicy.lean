import Gap.AdaptiveCutThree

/-!
# A distribution on the completed kernel before subdividing labels

The bit B is the single-use bit. D marks the additional doubled labels.
After dropping the dummy, the positive labels connect the kernel vertices.
The cost tracks the expected number of doubles times six. Every selected
edge has prescribed marginal, so this is the only quantity that varies.
-/
noncomputable section
namespace Gap.Adaptive.Policy
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {z c i : ℕ} {b : J.Edge} {B : J.Edge → Bool}
    {D : J.Edge → Prop} {r : ℕ → ℕ} {I : Type} [Fintype I]

def charge (D : J.Edge → Prop) := ∑ e, if D e then (1 : ℝ) else 0

def constant (J : MGraph) (P : ℕ → Prop) :=
  ∀ u ∈ J.verts, ∀ v ∈ J.verts, P u ↔ P v

def agrees (P : ℕ → Prop) (e : J.Edge) := P (J.ends e).1 ↔ P (J.ends e).2

lemma agrees_iff {P : ℕ → Prop} (hb : Joins b z c) : agrees P b ↔ (P z ↔ P c) := by
  rcases hb with h|h <;> simp [agrees,h,iff_comm]

structure Run (b : J.Edge) (B : J.Edge → Bool) (D : J.Edge → Prop) : Prop where
  off : ¬D b
  disjoint : ∀ f, D f → B f = false
  connected : ∀ P : ℕ → Prop, (∀ f, f ≠ b → B f = true ∨ D f → agrees P f) → constant J P

def Feasible (b : J.Edge) (strict : Prop) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → J.Edge → Bool) (D : I → J.Edge → Prop),
    Law J p B ∧ (∀ i, Run b (B i) (D i)) ∧
      6 * ∑ i, p i * charge (D i) ≤ J.verts.toFinset.card - (2 : ℝ) ∧
      (strict → 6 * ∑ i, p i * charge (D i) < J.verts.toFinset.card - (3 : ℝ))

lemma labels (h : Regular J) :
    2 * (Fintype.card J.Edge : ℝ) = 3 * (J.verts.toFinset.card : ℝ) := by
  have hh := sum_degIn_verts h.wf (fun _ => True)
  rw [sum_congr rfl (fun v hv => (degIn_true v).trans
    (h.cubic v (List.mem_toFinset.mp hv))),sum_const,smul_eq_mul,filter_true,card_univ] at hh
  exact_mod_cast (show 2 * Fintype.card J.Edge = 3 * J.verts.toFinset.card by omega)

def doubles (r : ℕ → ℕ) (B : J.Edge → Bool) (e : J.Edge) :=
  B e = false ∧ (outgoing J r (rear r e)).card = 1

lemma unique_off (h : IsPerfectMatching J (fun j => B j = false)) (hi : i ∈ J.verts) :
    ∃ e, ∀ f, (B f = false ∧ J.Incident f i) ↔ f = e := by
  obtain ⟨e,he⟩ := card_eq_one.mp (h _ hi)
  exact ⟨e,fun f => by simpa using Finset.ext_iff.mp he f⟩

lemma pick (h : IsPerfectMatching J (fun j => B j = false)) (hi : i ∈ J.verts)
    (S : Finset J.Edge) (hs : S ⊆ star J i) (hc : 2 ≤ S.card) :
    ∃ f ∈ S, B f = true := by
  obtain ⟨e,he⟩ := unique_off h hi
  by_contra! hn
  have sub : S ⊆ {e} := fun f hf => mem_singleton.mpr
    ((he f).mp ⟨by simpa using hn f hf,mem_star.mp (hs hf)⟩)
  have := card_le_card sub
  rw [card_singleton] at this
  omega

lemma usable (h : Regular J) (hb : Joins b z c) (R : Placement J z c)
    (hB : IsPerfectMatching J (fun j => B j = false)) (hi : i ∈ J.verts) (hn : i ≠ c) :
    ∃ f, f ≠ b ∧ rear R.rank f = i ∧ (B f = true ∨ doubles R.rank B f) := by
  have hm := (incident_ends hb z).mpr (.inl rfl)
  by_cases hz : i = z
  · subst i
    have hs : ((star J z).erase b).card = 2 := by
      rw [card_erase_of_mem (mem_star.mpr hm),show (star J z).card = 3 from h.cubic _ hi]
    obtain ⟨f,hf,hf'⟩ := pick hB hi _ (erase_subset b (star J z)) hs.ge
    exact ⟨f,(mem_erase.mp hf).1,(R.high f).mpr (mem_star.mp (mem_erase.mp hf).2),Or.inl hf'⟩
  have ne (e) (he : e ∈ outgoing J R.rank i) : e ≠ b :=
    fun h' => hz ((mem_out.mp he).symm.trans ((R.high _).mpr (h'.symm ▸ hm)))
  rcases R.interior i hi hz hn with hc|hc
  · obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (outgoing J R.rank i).card by omega)
    refine ⟨f,ne _ hf,mem_out.mp hf,?_⟩
    cases he : B f <;> simp [doubles,he,mem_out.mp hf,hc]
  obtain ⟨f,hf,hf'⟩ := pick hB hi (outgoing J R.rank i) (fun _ he => out_le he) hc.ge
  exact ⟨f,ne _ hf,mem_out.mp hf,Or.inl hf'⟩

lemma run (h : Regular J) (hb : Joins b z c) (R : Placement J z c)
    (hB : IsPerfectMatching J (fun j => B j = false)) : Run b B (doubles R.rank B) := by
  refine ⟨?_,fun _ he => he.1,?_⟩
  · have hz := (vertices h.wf hb).1
    rw [doubles,(R.high b).mpr ((incident_ends hb z).mpr (.inl rfl)),R.start_card h hz]
    simp
  intro P hP
  have key (v) (hv : v ∈ J.verts) : P v ↔ P c := by
    by_contra hn
    let S := J.verts.toFinset.filter fun i => ¬ (P i ↔ P c)
    obtain ⟨u,hu,hm⟩ := exists_min_image S R.rank
      ⟨v,mem_filter.mpr ⟨List.mem_toFinset.mpr hv,hn⟩⟩
    obtain ⟨hu',hn'⟩ := mem_filter.mp hu
    obtain ⟨f,hf,he,ha⟩ := usable h hb R hB (List.mem_toFinset.mp hu')
      (by rintro rfl; exact hn' Iff.rfl)
    have hs := (agrees_iff (ends_oriented R.rank f)).mp (hP _ hf ha)
    have hh := R.down f
    rw [he] at hs hh
    exact hh.not_ge (hm _ (mem_filter.mpr ⟨List.mem_toFinset.mpr
      (vertices h.wf (ends_oriented R.rank f)).2.1,fun he => hn' (hs.trans he)⟩))
  exact fun i hi j hj => (key i hi).trans (key j hj).symm

lemma count (h : Regular J) (hb : Joins b z c) (R : Placement J z c) :
    2 * ∑ e : J.Edge, reserved R.rank e = J.verts.toFinset.card - (2 : ℝ) := by
  obtain ⟨hz,hc,hne⟩ := vertices h.wf hb
  have location (e : J.Edge) (_ : e ∈ univ) : rear R.rank e ∈ J.verts.toFinset :=
    List.mem_toFinset.mpr (vertices h.wf (ends_oriented R.rank e)).1
  have point (i) (hi : i ∈ J.verts.toFinset) :
      (∑ e ∈ outgoing J R.rank i, ((1 : ℝ) + reserved R.rank e)) =
        2 + (if i = z then 1 else 0) - (if i = c then 2 else 0) := by
    have hh (e) (he : e ∈ outgoing J R.rank i) :
        (1 : ℝ) + reserved R.rank e = 1 + if (outgoing J R.rank i).card = 1 then 1 else 0 := by
      rw [reserved,mem_out.mp he]
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
    by_cases he : i = z
    · subst i; norm_num [hne,R.start_card h hz]
    by_cases he' : i = c
    · subst i
      have eq : outgoing J R.rank c = ∅ := eq_empty_of_forall_notMem fun e he => R.low e (mem_out.mp he)
      norm_num [eq,he]
    rcases R.interior i (List.mem_toFinset.mp hi) he he' with hu|hu <;> norm_num [hu,he,he']
  have hh := sum_fiberwise_of_maps_to location (fun e => (1 : ℝ) + reserved R.rank e)
  unfold outgoing at point
  rw [sum_congr rfl point,sum_sub_distrib,sum_add_distrib,sum_add_distrib] at hh
  simp [hz,hc] at hh
  have hr := labels h
  simp at hr
  linarith

end Gap.Adaptive.Policy
