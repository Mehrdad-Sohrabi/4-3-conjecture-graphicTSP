import Gap.EarSingle

/-! # Odd members with a bounded set of active sites -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Labelled Missing Accounts Contraction Assembly Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  (X : Wiring M G) {k : Member M} (W : Wheel G k)

def activeSet := univ.filter fun p => X.Active k (W.point p)

lemma active_mem (p) : p ∈ X.activeSet W ↔ X.Active k (W.point p) := by
  simp [activeSet]

lemma active_contact {p} (hp : X.Active k (W.point p)) :
    p ∈ (inc (Ear.host M G).a (Ear.host M G).b k).image W.port := by
  obtain ⟨_,d,_,j,_,hd,_,ht,_⟩ := hp
  have hm : d ∉ X.insideAt k (W.point p) := of_decide_eq_false hd
  have hi : X.a d = W.point p ∨ X.b d = W.point p := ht.imp And.left And.left
  have hn : ¬ (X.a d ∈ fiber k ∧ X.b d ∈ fiber k) := fun h =>
    hm (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,h⟩)
  have hx := W.owner p
  cases d with
  | inl d =>
    have he : part M d.val.1 = part M d.val.2 := (internal.mp d.property.1).2
    simp only [a,b,Sum.elim_inl,mem_fiber] at hn hi
    grind
  | inr e =>
    have he := X.original e
    simp only [Links.Ends.joins] at he
    have hh : e.val.val.1 = W.point p ∨ e.val.val.2 = W.point p := by grind
    refine mem_image.mpr ⟨e.val,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change part M e.val.val.1 = k ∨ part M e.val.val.2 = k
      grind
    rcases hh with h|h
    · simp only [Wheel.port,h,hx,ite_true,W.pos_point]
    have hn : part M e.val.val.1 ≠ k := fun ha => e.val.property.2.1 (by rw [h,hx,ha])
    simp [Wheel.port,h,hn,W.pos_point]

lemma active_bound (ht : Three W.rim) : (X.activeSet W).card ≤ 3 := by
  exact (card_le_card (show X.activeSet W ⊆
    (inc (Ear.host M G).a (Ear.host M G).b k).image W.port from fun p hp =>
      X.active_contact W ((X.active_mem W p).mp hp))).trans ht.2.le

lemma physical_site {x : V} (hx : x ∈ fiber k) (ha : X.Active k x) :
    ∃ p ∈ X.activeSet W, W.point p = x := by
  have h := W.point_pos (mem_fiber.mp hx)
  exact ⟨_,(X.active_mem W _).mpr (by rwa [h]),h⟩

lemma no_active (hzero : X.activeSet W = ∅) (ho : X.Down k) (hn : (X.outs k).Nonempty)
    (ht : Odd (fiber k).card) :
    X.pay k (base k - 5 + (2 * ((X.outs k).card : ℝ) + 2)) := by
  obtain ⟨m,hm,hl⟩ := W.closed_state
  obtain ⟨r,hr,hprice⟩ := X.reserve hn
  refine ⟨fun _ => ∅,by simp [Bundle],?_⟩
  intro I inst p B hw hh
  refine ⟨fun i => Accounts.append X.a X.b (fiber k) r (B i) m,?_,?_⟩
  · intro i
    apply append_local X.physical ho hr hm.symm hm.supp _ hm.conn
    intro v
    apply (hm.even v).add
    apply no_split_even (fun e => (X.physical e).ne) (hw.even i) (filter_subset _ _)
    intro h
    obtain ⟨a,ha,_⟩ := X.physical_site W v.property h
    rw [hzero] at ha
    contradiction
  rw [append_price hw (fun _ => m),← sum_mul,hw.prob,one_mul,hl]
  change _ + ∑ e ∈ X.outs k, price r e ≤ _
  rw [hprice,base]
  have hq : 5 ≤ ((fiber k).card : ℝ) := by
    have := W.large
    obtain ⟨n,h⟩ := ht
    exact_mod_cast (show 5 ≤ (fiber k).card by omega)
  linarith

lemma few_active (hf : (X.activeSet W).card ≤ 2) (ho : X.Down k)
    (hn : (X.outs k).Nonempty) (ht : Odd (fiber k).card) :
    X.pay k (base k - 5 + (2 * ((X.outs k).card : ℝ) + 2)) := by
  rcases eq_empty_or_nonempty (X.activeSet W) with h|⟨p,hp⟩
  · exact X.no_active W h ho hn ht
  obtain ⟨a,hpa,hs⟩ : ∃ a, p ≠ a ∧ X.activeSet W ⊆ {p,a} := by
    by_cases he : ∃ a ∈ X.activeSet W, p ≠ a
    · obtain ⟨a,ha,hpa⟩ := he
      have heq : {p,a} = X.activeSet W := eq_of_subset_of_card_le
        (insert_subset hp (singleton_subset_iff.mpr ha)) (by rwa [card_pair hpa])
      exact ⟨_,hpa,heq.ge⟩
    push Not at he
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card (s := {p}) (t := univ)
      (by rw [card_singleton,card_univ,Fintype.card_fin];have := W.large;omega)
    exact ⟨a,Ne.symm (mt mem_singleton.mpr ha),fun i hi => mem_insert.mpr (.inl (he _ hi).symm)⟩
  apply X.gate_pay W ho hn hpa ((X.active_mem _ _).mp hp) _ (W.odd_short hpa ht)
  intro v hv hvp hva ha
  obtain ⟨i,hi,rfl⟩ := X.physical_site W hv ha
  rcases mem_insert.mp (hs hi) with rfl|h
  · contradiction
  exact hva (congrArg _ (mem_singleton.mp h))

end Gap.Ear.Wiring
