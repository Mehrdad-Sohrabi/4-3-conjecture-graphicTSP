import Gap.SourceAssembly

/-! Two-site rounding at a distinguished ring. The two lower endpoints
both reach the root without using the ring. This supplies the required
exterior route entirely from the other members' rank inequalities. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
    (X : Wiring M G) {r z k : Member M} {v : V} {n : Member M → ℕ}

lemma neighbor_open {u : ℕ} (h : X.Neighbor k ∅ u) : X.Down k ∧ (X.outs k).Nonempty := by
  rcases h with h|⟨_,ho,_,_,w,_,hh⟩
  · refine ⟨h.desc,?_⟩
    obtain ⟨_,_,t,ht,_,_,_,_,_,_,_,_,_,hh⟩ := h.witness
    have hn : Missing.ports X.a X.b (fiber k) t ≠ ∅ := by
      intro hn
      simp [hn] at hh
    obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp hn
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,ha.symm ▸ ht,hb⟩⟩
  exact ⟨ho,ne_empty_iff_nonempty.mp (by intro hz;simp [hz] at hh)⟩

lemma neighbor_path (h : ∀ k, k ≠ z → X.Neighbor k (if k = r then {v} else ∅) (n k))
    (k : Member M) (hk : X.rank k < X.rank z) : X.Away z k r := by
  induction k using WellFounded.induction (measure X.rank).wf with
  | h k ih =>
    by_cases hr : k = r
    · subst k; exact fun _ _ => Iff.rfl
    have hn : k ≠ z := fun h => hk.ne (congrArg X.rank h)
    have hh := h k hn
    rw [ite_eq_right hr] at hh
    obtain ⟨ho,e,he⟩ := X.neighbor_open hh
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    have hl := ho e ha hb
    obtain ⟨d,rfl,hd⟩ := X.outgoing_label k he
    change X.rank (part M (X.stop d)) < X.rank (part M (X.start d)) at hl
    rw [hd] at hl
    have hx := ih _ hl (hl.trans hk)
    apply X.propagate hx (fun h => (hl.trans hk).ne (congrArg X.rank h)) hn d
    rw [← hd]
    exact (X.directed d).symm

variable {C : Cover G} (Y : Wiring C.packing G) {w : V} {k root : C.Piece}
    {i j : Y.Wire} {p q : ↥(fiber k)}

theorem two_site_tour (hk : C.RingMember k) (hn : ¬ C.Exceptional k)
    (hd : ∀ i : ↥(fiber k), C.Corner i.val → (neigh (inside k) i).card = 2 →
       Y.Active k i.val)
    (haway : ∀ S : Finset ↥(fiber k), p ∉ S → q ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2)
    (ho : Y.Down k) (hout : Y.outs k = {i,j}) (hi : Y.a i = p.val) (hj : Y.a j = q.val)
    (hne : p ≠ q) (he : ∃ u, Inner p q u ∧ Y.Active k u.val)
    (hz : k ≠ root) (m : C.Piece → ℕ) (hm : m k = 0)
    (h : ∀ u, u ≠ k → Y.Neighbor u (if u = root then {w} else ∅) (m u)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ u, m u : ℕ) := by
  have lower (e) (he : e ∈ Y.outs k) : Y.Away k (C.owner (Y.b e)) root := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    have hh := ho e ha hb
    unfold level at hh
    rw [mem_fiber.mp ha] at hh
    exact Y.neighbor_path h _ hh
  have hi' := lower i (by rw [hout];simp)
  have hj' := lower j (by rw [hout];simp)
  have hl : Y.Away k (C.owner (Y.b i)) (C.owner (Y.b j)) :=
    fun U hu => (hi' U hu).trans (hj' U hu).symm
  exact Y.shared_tour C.subcubic (Y.shared_two_sites hk hn hd haway ho hout hi hj hne hl he)
    hz m hm h

theorem two_site_round (hk : C.RingMember k) (hn : ¬ C.Exceptional k)
    (hd : ∀ i : ↥(fiber k), C.Corner i.val → (neigh (inside k) i).card = 2 →
       Y.Active k i.val)
    (haway : ∀ S : Finset ↥(fiber k), p ∉ S → q ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2)
    (ho : Y.Down k) (hout : Y.outs k = {i,j}) (hi : Y.a i = p.val) (hj : Y.a j = q.val)
    (hne : p ≠ q) (he : ∃ u, Inner p q u ∧ Y.Active k u.val)
    (hz : k ≠ root) (m : C.Piece → ℕ) (hm : m k = 0)
    (h : ∀ u, u ≠ k → Y.Neighbor u (if u = root then {w} else ∅) (m u))
    (hb : ∑ u, m u ≤ C.defect + 2) {x : V → V → ℝ}
    (hx : (C.defect : ℝ) ≤ 2 * (cost x - Fintype.card V)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x := by
  obtain ⟨t,ht,hh⟩ := Y.two_site_tour hk hn hd haway ho hout hi hj hne he hz m hm h
  have hl : ((∑ u, m u : ℕ) : ℝ) ≤ (C.defect : ℝ) + 2 := by exact_mod_cast hb
  exact ⟨_,ht,by linarith⟩

end Gap.Ear.Wiring
