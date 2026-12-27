import Gap.SourceShellBudget
import Gap.EarThrough

/-! The physical Section 11 rule with simultaneous exterior requests,
including all numbers of effective sites and all cubic-source cases. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Source.Shell Links
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}
    {i j : X.Wire} {p q : ↥(fiber k)}

theorem along {x y : V} (hx : x ∉ fiber k) (hy : y ∉ fiber k)
    (h : X.Away k (C.owner x) (C.owner y)) : Along X.a X.b (fiber k) x y := by
  intro S hs
  let T := S.image C.owner
  have mem (v : V) (hv : C.owner v ≠ k) : C.owner v ∈ T ↔ v ∈ S := by
    refine ⟨fun hh => ?_,mem_image_of_mem _⟩
    obtain ⟨u,hu,he⟩ := mem_image.mp hh
    have const (r s) (h : (Contraction.core C.packing).Adj r s) :
        (C.owner r ≠ k → r ∈ S) ↔ (C.owner s ≠ k → s ∈ S) := by
      have he : C.owner r = C.owner s := (internal.mp h).2
      rw [he]
      by_cases hn : C.owner s = k
      · simp [hn]
      obtain ⟨d,hd⟩ := X.kept h
      have h₁ : r ∉ fiber k := mt mem_fiber.mp (fun h => hn (he.symm.trans h))
      have h₂ : s ∉ fiber k := mt mem_fiber.mp hn
      have hm : r ∈ S ↔ s ∈ S := by
        apply (same_iff hd (· ∈ S)).mp
        apply hs d <;> unfold Ends.joins at hd <;> grind
      simp [hm]
    exact (Wiring.constant (p:=fun u => C.owner u ≠ k → u ∈ S) const he).mp (fun _ => hu) hv
  rw [← mem x (mt mem_fiber.mpr hx),← mem y (mt mem_fiber.mpr hy)]
  apply h
  intro e h₁ h₂
  change C.owner e.val.val.1 ≠ k at h₁
  change C.owner e.val.val.2 ≠ k at h₂
  change C.owner e.val.val.1 ∈ T ↔ C.owner e.val.val.2 ∈ T
  rw [mem _ h₁,mem _ h₂]
  have he := X.original e
  have hn₁ : e.val.val.1 ∉ fiber k := mt mem_fiber.mp h₁
  have hn₂ : e.val.val.2 ∉ fiber k := mt mem_fiber.mp h₂
  apply (same_iff he (· ∈ S)).mp
  apply hs (.inr e) <;> unfold Ends.joins at he <;> grind

theorem shared_two_sites (hk : C.RingMember k) (hn : ¬ C.Exceptional k)
    (hd : ∀ i : ↥(fiber k), C.Corner i.val → (neigh (inside k) i).card = 2 →
       X.Active k i.val)
    (haway : ∀ S : Finset ↥(fiber k), p ∉ S → q ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2)
    (ho : X.Down k) (hout : X.outs k = {i,j}) (hi : X.a i = p.val) (hj : X.a j = q.val)
    (hne : p ≠ q) (hl : X.Away k (C.owner (X.b i)) (C.owner (X.b j)))
    (he : ∃ v, Inner p q v ∧ X.Active k v.val) :
    Shared G X.a X.b (fiber k) X.level (base k) := by
  have he' : i ∈ X.outs k := by rw [hout];simp
  have hd' : j ∈ X.outs k := by rw [hout];simp
  have heq : i ≠ j := fun h => hne (Subtype.ext (hi.symm.trans ((congrArg X.a h).trans hj)))
  have hnp : ¬ Contraction.Plain k := fun h =>
    hne (Subtype.ext (h _ _ (mem_fiber.mp p.property) (mem_fiber.mp q.property)))
  have h₃ : 3 ≤ Fintype.card ↥(fiber k) := by rw [Fintype.card_coe];exact three k hnp
  have h₂ := member_twoConnected C.subcubic k
  have hs : Subcubic C.packing := C.subcubic
  apply X.shared_of_realizable ho hout hi hj heq he' hd'
  intro P h
  refine section_eleven_full (h₂.connected h₃) (h₂.bridgeless h₃) (hs.part _)
    (ring_pair (C:=C) hnp) ?_ (ring_triangle hk hn) haway hne ?_ ?_ ?_ ?_
  · exact fun v hv hu => h.effective ((X.shell k).effective (hd v (mem_filter.mp hv).2 hu))
  · exact h.linked ((X.shell k).linked he' hd' hi hj
      (X.along (mem_filter.mp he').2.2 (mem_filter.mp hd').2.2 hl))
  · exact h.exit ((X.shell k).exit hd' hj)
  · exact h.exit ((X.shell k).exit he' hi)
  obtain ⟨v,hv,hv'⟩ := he
  exact ⟨v,hv,h.effective ((X.shell k).effective hv')⟩

end Gap.Ear.Wiring
