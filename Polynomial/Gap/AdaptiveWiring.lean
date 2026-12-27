import Gap.AdaptiveStrict
import Gap.EarSingle
import Gap.EarThrough
import Gap.SourceAccountRules

/-! # A gate price at two labelled physical exits -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G M : SimpleGraph V}
    (X : Wiring M G) {k : Member M}
    {i j : X.Wire} {p q : ↥(fiber k)}

/-- A route joining the far ends of two exits certifies a safe gate
at the first site. -/
lemma linked_active (hs : Subcubic M) (hi : i ∈ X.outs k) (hj : j ∈ X.outs k)
    (hp : X.a i = p.val) (hq : X.a j = q.val) (hne : p ≠ q)
    (hl : X.Away k (part M (X.b i)) (part M (X.b j))) : X.Active k p.val := by
  have hnp : ¬ Contraction.Plain k := fun h =>
    hne (Subtype.ext (h _ _ (mem_fiber.mp p.property) (mem_fiber.mp q.property)))
  have hd := Contraction.degree (M:=M) (i:=p.val) (by rwa [mem_fiber.mp p.property])
  rw [← X.inner_card k _ p.property] at hd
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hd)
  obtain ⟨hif,hu,hv⟩ := mem_filter.mp hf
  have hh : ∃ t ∈ fiber k, t ≠ p.val ∧ Touch X.a X.b p.val f t := by
    rcases (mem_filter.mp hif).2 with h|h
    · exact ⟨_,hv,h ▸ (X.physical f).ne.symm,.inl ⟨h,rfl⟩⟩
    exact ⟨_,hu,h ▸ (X.physical f).ne,.inr ⟨h,rfl⟩⟩
  obtain ⟨t,ht,ht',hlt⟩ := hh
  have hn : q.val ≠ p.val := Subtype.val_injective.ne hne.symm
  have hf' : Flip X.a X.b X.a X.b (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have hop := hf'.bypass (X.member k hs (three k hnp)) _ p.property t ht _ q.property ht' hn
  have hi' := (mem_filter.mp hi).2.2
  have hj' := (mem_filter.mp hj).2.2
  have hsep := X.apart (mem_fiber.mp p.property) (mt mem_fiber.mpr hi') (mt mem_fiber.mpr hj') hl
  have heout : i ∉ X.insideAt k p.val := fun h => hi' (mem_filter.mp h).2.2
  refine ⟨f,_,t,_,decide_eq_true hf,decide_eq_false heout,hlt,.inl ⟨hp,rfl⟩,?_⟩
  intro S hS
  have hh := hS j (hq.symm ▸ hn) (ne_of_mem_of_not_mem p.property hj').symm
  rw [hq] at hh
  exact (hop _ hS).trans (hh.trans (hsep _ hS).symm)

/-- The first exit is the reservation. This construction also works
when the other exit has an arbitrary number of incoming neighbours. -/
lemma strict_pay (ho : X.Down k) (hout : X.outs k = {i,j})
    (hi : X.a i = p.val) (hj : X.a j = q.val) (hne : p ≠ q)
    (hp : X.Active k p.val)
    (ha : ∀ v, Inner p q v → ¬ X.Active k v.val)
    (hr : Strict (inside k) p q) : X.pay k (base k) := by
  obtain ⟨m,n,hm,hn,hprice⟩ := hr
  let r (e : X.Wire) := decide (e = i)
  have he : i ∈ X.outs k := by rw [hout];simp
  have heq : i ≠ j := fun h => hne (Subtype.ext (hi.symm.trans ((congrArg X.a h).trans hj)))
  have his : ∀ v ∈ fiber k, v ≠ p.val → v ≠ q.val → ¬ X.Active k v := by
    intro v hv h₁ h₂
    exact ha ⟨v,hv⟩ ⟨fun h => h₁ (congrArg Subtype.val h),fun h => h₂ (congrArg Subtype.val h)⟩
  apply (Accounts.terminal (r:=r) X.physical ho ⟨i,he,by simp [r]⟩
    (K:=inside k) (fun _ _ h => X.host h) hne hp his hm hn).mono
  change length m + 2 * length n + ∑ e ∈ X.outs k, price r e ≤ _
  rw [hout,sum_pair heq]
  rw [Fintype.card_coe] at hprice
  norm_num [price,r,heq.symm,base]
  linarith

variable {C : Cover G} (Y : Wiring C.packing G) {u : C.Piece}
  {e d : Y.Wire} {s t : ↥(fiber u)}

lemma cubic_outside (hd : ∀ i : ↥(fiber u), C.Corner i.val → (neigh (inside u) i).card = 2 →
       Y.Active u i.val) (hne : s ≠ t) (ha : ∀ i, Inner s t i → ¬ Y.Active u i.val)
    (i : ↥(fiber u)) (hi : C.Corner i.val) (his : i ≠ s) (hit : i ≠ t) :
    (neigh (inside u) i).card = 3 := by
  have hnp : ¬ Contraction.Plain u := fun h =>
    hne (Subtype.ext (h _ _ (mem_fiber.mp s.property) (mem_fiber.mp t.property)))
  have hl := Contraction.degree (M:=C.packing) (i:=i.val) (by rwa [mem_fiber.mp i.property])
  rw [← member_degree u i] at hl
  have hs : Subcubic C.packing := C.subcubic
  have hu : (neigh (inside u) i).card ≤ 3 := hs.part _ _
  have h₂ : (neigh (inside u) i).card ≠ 2 := fun he => ha i ⟨his,hit⟩ (hd i hi he)
  omega

theorem pay_two_sites (hk : C.RingMember u) (hn : ¬ C.Exceptional u)
    (hcorn : ∀ i : ↥(fiber u), C.Corner i.val → i ≠ s → i ≠ t → (neigh (inside u) i).card = 3)
    (haway : ∀ S : Finset ↥(fiber u), s ∉ S → t ∉ S →
      ∀ i ∈ S, (neigh (inside u) i).card = 3 → Shore.d (inside u) S ≠ 2)
    (ho : Y.Down u) (hout : Y.outs u = {e,d}) (hi : Y.a e = s.val) (hj : Y.a d = t.val)
    (hne : s ≠ t) (hl : Y.Away u (C.owner (Y.b e)) (C.owner (Y.b d)))
    (ha : ∀ i, Inner s t i → ¬ Y.Active u i.val) :
    Y.pay u (base u) := by
  have hp := Y.linked_active C.subcubic (by rw [hout];simp) (by rw [hout];simp) hi hj hne hl
  exact Y.strict_pay ho hout hi hj hne hp ha (Adaptive.Member.automatic hk hn hne hcorn haway)

/-- The strict gate and the effective-source rule cover the two branches
at a ring whose exits are linked and have distinct physical sites. -/
theorem shared_two_complete (hk : C.RingMember u) (hn : ¬ C.Exceptional u)
    (hd : ∀ i : ↥(fiber u), C.Corner i.val → (neigh (inside u) i).card = 2 →
       Y.Active u i.val)
    (haway : ∀ S : Finset ↥(fiber u), s ∉ S → t ∉ S →
      ∀ i ∈ S, (neigh (inside u) i).card = 3 → Shore.d (inside u) S ≠ 2)
    (ho : Y.Down u) (hout : Y.outs u = {e,d}) (hi : Y.a e = s.val) (hj : Y.a d = t.val)
    (hne : s ≠ t) (hl : Y.Away u (C.owner (Y.b e)) (C.owner (Y.b d))) :
    Shared G Y.a Y.b (fiber u) Y.level (base u) := by
  by_cases he : ∃ v, Inner s t v ∧ Y.Active u v.val
  · exact Y.shared_two_sites hk hn hd haway ho hout hi hj hne hl he
  push Not at he
  exact Shared.of_gate (fun i => (Y.physical i).ne) Y.expanded
    (Y.pay_two_sites hk hn (Y.cubic_outside hd hne he) haway ho hout hi hj hne hl he)

end Gap.Ear.Wiring
