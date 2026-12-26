import Gap.SourceOffsite
import Gap.SourceGroupedGate

/-! Sharp pricing for a pair of exits at one site. Only degree-two
corners away from that site need be active. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {t : V} {Z : Finset V}

lemma quiet_paired (hr : C.RingMember k) (hex : ¬ C.Exceptional k) (hd : X.Down k)
    (ht : t ∈ fiber k) (hp : X.Together k t) (hu : X.Through k)
    (hm : Narrow X.a X.b (fiber k) Z) (ht' : t ∉ Z)
    (ha : ∀ i ∈ Z, C.Corner i → (X.insideAt k i).card = 2 → X.Active k i)
    (hq : ∀ i ∈ Z, ¬X.Active k i) : X.pay k (base k) := by
  have hk := nonplain_ring _ hr
  have hmem := X.member k C.subcubic (three k hk)
  have hst := sturdy_of_member hmem (three k hk)
  have hn := fun e => (X.physical e).ne
  have hsmall := X.small k C.subcubic
  have hi := hm.inside hst hn hsmall
  obtain ⟨x,y,e,d,hc,hx,hy,hne,dx,dy,heq⟩ := hm.ends hst hn hsmall
  have hlev : ∀ v ∈ fiber k, ∀ w ∈ fiber k, X.level v = X.level w :=
    fun _ hv _ hw => X.level_eq k hv hw
  have hdeg (v : V) (hv : v ∈ Z) : (Missing.inner X.a X.b Z v).card ≤ 3 :=
    (card_le_card (inner_mono X.a X.b hm.sub.1 v)).trans (hsmall v (hm.sub.1 hv))
  have ho (e) (he : X.a e ∈ Z) : X.b e ∈ fiber k := by
    by_contra hh
    exact ht' ((hp.2 e (mem_filter.mpr ⟨mem_univ _,hm.sub.1 he,hh⟩)) ▸ he)
  have he : Missing.ports X.a X.b (fiber k) t = X.outs k := by
    ext e
    refine ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1.symm ▸ ht,
      (mem_filter.mp h).2.2⟩,fun h => mem_filter.mpr ⟨mem_univ _,hp.2 _ h,(mem_filter.mp h).2.2⟩⟩
  have hw (v) (hv : v ∈ fiber k \ Z) (hvt : v ≠ t) :
      (Missing.inner X.a X.b (fiber k) v).card + (Missing.ports X.a X.b (fiber k) v).card ≤ 3 := by
    have hz : Missing.ports X.a X.b (fiber k) v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨_,he,hb⟩ := mem_filter.mp he
      exact hvt (he.symm.trans (hp.2 _ (mem_filter.mpr ⟨mem_univ _,he.symm ▸ (mem_sdiff.mp hv).1,hb⟩)))
    rw [hz,card_empty,add_zero]
    exact hsmall v (mem_sdiff.mp hv).1
  have hz : X.outs k ≠ ∅ := mt card_eq_zero.mpr (by rw [hp.1];decide)
  have hs := X.narrow_strict k hm hr hex x y hne dx dy heq
    (fun v hv hc h₂ => hq v hv (ha v hv hc h₂))
  have h₀ : ∀ v ∈ Z, v ≠ x.val → v ≠ y.val → Accounts.Active X.a X.b Z v →
      (Missing.inner X.a X.b Z v).card = 2 := by
    intro v hv hvx hvy hv'
    unfold Accounts.Active at hv'
    simp_rw [heq _ hv hvx hvy] at hv'
    exact (hq _ hv hv').elim
  simpa only [pay,base,card_empty,Nat.cast_zero,mul_zero,sub_zero] using
    shore_paired (R:=∅) X.physical hd hlev hmem hm.sub.1 hi ht ht' hc ho hw
      (by rw [he];exact ⟨hp.1,X.together_safe hp hu ht⟩)
      (by simp [he,hz]) hdeg hx hy hne dx dy h₀ (fun _ => hs)

lemma closed_paired (hd : X.Down k) (ht : t ∈ fiber k)
    (hp : X.Together k t) (hu : X.Through k)
    (hn : ∀ v ∈ fiber k, v ≠ t → ¬X.Active k v)
    {m : ↥(fiber k) → ↥(fiber k) → ℕ}
    (hm : Tour (inside k) m) (hb : 3 * length m ≤ base k - 4) : X.pay k (base k) := by
  let P (w : V) := if w = t then X.outs k else ∅
  have hl : Legal P X.a X.b := by
    intro w hw
    by_cases he : w = t
    · subst w
      simp only [P,ite_true]
      exact ⟨hp.1,fun e he => mem_filter.mpr ⟨mem_univ _,.inl (hp.2 e he)⟩,X.together_safe hp hu ht⟩
    simp [P,he] at hw
  apply Can.gate
  refine ⟨P,hl,?_⟩
  intro I inst w B hw hh
  let r : X.Wire → Bool := fun _ => false
  refine ⟨fun i => append X.a X.b (fiber k) r (B i) m,?_,?_⟩
  · intro i
    have hx := hh i t ht
    simp only [P,ite_true] at hx
    obtain ⟨e,he,he'⟩ := hx (card_pos.mp (by rw [hp.1];decide))
    refine append_connected X.physical hd (fun _ => ⟨_,he,.inr he'⟩) hm.symm
      (fun _ _ h => hm.supp _ _ (mt (fun h' => X.host h') h)) ?_ hm.conn
    have he (v : V) (hv : v ≠ t) : Even (marks X.a X.b (fiber k) (B i) v) := by
      by_cases h : v ∈ fiber k
      · exact no_split_even (fun e => (X.physical e).ne) (hw.even i) (filter_subset _ _) (hn v h hv)
      have hz : Missing.inner X.a X.b (fiber k) v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        simp only [Missing.inner,inc,mem_filter] at he
        grind
      simp [marks,hz]
    intro j
    apply (hm.even j).add
    by_cases h : j.val = t
    · rw [h]
      have hx := even_total (S:=fiber k) (B:=B i) (fun e => (X.physical e).ne)
      rw [← add_sum_erase _ _ (mem_univ t),Nat.even_add] at hx
      exact hx.mpr (even_sum _ (fun v hv => he v (mem_erase.mp hv).1))
    exact he _ h
  rw [append_price hw (fun _ => m),← sum_mul,hw.prob,one_mul]
  have he : (∑ e ∈ X.outs k, price r e) = 4 := by norm_num [price,r,hp.1]
  rw [he]
  linarith

theorem together_offsite (hr : C.RingMember k) (hex : ¬ C.Exceptional k) (hd : X.Down k)
    (ht : t ∈ fiber k)
    (ha : ∀ i ∈ fiber k, i ≠ t → C.Corner i → (X.insideAt k i).card = 2 → X.Active k i)
    (hp : X.Together k t) (hu : X.Through k) :
    X.Accountable k ∅ (base k) := by
  let p : ↥(fiber k) := ⟨t,ht⟩
  have hk := nonplain_ring _ hr
  rcases X.select_away (p:=p) (q:=p) hk (fun e he => .inl (hp.2 e he)) with h|⟨Z,h,hn,_,ho⟩
  · by_cases hs : ∃ i ∈ fiber k, i ≠ t ∧ X.Active k i
    · have hm := X.prepared_one hk ht hp.2 ha (fun S hp => h S hp hp) hs
      exact .inr (hm.together hd hp hu ht)
    push Not at hs
    have hc (i) (hi : i ∈ fiber k) (hit : i ≠ t) (hc : C.Corner i) :
        (X.insideAt k i).card = 3 := (X.degree_range k hk i hi).resolve_left
      (fun h₂ => hs i hi hit (ha i hi hit hc h₂))
    have hg : Source.RigidAt (inside k) p := by
      intro S ht i hi hd
      have h₂ := X.internal_connected _ hk S i (mem_univ _) hi p (mem_univ _) ht
      exact Nat.lt_of_le_of_ne h₂ (h S ht ht i hi hd).symm
    obtain ⟨m,hm,hl⟩ := X.closed_offsite k hr p hc hg
    exact .inl (X.closed_paired hd ht hp hu hs hm hl)
  have ha' (v) (hv : v ∈ Z) := ha v (h.sub.1 hv) (ne_of_mem_of_not_mem hv hn)
  by_cases hs : ∃ i ∈ Z, X.Active k i
  · exact .inr ((X.prepared_of_narrow h ho ha' hs).together hd hp hu ht)
  push Not at hs
  exact .inl (X.quiet_paired hr hex hd ht hp hu h hn ha' hs)

end Gap.Ear.Wiring
