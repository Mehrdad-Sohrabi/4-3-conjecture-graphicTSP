import Gap.AdaptiveGate

/-! # Simultaneous two-site pricing at a ring member -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G M : SimpleGraph V}
    (X : Wiring M G) {k : Member M} {p q : ↥(fiber k)}
    {e d : ↥X.labels} {i j : X.Wire}

lemma face_lift {u : Member M} (he : Touch X.firstEnd X.lastEnd k e u) :
    u ≠ k ∧ ∃ w, part M w = u ∧ Touch X.a X.b ((X.face k).site e).val (.inr e) w := by
  have hne : u ≠ k := by
    have hn : X.firstEnd e ≠ X.lastEnd e := Contraction.loopless e.val
    unfold Touch at he
    grind
  have hn : e ∈ inc X.firstEnd X.lastEnd k :=
    mem_filter.mpr ⟨mem_univ _,he.imp And.left And.left⟩
  have hs := X.part_step e
  unfold Touch at he
  refine ⟨hne,?_⟩
  rcases X.face_step e hn with ⟨hh,hm⟩|⟨hh,hm⟩
  · rw [mem_fiber] at hm
    exact ⟨X.stop e,by grind,.inl ⟨hh.symm,rfl⟩⟩
  rw [mem_fiber] at hm
  exact ⟨X.start e,by grind,.inr ⟨hh.symm,rfl⟩⟩

lemma active_face (hs : Subcubic M) (h : (X.face k).Effective p) : X.Active k p.val := by
  obtain ⟨i,j,u,v,hi,hj,he,hd,hl⟩ := h
  obtain ⟨hu,x,hx,ht⟩ := X.face_lift (k:=k) he
  obtain ⟨hv,y,hy,hw⟩ := X.face_lift (k:=k) hd
  rw [hi] at ht
  have hn : ((X.face k).site j).val ≠ p.val := Subtype.val_injective.ne hj
  have hnp : ¬ Contraction.Plain k := fun h =>
    hn (h _ _ (mem_fiber.mp ((X.face k).site j).property) (mem_fiber.mp p.property))
  have hdeg := Contraction.degree (M:=M) (i:=p.val) (by rwa [mem_fiber.mp p.property])
  rw [← X.inner_card k _ p.property] at hdeg
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hdeg)
  obtain ⟨hif,hu',hv'⟩ := mem_filter.mp hf
  have hh : ∃ t ∈ fiber k, t ≠ p.val ∧ Touch X.a X.b p.val f t := by
    rcases (mem_filter.mp hif).2 with h|h
    · exact ⟨_,hv',h ▸ (X.physical f).ne.symm,.inl ⟨h,rfl⟩⟩
    exact ⟨_,hu',h ▸ (X.physical f).ne,.inr ⟨h,rfl⟩⟩
  obtain ⟨t,ht',ht'',hlt⟩ := hh
  have hf' : Flip X.a X.b X.a X.b (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have hop := hf'.bypass (X.member k hs (three k hnp)) _ p.property t ht' _
    ((X.face k).site j).property ht'' hn
  have hi' : part M x ≠ k := hx.symm ▸ hu
  have hj' : part M y ≠ k := hy.symm ▸ hv
  have hsep := X.apart (mem_fiber.mp p.property) hi' hj' (by rw [hx,hy];exact hl)
  have heout : Sum.inr i ∉ X.insideAt k p.val := fun h =>
    X.unequal _ ((mem_fiber.mp (mem_filter.mp h).2.1).trans (mem_fiber.mp (mem_filter.mp h).2.2).symm)
  refine ⟨f,_,t,x,decide_eq_true hf,decide_eq_false heout,hlt,ht,?_⟩
  intro S hS
  refine (hop _ hS).trans (Iff.trans ?_ (hsep _ hS).symm)
  have hjp : y ≠ p.val := fun eq => hj' ((congrArg _ eq).trans (mem_fiber.mp p.property))
  rcases hw with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact ha ▸ hb ▸ hS (.inr j) (ha.symm ▸ hn) (hb.symm ▸ hjp)
  exact ha ▸ hb ▸ (hS (.inr j) (ha.symm ▸ hjp) (hb.symm ▸ hn)).symm

theorem fare_strict (hs : Subcubic M)
    (ho : X.Down k) (h₂ : (X.outs k).card = 2)
    (hne : p ≠ q) (hp : X.Active k p.val)
    (ha : ∀ i, Inner p q i → ¬ X.Active k i.val) (hr : Strict (inside k) p q) :
    X.ReadyFare k ∅ (base k) := by
  obtain ⟨i,j,hij,hout⟩ := card_eq_two.mp h₂
  obtain ⟨e,rfl,_⟩ := X.face_exit (show i ∈ X.outs k by rw [hout];simp)
  apply Mobile.map (Exterior.mobile_strict hne (fun i hi he => ha i hi (X.active_face hs he))
    (X.face_active p.property hp) hr)
  intro I _ w C _ hl hb
  apply X.fare_body ho hl hb (fun f => decide (f = Sum.inr e))
  · exact fun _ _ => ⟨e,by rw [hout];simp,.inl (decide_eq_true rfl)⟩
  rw [hout,sum_pair hij,Fintype.card_coe,base]
  norm_num [price,hij.symm]

variable {C : Cover G} (Y : Wiring C.packing G) {u : C.Piece}
    {r s : Y.Wire} {a b : ↥(fiber u)}

/-- Both the effective-source rule and the strict gate can be registered
alongside other requests at other members of the same wiring. -/
theorem fare_two_complete (hk : C.RingMember u) (hn : ¬ C.Exceptional u)
    (hd : ∀ i : ↥(fiber u), C.Corner i.val → (neigh (inside u) i).card = 2 →
       Y.Active u i.val)
    (haway : ∀ S : Finset ↥(fiber u), a ∉ S → b ∉ S →
      ∀ i ∈ S, (neigh (inside u) i).card = 3 → Shore.d (inside u) S ≠ 2)
    (ho : Y.Down u) (hout : Y.outs u = {r,s}) (hi : Y.a r = a.val) (hj : Y.a s = b.val)
    (hne : a ≠ b) (hl : Y.Away u (C.owner (Y.b r)) (C.owner (Y.b s))) :
    Y.ReadyFare u ∅ (base u) := by
  by_cases he : ∃ v, Inner a b v ∧ Y.Active u v.val
  · exact Y.fare_two_sites hk hn hd haway ho hout hi hj hne hl he
  push Not at he
  have hp := Y.linked_active C.subcubic (by rw [hout];simp) (by rw [hout];simp) hi hj hne hl
  have heq : r ≠ s := fun h => hne (Subtype.ext (hi.symm.trans ((congrArg Y.a h).trans hj)))
  exact Y.fare_strict C.subcubic ho (by rw [hout,card_pair heq]) hne hp he
    (Adaptive.Member.automatic hk hn hne (Y.cubic_outside hd hne he) haway)

end Gap.Ear.Wiring
