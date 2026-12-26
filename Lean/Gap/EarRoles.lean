import Gap.EarLedger

/-! # Local obligations at a timed step -/
noncomputable section
namespace Gap.Ear
open Finset Links Labelled Accounts Missing Contraction
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E}
  {K D : Finset V} {q : ↥D} {side : E → Bool}

lemma Course.one_tail (C : Course L K D side q) {v : V} (hv : v ∈ C.used)
    (hne : v ≠ q.val) : ∃! i, C.tail i = v := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  refine ⟨i,rfl,?_⟩
  intro j hj
  apply C.net.unique
  · exact (C.view_tail j).symm.trans ((congrArg _ hj).trans (C.view_tail i))
  change C.start j ≠ some q
  rw [← C.view_tail,hj]
  exact mt view_some.mp hne

lemma Course.two_tails (C : Course L K D side q) :
    ∃ i j : C.Index, i ≠ j ∧ C.edge i = C.a.val ∧ C.edge j = C.b.val ∧
      ∀ l, C.tail l = q.val ↔ l = i ∨ l = j := by
  obtain ⟨i,hi⟩ := C.net.occurs.1
  obtain ⟨j,hj⟩ := C.net.occurs.2
  refine ⟨i,j,fun h => C.ne (hi.symm.trans ((congrArg _ h).trans hj)),
    congrArg Subtype.val hi,congrArg Subtype.val hj,?_⟩
  intro l
  rw [C.central]
  exact or_congr ⟨fun he => C.net.inj (he.trans hi.symm),fun hl => hl.symm ▸ hi⟩
    ⟨fun he => C.net.inj (he.trans hj.symm),fun hl => hl.symm ▸ hj⟩

namespace Wiring
variable [Fintype V] {M G : SimpleGraph V}
  (X : Wiring M G) {k : Member M} {K A U D : Finset (Member M)} {q : ↥D}
  {side : Edge M G → Bool} {B : Finset (Edge M G)}
  {W : Rims (Ear.host M G)}

abbrev Down (k : Member M) := Descends X.a X.b (fiber k) X.level

def PairAt (W : Rims (Ear.host M G)) (k : Member M) (e d : ↥X.labels) :=
  let P := W k
  let p := P.port e.val
  let a := P.port d.val
  p ≠ a ∧ Effective X.labels P p ∧ Effective X.labels P a ∧
    (Circle.Close p a ∨ P.chord p a ∨ ∃ t, t ≠ p ∧ t ≠ a ∧ Effective X.labels P t)

def OnlyOut (k : Member M) := ∀ e, X.b e ∈ fiber k → X.a e ∈ fiber k

structure RulesOn (W : Rims (Ear.host M G)) (S : Finset (Member M)) : Prop where
  arm : ∀ k ∈ S, X.Down k → (X.outs k).card = 1 → X.pay k (base k)
  center : ∀ k ∈ S, ∀ e d, X.Down k → X.outs k = {.inr e,.inr d} →
    X.PairAt W k e d → X.pay k (base k)
  late : ∀ k ∈ S, Three (W k) → X.Down k → (X.outs k).card = 2 → X.pay k (base k + 1)
  early : ∀ k ∈ S, Three (W k) → X.Down k → (X.outs k).card = 1 → X.pay k (base k - 1)
  spokes : ∀ k ∈ S, Three (W k) → X.Down k → X.OnlyOut k → (X.outs k).card = 3 →
    (∃ p a c, p ≠ a ∧ p ≠ c ∧ a ≠ c ∧ Effective X.labels (W k) p ∧
      Effective X.labels (W k) a ∧ Effective X.labels (W k) c) → X.pay k (base k)

abbrev Rules (W : Rims (Ear.host M G)) := X.RulesOn W univ

lemma classify (C : Course (Ear.host M G) K D side q)
    (hc : X.Control C.used C.labels) (hd : ∀ i, X.rank (C.head i) < X.rank (C.tail i)) :
    (∀ x ∈ C.used, X.Down x) ∧
    (∀ x ∈ C.used, x ≠ q.val → (X.outs x).card = 1) ∧
    (X.outs q.val).card = 2 ∧
    ∃ e d : ↥X.labels, e.val = C.a.val ∧ d.val = C.b.val ∧ X.outs q.val = {.inr e,.inr d} := by
  obtain ⟨w,hw,_,hm,hd,hl⟩ := X.course_out C hc hd
  obtain ⟨i,j,hij,hi,hj,hh⟩ := C.two_tails
  have heq : X.outs q.val = {w i,w j} := by
    ext e
    rw [hm _ C.center,mem_insert,mem_singleton]
    simp_rw [hh]
    grind
  refine ⟨hd,?_,by rw [heq,card_pair (hw.ne hij)],?_⟩
  · intro x hx hne
    obtain ⟨l,hl,hu⟩ := C.one_tail hx hne
    apply card_eq_one.mpr
    refine ⟨w l,?_⟩
    ext e
    rw [hm _ hx,mem_singleton]
    exact ⟨fun ⟨k,hk,hk'⟩ => hk.symm.trans (congrArg w (hu k hk')),fun he => ⟨l,he.symm,hl⟩⟩
  obtain ⟨e,he,he'⟩ := hl i
  obtain ⟨d,hd,hd'⟩ := hl j
  exact ⟨e,d,he'.trans hi,hd'.trans hj,by rw [heq,he,hd]⟩

lemma triple {k : Member M} (hc : X.Control {k} B)
    (ht : ∀ i ∈ ({k} : Finset (Member M)), ∀ j ∉ A, X.rank j < X.rank i)
    (hk : Private (Separation.graph (Ear.host M G)) Aᶜ {k})
    (hf : Spokes (Ear.host M G) k (W k) B) : X.Down k ∧ (X.outs k).card = 3 := by
  have hdown (d : ↥X.labels) (hd : d.val ∈ B) :
      part M (X.start d) = k ∧ X.level (X.stop d) < X.level (X.start d) := by
    obtain ⟨v,hv⟩ : ∃ v, (Ear.host M G).joins d.val k v := by
      rcases hf.2.2 _ hd with h|h
      · exact ⟨_,.inl ⟨h,rfl⟩⟩
      exact ⟨_,.inr ⟨rfl,h⟩⟩
    have hn : k ≠ v := by
      have h : (Ear.host M G).a d.val ≠ (Ear.host M G).b d.val := Contraction.loopless _
      unfold Ends.joins at hv
      grind
    have hv' := ht k (mem_singleton_self _) v (mem_compl.mp ((hk.closed k
      (mem_singleton_self _) v ⟨hn,_,hv⟩).resolve_right (by simpa using hn.symm)))
    have h := X.external d.property hv hv'
    exact ⟨h.1,by unfold level; rw [h.1,h.2];exact hv'⟩
  constructor
  · intro e ha hb
    obtain ⟨d,rfl,h⟩ := X.outgoing_label k (e:=e) (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
    exact (hdown d (hc.2 d (mem_singleton.mpr h))).2
  rw [← hf.1]
  symm
  apply card_bij (fun e he => Sum.inr (⟨e,hc.1 he⟩ : ↥X.labels))
  · intro e he
    exact (X.outgoing_iff _).mpr (hdown _ he).1
  · intro e he d hd h
    exact congrArg Subtype.val (Sum.inr.inj h)
  intro e he
  obtain ⟨d,rfl,h⟩ := X.outgoing_label _ he
  exact ⟨d.val,hc.2 d (mem_singleton.mpr h),rfl⟩

lemma only_out {k : Member M}
    (ht : ∀ i ∈ ({k} : Finset (Member M)), ∀ j ∉ A, X.rank j < X.rank i)
    (hk : Private (Separation.graph (Ear.host M G)) Aᶜ {k}) : X.OnlyOut k := by
  intro e he
  cases e with
  | inl d => exact mem_fiber.mpr ((internal.mp d.property.1).2.trans (mem_fiber.mp he))
  | inr d =>
    have hb : part M (X.stop d) = k := mem_fiber.mp he
    have hn : part M (X.start d) ≠ k := fun h => X.unequal d (h.trans hb.symm)
    have hj := (X.directed d).symm
    rw [hb] at hj
    have hm := mem_compl.mp ((hk.closed _ (mem_singleton_self _) _ ⟨hn.symm,d.val,hj⟩).resolve_right
      (mt mem_singleton.mp hn))
    have hl := X.lower d
    unfold level at hl
    rw [hb] at hl
    exact (hl.not_gt (ht k (mem_singleton_self _) _ hm)).elim

lemma ranked_paid {S : Finset (Member M)} (h : X.RulesOn W S) (hS : U ⊆ S) (hr : Ranked W X.labels K side X.rank U B)
    (hc : X.Control U B) (ht : ∀ i ∈ U, ∀ j ∉ A, X.rank j < X.rank i)
    (hk : Private (Separation.graph (Ear.host M G)) Aᶜ K) : X.Paid U := by
  cases hr with
  | @one D q C hs hd =>
    obtain ⟨hdown,h₁,_,e,d,he,hd,hout⟩ := X.classify C hc hd
    apply X.paid_of
    intro k hm
    by_cases hn : k = q.val
    · subst k
      apply h.center _ (hS hm) e d (hdown _ hm) hout
      unfold PairAt
      rw [he,hd]
      exact hs
    exact h.arm _ (hS hm) (hdown _ hm) (h₁ _ hm hn)
  | @two D q C i hq hi hu hn hh hd =>
    obtain ⟨hdown,h₁,h₂,_⟩ := X.classify C hc hd
    refine X.paid_join (U:={q.val,C.head i}) (X.paid_twin hn.symm
      (h.late _ (hS C.center) hq (hdown _ C.center) h₂) (h.early _ (hS hu) hh (hdown _ hu) (h₁ _ hu hn))) ?_
      (insert_subset C.center (singleton_subset_iff.mpr hu))
    apply X.paid_of
    intro k hm
    obtain ⟨hm,hne⟩ := mem_sdiff.mp hm
    exact h.arm _ (hS hm) (hdown _ hm) (h₁ _ hm fun he => hne (mem_insert.mpr (.inl he)))
  | @three k B he hh hf ha =>
    subst K
    obtain ⟨hdown,h₃⟩ := X.triple hc ht hk hf
    apply X.paid_of
    intro x hx
    rw [mem_singleton.mp hx]
    apply h.spokes _ (hS (mem_singleton_self _)) hh hdown (X.only_out ht hk) h₃
    obtain ⟨p,a,c,hp,hc,hn,he⟩ := card_eq_three.mp hf.2.1
    exact ⟨p,a,c,hp,hc,hn,ha _ (by rw [he];simp),ha _ (by rw [he];simp),ha _ (by rw [he];simp)⟩

end Wiring
end Gap.Ear
