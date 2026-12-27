import Gap.CircleStem
import Gap.Round

/-! # Splitting many safe pairs simultaneously

At each physical vertex at most one pair is moved to a new cubic
vertex. A stem joins that copy to the original. A cut separating
one stem can be tested by identifying all the other stems. In the
projection the selected stem contributes twice, preserving parity.
-/

namespace Gap.Missing
open Finset Labelled Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (P : V → Finset E) (a b : E → V)

abbrev Site (P : V → Finset E) := {v : V // (P v).Nonempty}
abbrev Label (P : V → Finset E) := E ⊕ Site P

def pin (v : V) (e : E) := (v,decide (e ∈ P v))
def tail : Label P → V × Bool := Sum.elim (fun e => pin P (a e) e) (fun v => (v.val,true))
def head : Label P → V × Bool := Sum.elim (fun e => pin P (b e) e) (fun v => (v.val,false))

def Legal : Prop := ∀ v, (P v).Nonempty →
  (P v).card = 2 ∧ P v ⊆ inc a b v ∧ Safe a b v (fun e => decide (e ∈ P v))

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem loopless (hl : ∀ e, a e ≠ b e) : ∀ e, tail P a e ≠ head P b e := by
  rintro (e|v)
  · exact fun h => hl _ (congrArg Prod.fst h)
  · simp [tail,head]

/-- Split arbitrary safe incidence bundles, including gates of degree above three. -/
def Bundle : Prop := ∀ v, (P v).Nonempty →
  P v ⊆ inc a b v ∧ Safe a b v (fun e => decide (e ∈ P v))

theorem split_bundles (hl : ∀ e, a e ≠ b e) (h : Bundle P a b) (hb : noBridge a b) :
    noBridge (tail P a) (head P b) := by
  intro S d ha hz
  by_contra! hno
  have same (e) (he : e ≠ d) : tail P a e ∈ S ↔ head P b e ∈ S := by
    have hh := hno e he
    tauto
  let T := univ.filter (fun v => (v,false) ∈ S)
  have mem (v) : v ∈ T ↔ (v,false) ∈ S := by simp [T]
  have agree (v : V) (e : E) (hne : ∀ w : Site P, w.val = v → Sum.inr w ≠ d) :
      pin P v e ∈ S ↔ v ∈ T := by
    rw [mem]
    by_cases he : e ∈ P v
    · let w : Site P := ⟨v,e,he⟩
      simpa [pin,he] using
        (show (v,true) ∈ S ↔ (v,false) ∈ S from same (.inr w) (hne w rfl))
    · simp [pin,he]
  cases d with
  | inl d =>
    have old (v : V) (e : E) : pin P v e ∈ S ↔ v ∈ T := agree _ _ (by simp)
    obtain ⟨e,he,hc⟩ := hb T d ((old _ _).mp ha) (mt (old _ _).mpr hz)
    have hh : pin P (a e) e ∈ S ↔ pin P (b e) e ∈ S := same (.inl e) (by simpa)
    rw [old,old] at hh
    tauto
  | inr d =>
    have old (v : V) (e : E) (hv : v ≠ d.val) :
        pin P v e ∈ S ↔ v ∈ T := agree _ _ (by grind)
    have edges (e : E) : pin P (a e) e ∈ S ↔ pin P (b e) e ∈ S := same (.inl e) (by simp)
    obtain ⟨e,f,i,j,he,hf,ei,fj,hout⟩ := (h d.val d.property).2
    have ht : i ∈ T ↔ j ∈ T := by
      apply hout
      intro g hag hbg
      exact (old _ g hag).symm.trans ((edges g).trans (old _ g hbg))
    have hi : i ∈ T := by
      have hn : i ≠ d.val := by specialize hl e; unfold Touch at ei; grind
      apply (old i e hn).mp
      have hpin : pin P d.val e ∈ S := by simpa [pin,he] using
        (show (d.val,true) ∈ S from ha)
      have hed := edges e
      rcases ei with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> grind
    have hj : j ∉ T := by
      by_cases hn : j = d.val
      · exact hn ▸ mt (mem _).mp hz
      apply mt (old j f hn).mpr
      have hpin : pin P d.val f ∉ S := by simpa [pin,hf] using
        (show (d.val,false) ∉ S from hz)
      have hfd := edges f
      rcases fj with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> grind
    exact hj (ht.mp hi)

theorem bridgeless (hl : ∀ e, a e ≠ b e) (h : Legal P a b) (hb : noBridge a b) :
    noBridge (tail P a) (head P b) :=
  split_bundles P a b hl (fun v hv => (h v hv).2) hb

def Valid (C : Label P → Bool) : Prop :=
  ∀ u, Even ((inc (tail P a) (head P b) u).filter fun e => C e).card ∧
    ((inc (tail P a) (head P b) u).card = 3 →
      ((inc (tail P a) (head P b) u).filter fun e => C e).card = 2)

/-- All stems disappear in pairs when projected to physical vertices. -/
theorem project (hl : ∀ e, a e ≠ b e) (C : Label P → Bool) (hc : Valid P a b C) (v : V) :
    Even ((inc a b v).filter fun e => C (.inl e)).card := by
  let N (u : V × Bool) (e : Label P) := if tail P a e = u ∨ head P b e = u then
    (if C e then 1 else 0 : ℕ) else 0
  have he (u : V × Bool) : Even (∑ e, N u e) := by
    simpa only [N,inc,card_filter,sum_filter] using (hc u).1
  have h := (he (v,false)).add (he (v,true))
  rw [← sum_add_distrib,Fintype.sum_sum_type] at h
  have hs : Even (∑ w : Site P, (N (v,false) (.inr w) + N (v,true) (.inr w))) := by
    apply even_sum
    intro w _
    simp [N,tail,head]
  have ht := (Nat.even_add.mp h).mpr hs
  rw [inc,card_filter,sum_filter]
  convert ht using 1
  apply sum_congr rfl
  intro e _
  specialize hl e
  simp only [N,tail,head,Sum.elim_inl,pin,Prod.mk.injEq]
  split_ifs <;> grind

theorem selected_pair (h : Bundle P a b) (C : Label P → Bool) (hc : Valid P a b C)
    (v : V) (hv : (P v).Nonempty) (hsize : (P v).card = 2) :
    ∃ e ∈ P v, C (.inl e) = true := by
  let w : Site P := ⟨v,hv⟩
  have hcub : inc (tail P a) (head P b) (v,true) =
      insert (.inr w) ((P v).image Sum.inl) := by
    ext d
    cases d with
    | inl e =>
      have hin : e ∈ P v → a e = v ∨ b e = v := fun he => (mem_filter.mp ((h v hv).1 he)).2
      simp [inc,tail,head,pin]
      grind
    | inr u =>
      rw [inc,mem_filter]
      simp [tail,head,w,Subtype.ext_iff]
  have h3 : (inc (tail P a) (head P b) (v,true)).card = 3 := by
    rw [hcub,card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inl_injective,
      hsize]
  have h2 := (hc _).2 h3
  by_contra! hno
  have hsub : (inc (tail P a) (head P b) (v,true)).filter (fun e => C e) ⊆
      {Sum.inr w} := by
    intro d hd
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    rw [hcub] at hd
    rcases mem_insert.mp hd with rfl|hd
    · exact mem_singleton_self _
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    simp [hno e he] at hd'
  have := card_le_card hsub
  rw [h2,card_singleton] at this
  omega

theorem pair_used (h : Legal P a b) (C : Label P → Bool) (hc : Valid P a b C)
    (v : V) (hv : (P v).Nonempty) :
    ∃ e ∈ P v, C (.inl e) = true :=
  selected_pair P a b (fun u hu => (h u hu).2) C hc v hv (h v hv).1

/-- One simultaneous law suffices for all the pieces sharing the graph. -/
theorem joint (hl : ∀ e, a e ≠ b e) (h : Legal P a b) (hb : noBridge a b) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → E → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i v, Even ((inc a b v).filter fun e => B i e).card) ∧
      (∀ i v, (P v).Nonempty → ∃ e ∈ P v, B i e = true) ∧
      ∀ e, (∑ i, if B i e then p i else 0) = 2 / 3 := by
  obtain ⟨I,inst,p,C,hp,hs,hc,hm⟩ := parity _ _ (loopless P a b hl) (bridgeless P a b hl h hb)
  exact ⟨I,inst,p,fun i e => C i (.inl e),hp,hs,
    fun i => project P a b hl _ (hc i),fun i => pair_used P a b h _ (hc i),
    fun e => hm (.inl e)⟩

end
end Gap.Missing
