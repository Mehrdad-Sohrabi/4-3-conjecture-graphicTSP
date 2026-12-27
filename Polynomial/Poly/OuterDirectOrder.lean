import Poly.OuterDirectCopies

/-! # Ordered pieces, allowing internal reorientation and arbitrary incoming labels -/

namespace Poly.Outer.Direct
open Finset Gap Gap.Assembly Gap.Accounts Gap.Missing Gap.Labelled
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : SimpleGraph V} {a b A B : E → V} {S R H : Finset V} {rank : V → ℕ}
  {P : V → Finset E} {c : ℝ}

theorem Rule.flip (hf : Flip a b A B S) (h : Rule G A B S R rank c P) :
    Rule G a b S R rank c P := by
  have hi (v : V) : inc A B v = inc a b v := by
    ext e
    simp only [inc,mem_filter,mem_univ,true_and]
    specialize hf e
    grind
  have hs (e : E) : A e ∈ S ↔ a e ∈ S := by specialize hf e; grind
  intro I inst p C hw he
  have hw' : SiteLaw A B S p C := ⟨hw.pos,hw.prob,fun i v => by rw [hi];exact hw.even _ _,
    fun e hv => hw.marginal e ((hs e).mp hv)⟩
  obtain ⟨M,hM,hp,hh⟩ := h p C hw' he
  refine ⟨M,?_,fun i => (hp i).flip hf,hh⟩
  intro i
  exact ⟨(hM i).symm,(hM i).host,
    fun v => by simpa only [bill,hi,hs] using (hM i).parity v,(hM i).escape⟩

theorem schedule (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    (F : Schedule G a b P S R H)
    (hp : ∀ v ∈ S, (P v).Nonempty → (P v).card = 2) :
    Rule G a b S R rank (4 * (S.card : ℝ) + 2 * H.card - 4 * R.card) P := by
  apply Rule.mono (reserved hg ho F.reserve ?_)
  · calc
      _ = ∑ v ∈ S, ∑ e ∈ exits a v, price F.reserve e := by
        simp only [costOf,exits,sum_filter]
        rw [sum_comm]
        exact sum_congr rfl fun e _ => by simp
      _ ≤ ∑ v ∈ S, (4 - (if v ∈ R then 4 else 0) + (if v ∈ H then 2 else (0 : ℝ))) :=
        sum_le_sum fun v hv => F.local_cost v hv
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,
          filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr F.roots,
          inter_eq_right.mpr F.free]
        simp
        ring
  intro T hs ht hd
  obtain ⟨v,hv,hm⟩ := exists_min_image T F.rank ht
  have hout (e) (he : e ∈ exits a v) : a e ∈ T ∧ b e ∉ T := by
    have hae := (mem_filter.mp he).2
    have hi : a e ∈ T := hae.symm ▸ hv
    refine ⟨hi,fun hh => ?_⟩
    have hl := F.down e (hs hi) (hs hh)
    rw [hae] at hl
    exact hl.not_ge (hm _ hh)
  rcases F.cover v (hs hv) (disjoint_left.mp hd hv) with ⟨e,he,hr⟩|⟨hn,hsub⟩
  · exact .inl ⟨e,(hout e he).1,(hout e he).2,hr⟩
  exact .inr ⟨v,hs hv,hp v (hs hv) hn,fun e he => hout e (hsub he)⟩

variable [DecidableEq E]

def Can (G : SimpleGraph V) (a b : E → V) (S R : Finset V) (rank : V → ℕ) (c : ℝ) :=
  ∃ P : V → Finset E, Legal P a b ∧ Rule G a b S R rank c P

theorem Can.mono {d : ℝ} (h : Can G a b S R rank c) (hle : c ≤ d) :
    Can G a b S R rank d := by
  obtain ⟨P,hp,hm⟩ := h
  exact ⟨P,hp,hm.mono hle⟩

theorem ordered (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b S rank)
    (hf : Flip a b A B S) (h : Ready A B S R H) (hR : R ⊆ S) (hH : H ⊆ S)
    (f : V → ℕ) (hd : ∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e)) :
    Can G a b S R rank (4 * (S.card : ℝ) + 2 * H.card - 4 * R.card) := by
  have hr : Flip A B a b S := by intro e; specialize hf e; grind
  have hi (v : V) : inc A B v = inc a b v := by
    ext e
    simp only [inc,mem_filter,mem_univ,true_and]
    specialize hf e
    grind
  have adj := hf.host hg
  obtain ⟨P,F,hP,_⟩ := prepare h hR hH (fun _ => false)
    (G:=G) (fun e _ _ => adj e) f hd
  refine ⟨P,?_,Rule.flip hf (schedule adj ?_ F (fun v _ hv => (hP v hv).1))⟩
  · intro v hv
    obtain ⟨hx,hy,hz⟩ := hP v hv
    exact ⟨hx,by rwa [← hi],hr.safe hz⟩
  intro e he hb
  specialize hf e
  specialize ho e
  grind

end Poly.Outer.Direct
