import Gap.MissingAccount
import Gap.SeparationApplications

/-! # Charging an ordered piece

A sole exit is reserved. At an ordinary pair the stem forces a used
exit. At a designated source of degree two we can reserve one of the
two edges regardless of the parity bit on the other. The third edge
of a cubic source is free in addition to its saturated pair.
-/

namespace Gap.Missing
open Finset Labelled Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : SimpleGraph V} {a b : E → V} {S R H : Finset V}

def PairAt (a b : E → V) (v : V) (T : Finset E) : Prop :=
  T.card = 2 ∧ T ⊆ exits a v ∧ Safe a b v (fun e => decide (e ∈ T))

/-- The only cases that need splitting are ordinary pairs and triples. -/
def Ready (a b : E → V) (S R H : Finset V) : Prop :=
  ∀ v ∈ S, (v ∈ R ↔ exits a v = ∅) ∧
    ((exits a v).card ≤ 2 + (if v ∈ H then 1 else 0)) ∧
    (1 + (if v ∈ H then 1 else 0) < (exits a v).card → ∃ T, PairAt a b v T)

omit [Fintype V] in
private theorem local_choice (h : Ready a b S R H) (v : V) :
    ∃ P Q : Finset E, (P.Nonempty → PairAt a b v P) ∧
      (v ∈ S → v ∉ R → Q.Nonempty ∧ Q ⊆ exits a v ∨ P.Nonempty ∧ P ⊆ exits a v) ∧
      (v ∈ S → (exits a v).card + Q.card ≤
        2 - (if v ∈ R then 2 else 0) + (if v ∈ H then 1 else 0)) := by
  by_cases hv : v ∈ S
  · obtain ⟨hr,hw,hp⟩ := h v hv
    by_cases hroot : v ∈ R
    · exact ⟨∅,∅,by simp,by simp [hroot],by simp [hr.mp hroot]⟩
    by_cases hwide : 1 + (if v ∈ H then 1 else 0) < (exits a v).card
    · obtain ⟨T,ht⟩ := hp hwide
      refine ⟨T,∅,fun _ => ht,fun _ _ =>
        .inr ⟨card_pos.mp (by rw [ht.1]; decide),ht.2.1⟩,?_⟩
      intro _; simpa [hroot] using hw
    · obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp (mt hr.mpr hroot)
      refine ⟨∅,{e},by simp,fun _ _ => .inl ⟨singleton_nonempty _,singleton_subset_iff.mpr he⟩,?_⟩
      intro _
      rw [card_singleton,ite_eq_right hroot]
      omega
  · exact ⟨∅,∅,by simp,by simp [hv],by simp [hv]⟩

omit [Fintype V] in
theorem prepare (h : Ready a b S R H) (hR : R ⊆ S) (hH : H ⊆ S)
    (paid : E → Bool) (ha : ∀ e, a e ∈ S → paid e = false → G.Adj (a e) (b e))
    (rank : V → ℕ) (hd : ∀ e, a e ∈ S → b e ∈ S → rank (b e) < rank (a e)) :
    ∃ (P : V → Finset E) (A : Schedule G a b P S R H), Legal P a b ∧ A.paid = paid := by
  choose P Q hp hu hw using local_choice h
  let res (e : E) := decide (e ∈ Q (a e))
  refine ⟨P,⟨rank,res,paid,hR,hH,ha,hd,?_,?_⟩,?_,rfl⟩
  · intro v hv hr
    rcases hu v hv hr with ⟨⟨e,he⟩,hs⟩|hh
    · exact .inl ⟨e,hs he,by simp [res,(mem_filter.mp (hs he)).2,he]⟩
    exact .inr hh
  · intro v hv
    apply le_trans _ (hw v hv)
    apply Nat.add_le_add_left
    apply card_le_card
    intro e he
    obtain ⟨he,hr⟩ := mem_filter.mp he
    simpa [res,(mem_filter.mp he).2] using hr
  · intro v hv
    obtain ⟨hc,hs,hf⟩ := hp v hv
    exact ⟨hc,fun e he => mem_filter.mpr ⟨mem_univ _,.inl (mem_filter.mp (hs he)).2⟩,hf⟩

/-- The labels incident at v whose endpoints both lie in the piece. -/
def inner (a b : E → V) (S : Finset V) (v : V) : Finset E :=
  (inc a b v).filter fun e => a e ∈ S ∧ b e ∈ S

/-- The outside test need only use the rest of the physical piece. -/
def Bypass (a b : E → V) (S : Finset V) :=
  ∀ v ∈ S, ∀ i ∈ S, ∀ j ∈ S, i ≠ v → j ≠ v → Outside a b v i j

omit [Fintype V] in
theorem internal_pair (hl : ∀ e, a e ≠ b e) (hb : Bypass a b S)
    {v : V} (hv : v ∈ S) {T : Finset E} (ht : T.card = 2)
    (hs : T ⊆ exits a v) (hi : T ⊂ inner a b S v) : PairAt a b v T := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨d,hd,hd'⟩ := exists_of_ssubset hi
  have ha : a e = v := (mem_filter.mp (hs he)).2
  have he' := (mem_filter.mp (hi.1 he)).2.2
  have hn : b e ≠ v := ha ▸ (hl e).symm
  obtain ⟨hdi,has,hbs⟩ := mem_filter.mp hd
  have hj : ∃ j ∈ S, j ≠ v ∧ Touch a b v d j := by
    rcases (mem_filter.mp hdi).2 with h|h
    · exact ⟨_,hbs,h ▸ (hl d).symm,.inl ⟨h,rfl⟩⟩
    · exact ⟨_,has,h ▸ (hl d),.inr ⟨h,rfl⟩⟩
  obtain ⟨j,hj,hjv,hjt⟩ := hj
  exact ⟨ht,hs,e,d,b e,j,decide_eq_true he,decide_eq_false hd',
    .inl ⟨ha,rfl⟩,hjt,hb _ hv _ he' _ hj hn hjv⟩

/-- Apart from a chosen source and the sink, every vertex has an
internal predecessor. The sink may be the root or have one exterior
reservation. Other exterior incidences are unrestricted. -/
structure Bipolar (a b : E → V) (S : Finset V) (s t : V) : Prop where
  source : s ∈ S
  sink : t ∈ S
  loopless : ∀ e, a e ≠ b e
  reroute : Bypass a b S
  degree : ∀ v ∈ S, (inner a b S v).card ≤ 3
  last : (exits a t).card ≤ 1
  inside : ∀ v ∈ S, v ≠ t → exits a v ⊆ inner a b S v
  next : ∀ v ∈ S, v ≠ t → (exits a v).Nonempty
  prev : ∀ v ∈ S, v ≠ t → v ≠ s → ∃ e ∈ inner a b S v, b e = v

def rootSet (a : E → V) (t : V) := if exits a t = ∅ then ({t} : Finset V) else ∅

variable {s t : V}

omit [Fintype V] in
theorem Bipolar.ready (h : Bipolar a b S s t) : Ready a b S (rootSet a t) {s} := by
  intro v hv
  by_cases hvt : v = t
  · subst v
    refine ⟨by by_cases hx : exits a t = ∅ <;> simp [rootSet,hx],?_,?_⟩ <;>
      have := h.last <;> omega
  have hn := (h.next v hv hvt).ne_empty
  have hu := h.inside v hv hvt
  have hl := (card_le_card hu).trans (h.degree v hv)
  refine ⟨by simp [rootSet,hn]; split <;> simp [hvt],?_⟩
  by_cases hs : v = s
  · rw [ite_eq_left (mem_singleton.mpr hs)]
    refine ⟨hl,?_⟩
    intro hwide
    obtain ⟨T,hsub,ht⟩ := exists_subset_card_eq (s := exits a v) (n := 2) (by omega)
    have hi : T ⊂ inner a b S v := by
      exact ⟨hsub.trans hu,fun hk => by have := card_le_card (hu.trans hk); omega⟩
    exact ⟨T,internal_pair h.loopless h.reroute hv ht hsub hi⟩
  obtain ⟨e,he,he'⟩ := h.prev v hv hvt hs
  have hi : exits a v ⊂ inner a b S v := by
    refine ⟨hu,fun hk => h.loopless e ?_⟩
    exact (mem_filter.mp (hk he)).2.trans he'.symm
  have h1 := card_lt_card hi
  have h2 := h.degree v hv
  rw [ite_eq_right (show v ∉ ({s} : Finset V) by simpa)]
  exact ⟨by omega,fun hwide =>
    ⟨_,internal_pair h.loopless h.reroute hv (by omega) Subset.rfl hi⟩⟩

end
end Gap.Missing
