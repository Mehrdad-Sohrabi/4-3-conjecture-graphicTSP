import Gap.AdaptivePolicyMean

/-! # A two-edge cut in the completed kernel -/
noncomputable section
namespace Gap.Adaptive.Policy
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {S U : Finset ℕ} {b e : J.Edge} {i j : ℕ}

def Proper (J : MGraph) (S : Finset ℕ) :=
  S ⊆ J.verts.toFinset ∧ S.Nonempty ∧ ∃ i ∈ J.verts, i ∉ S

structure Valid (b : J.Edge) : Prop extends Regular J where
  lower : ∀ S, Proper J S → 2 ≤ ((boundary J S).erase b).card

lemma Valid.two (h : Valid b) (hs : Proper J S) : 2 ≤ (boundary J S).card :=
  (h.lower S hs).trans (card_le_card (erase_subset _ _))

lemma Valid.away (h : Valid b) (hs : Proper J S) (he : (boundary J S).card = 2) :
    b ∉ boundary J S := by
  intro hb
  have hh := h.lower S hs
  rw [card_erase_of_mem hb,he] at hh
  omega

lemma cross (he : Joins e i j) :
    e ∈ boundary J S ↔ (i ∈ S ↔ j ∉ S) := by
  rw [Cubic3.cross_mem]
  rcases he with he|he
  · rw [he]
  · rw [he]; dsimp; tauto

lemma inside (he : Joins e i j) :
    e ∈ internalLabels J S ↔ i ∈ S ∧ j ∈ S := by
  rcases he with he|he <;> simp [internalLabels,he,and_comm]

/-- The vertices in U are retained. Its two cut labels e and f leave
from a and d respectively, with opposite endpoints x and y in W. -/
structure Side (J : MGraph) where
  U : Finset ℕ
  W : Finset ℕ
  partition : W = J.verts.toFinset \ U
  sub : U ⊆ J.verts.toFinset
  e : J.Edge
  f : J.Edge
  a : ℕ
  d : ℕ
  x : ℕ
  y : ℕ
  ax : Joins e a x
  dy : Joins f d y
  left : a ∈ U
  right : d ∈ U
  far : x ∈ W
  endpt : y ∈ W
  diff : e ≠ f
  pair : boundary J U = {e,f}

namespace Side
variable (L : Side J)

lemma complement (i) (hi : i ∈ J.verts) : i ∈ L.W ↔ i ∉ L.U := by simp [L.partition,hi]

lemma proper : Proper J L.U :=
  ⟨L.sub,⟨L.a,L.left⟩,L.x,List.mem_toFinset.mp (mem_sdiff.mp (L.partition ▸ L.far)).1,
    (mem_sdiff.mp (L.partition ▸ L.far)).2⟩

def rev (h : J.WF) : Side J where
  U := L.W
  W := L.U
  partition := by rw [L.partition,Finset.sdiff_sdiff_eq_self L.sub]
  sub := by rw [L.partition]; exact sdiff_subset
  e := L.e
  f := L.f
  a := L.x
  d := L.y
  x := L.a
  y := L.d
  ax := Or.symm L.ax
  dy := Or.symm L.dy
  left := L.far
  right := L.endpt
  far := L.left
  endpt := L.right
  diff := L.diff
  pair := by rw [L.partition,boundary_complement h,L.pair]

lemma card : (boundary J L.U).card = 2 := by rw [L.pair,card_pair L.diff]

lemma two (h : Valid b) : 2 ≤ L.U.card := by
  by_contra! hn
  have hp := card_pos.mpr L.proper.2.1
  obtain ⟨v,hv⟩ := card_eq_one.mp (show L.U.card = 1 by omega)
  have hc := L.card
  rw [hv,singleton_star h.wf] at hc
  have hi : v ∈ J.verts := List.mem_toFinset.mp (L.sub (hv.symm ▸ mem_singleton_self _))
  rw [show (star J v).card = 3 from h.cubic _ hi] at hc
  contradiction

lemma distinct (h : Valid b) : L.a ≠ L.d := by
  intro he
  let S := L.U.erase L.a
  have hp : Proper J S := by
    refine ⟨(erase_subset _ _).trans L.sub,card_pos.mp ?_,L.a,
      List.mem_toFinset.mp (L.sub L.left),notMem_erase _ _⟩
    rw [show S = L.U.erase L.a from rfl,card_erase_of_mem L.left]
    have := L.two h
    omega
  have sub : boundary J S ⊆ (star J L.a) \ {L.e,L.f} := by
    intro g hg
    have ha : L.a ∉ S := notMem_erase _ _
    have hx : L.x ∉ S := fun hx => (mem_sdiff.mp (L.partition ▸ L.far)).2 (mem_erase.mp hx).2
    have hy : L.y ∉ S := fun hy => (mem_sdiff.mp (L.partition ▸ L.endpt)).2 (mem_erase.mp hy).2
    have hn : g ∉ ({L.e,L.f} : Finset J.Edge) := by
      rw [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · rw [cross L.ax] at hg
        exact ha (hg.mpr hx)
      rw [cross L.dy,← he] at hg
      exact ha (hg.mpr hy)
    refine mem_sdiff.mpr ⟨?_,hn⟩
    rw [← L.pair,Cubic3.cross_mem] at hn
    rw [mem_star,MGraph.Incident]
    simp only [Cubic3.cross_mem,S,mem_erase] at hg
    grind
  have hsub : ({L.e,L.f} : Finset J.Edge) ⊆ star J L.a := by
    intro g hg
    rw [mem_star]
    rcases mem_insert.mp hg with rfl|hg
    · exact (incident_ends L.ax _).mpr (.inl rfl)
    obtain rfl := mem_singleton.mp hg
    exact (incident_ends L.dy _).mpr (.inl he)
  have hle := (h.two hp).trans (card_le_card sub)
  rw [card_sdiff_of_subset hsub,card_pair L.diff,
    show (star J L.a).card = 3 from h.cubic _ (List.mem_toFinset.mp (L.sub L.left))] at hle
  omega

lemma splits (g : J.Edge) (h : J.WF) :
    g ∈ internalLabels J L.U ∨ g ∈ internalLabels J L.W ∨ g = L.e ∨ g = L.f := by
  have hh : (g = L.e ∨ g = L.f) ↔ ((J.ends g).1 ∈ L.U ↔ (J.ends g).2 ∉ L.U) := by
    rw [← Cubic3.cross_mem,L.pair,mem_insert,mem_singleton]
  simp only [internalLabels,mem_filter,mem_univ,true_and,L.complement _ (h.fst_mem g),
    L.complement _ (h.snd_mem g)]
  tauto

lemma e_out : L.e ∉ internalLabels J L.U :=
  fun hh => (mem_sdiff.mp (L.partition ▸ L.far)).2 (((inside L.ax).mp hh).2)

lemma f_out : L.f ∉ internalLabels J L.U :=
  fun hh => (mem_sdiff.mp (L.partition ▸ L.endpt)).2 (((inside L.dy).mp hh).2)

lemma only {g : J.Edge} (hg : g ∈ internalLabels J L.U) : g ∉ internalLabels J L.W :=
  fun hh => (mem_sdiff.mp (show (J.ends g).1 ∈ J.verts.toFinset \ L.U by
    rw [← L.partition];exact (mem_filter.mp hh).2.1)).2 (mem_filter.mp hg).2.1

end Side

lemma side (h : J.WF) (hs : Proper J U) (hh : (boundary J U).card = 2) :
    ∃ L : Side J, L.U = U := by
  obtain ⟨e,f,hne,hpair⟩ := card_eq_two.mp hh
  obtain ⟨a,ha,x,hx,he⟩ := Cubic3.witness (show e ∈ boundary J U by rw [hpair]; simp)
  obtain ⟨d,hd,y,hy,hf⟩ := Cubic3.witness (show f ∈ boundary J U by rw [hpair]; simp)
  exact ⟨⟨U,_,rfl,hs.1,e,f,a,d,x,y,Or.symm he,Or.symm hf,ha,hd,
    mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hx.vert h),hx.1⟩,
    mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hy.vert h),hy.1⟩,hne,hpair⟩,rfl⟩

end Gap.Adaptive.Policy
