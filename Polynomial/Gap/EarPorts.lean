import Gap.EarBranch
import Gap.EarPrivate

/-! # Main and private ports

Two distinct physical sites are needed across every cut attaching at
one member. We apply this to the complement of the fibre of the
collapse and to each component inside it.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K D H U : Finset V} {f : V → V} {side : E → Bool}

/-- All edges leaving S go to a single member q. -/
def Attached (L : Ends V E) (q : V) (S : Finset V) : Prop :=
  S.Nonempty ∧ q ∉ S ∧ ∀ i ∈ S, ∀ j ∉ S, (graph L).Adj i j → j = q

structure Rim (L : Ends V E) (q : V) where
  n : ℕ
  large : 4 ≤ n
  port : E → Fin n
  chord : Fin n → Fin n → Prop

structure Adequate {q : V} (R : Rim L q) : Prop where
  two : ∀ S, Attached L q S →
    ∃ a b, boundary L S a ∧ boundary L S b ∧ R.port a ≠ R.port b
  rescue : ∀ p a, p ≠ a → ¬Circle.Close p a → R.chord p a ∨
    ∃ e, (L.a e = q ∨ L.b e = q) ∧ R.port e ≠ p ∧ R.port e ≠ a

omit [DecidableEq V] in
lemma Attached.contact {q : V} {e : E} (h : Attached L q H) (he : boundary L H e) :
    ∃ i ∈ H, L.joins e i q := by
  obtain ⟨i,hi,j,hj,he⟩ := he
  obtain rfl := h.2.2 i hi j hj ⟨ne_of_mem_of_not_mem hi hj,e,he⟩
  exact ⟨_,hi,he⟩

def hanging (L : Ends V E) (K D : Finset V) (q : V) (H : Finset V) : Prop :=
  H ⊆ K \ D ∧ Private (graph L) {q} H ∧ H.Nonempty

lemma hanging.attached {q : V} (h : hanging L K D q H) : Attached L q H :=
  ⟨h.2.2,fun hh => h.2.1.outside _ hh (mem_singleton_self _),
    fun _ hi _ hj he => mem_singleton.mp ((h.2.1.closed _ hi _ he).resolve_right hj)⟩

variable [Fintype V]

lemma hanging.survives {q : V} (h : hanging L K D q H) (hu : U ⊆ D) (hq : q ∈ U) :
    Private (graph L) (K \ U)ᶜ H := by
  refine h.2.1.enlarge (singleton_subset_iff.mpr (by simp [hq])) (disjoint_left.mpr ?_)
  intro x hx hh
  obtain ⟨hk,hd⟩ := mem_sdiff.mp (h.1 hx)
  exact mem_compl.mp hh (mem_sdiff.mpr ⟨hk,mt (fun hh => hu hh) hd⟩)

/-- The component containing a noncore vertex attaches only at its image. -/
lemma Collapse.private_fibre (h : Collapse L K D f) {x : V} (hx : x ∈ K) (hd : x ∉ D) :
    ∃ H, x ∈ H ∧ hanging L K D (f x) H := by
  obtain ⟨H,hxH,hH⟩ := component (A := (K \ D)ᶜ) (x := x) (by simp [hx,hd]) (graph L)
  have hsub : H ⊆ K \ D := fun i hi => not_not.mp (mt mem_compl.mpr (hH.outside i hi))
  have edge (i j) (hi : i ∈ H) (he : (graph L).Adj i j) : j ∈ K ∧ f i = f j := by
    obtain ⟨hi',hid⟩ := mem_sdiff.mp (hsub hi)
    have hj : j ∈ K := Classical.byContradiction fun hh => hid (h.exterior _ hi' _ hh he)
    exact ⟨hj,Classical.byContradiction fun hh => hid (h.common _ hi' _ hj he hh)⟩
  have same (i) (hi : i ∈ H) : f i = f x := by
    by_contra hn
    obtain ⟨u,hu,hu',v,_,hv',he⟩ := hH.conn (univ.filter fun j => f j = f x)
      ⟨x,hxH,by simp⟩ ⟨i,hi,by simp [hn]⟩
    exact hv' (mem_filter.mpr ⟨mem_univ _,(edge _ _ hu he).2.symm.trans (mem_filter.mp hu').2⟩)
  refine ⟨H,hxH,hsub,⟨?_,?_,hH.conn⟩,⟨x,hxH⟩⟩
  · intro i hi hh
    exact (mem_sdiff.mp (hsub hi)).2 ((mem_singleton.mp hh).symm ▸ h.onto x hx)
  intro i hi j he
  rcases hH.closed _ hi _ he with ho|hj
  · obtain ⟨hjk,hh⟩ := edge _ _ hi he
    have hjd : j ∈ D := Classical.byContradiction fun hn => mem_compl.mp ho (mem_sdiff.mpr ⟨hjk,hn⟩)
    exact .inl (mem_singleton.mpr ((h.fixes _ hjd).symm.trans (hh.symm.trans (same _ hi))))
  exact .inr hj

variable [Fintype E]
abbrev site {q : ↥D} (R : Rim L q.val) (e : Live L K D) := R.port e.val

def mainSites (K D : Finset V) (q : ↥D) (R : Rim L q.val) :=
  (inc (core L K D).a (core L K D).b (some q)).image (site R)

omit [Fintype V] in
lemma mem_main {q : ↥D} (R : Rim L q.val) (e : Live L K D)
    (hi : (core L K D).a e = some q ∨ (core L K D).b e = some q) :
    R.port e.val ∈ mainSites K D q R :=
  mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

lemma Collapse.two (h : Collapse L K D f) (hr : Request L K side) (q : ↥D) (R : Rim L q.val) (hR : Adequate R) :
    2 ≤ (mainSites K D q R).card := by
  let S := univ.filter fun u => u ∉ K ∨ f u ≠ q.val
  have hs (i) : i ∈ S ↔ i ∉ K ∨ f i ≠ q.val := by simp [S]
  have ha (i j) (hi : i ∈ S) (hj : j ∉ S) (he : (graph L).Adj i j) :
      j = q.val ∧ (i ∈ D ∨ i ∉ K) := by
    rw [hs] at hi hj
    push Not at hj
    rcases hi with ho|hn
    · exact ⟨(h.fixes _ (h.exterior _ hj.1 _ ho he.symm)).symm.trans hj.2,.inr ho⟩
    by_cases hik : i ∈ K
    · have hn' : f i ≠ f j := by rwa [hj.2]
      exact ⟨(h.fixes _ (h.common _ hj.1 _ hik he.symm hn'.symm)).symm.trans hj.2,
        .inl (h.common _ hik _ hj.1 he hn')⟩
    exact ⟨(h.fixes _ (h.exterior _ hj.1 _ hik he.symm)).symm.trans hj.2,.inr hik⟩
  have hd : Attached L q.val S := by
    obtain ⟨_,⟨_,_,i,hi,_⟩,_⟩ := hr false
    exact ⟨⟨i,(hs i).mpr (.inl hi)⟩,by simp [hs,h.sub q.property,h.fixes _ q.property],
      fun _ hi _ hj he => (ha _ _ hi hj he).1⟩
  have hm (e) (he : boundary L S e) : R.port e ∈ mainSites K D q R := by
    obtain ⟨i,hi,j,hj,he⟩ := he
    obtain ⟨rfl,hi'⟩ := ha _ _ hi hj ⟨ne_of_mem_of_not_mem hi hj,e,he⟩
    obtain ⟨d,rfl,hh⟩ := to_core he.symm q.property (h.sub q.property) hi'
    exact mem_main R d (by unfold Ends.joins at hh;tauto)
  obtain ⟨a,b,ha,hb,hn⟩ := hR.two S hd
  exact one_lt_card.mpr ⟨_,hm _ ha,_,hm _ hb,hn⟩

end Gap.Ear
