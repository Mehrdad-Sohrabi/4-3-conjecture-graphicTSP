import Gap.SeparationApplications
import Gap.CirclePorts

/-! # Choosing the central turn in Section 7

A connected graph of port pairs lifts to a connected graph of incidence
pairs even when several labels use one port. The first ear can be forced
to use a close pair, to avoid one prescribed pair, or to use an edge
joining two nonroot members.
-/

namespace Gap.Separation
open Links Labelled Finset

variable {V E P : Type} [DecidableEq P] {L : Ends V E} {q z : V}
variable {S : Finset P} {allow : P → P → Prop}

/-- Cut formulation of connectedness on the specified ports. -/
def PortConnected (S : Finset P) (allow : P → P → Prop) : Prop :=
  ∀ A B : Finset P, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = S →
    ∃ i ∈ A, ∃ j ∈ B, allow i j

/-- A cut of the labels gives a cover of the ports. Refine the cover
to a partition, retaining both sides. -/
private theorem refine_cover (A B : Finset P) (ha : A.Nonempty) (hb : B.Nonempty)
    (he : A ∪ B = S) (hn : 2 ≤ S.card) :
    ∃ U ⊆ A, ∃ W ⊆ B, U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = S := by
  by_cases h : A = S
  · subst A
    obtain ⟨b,hb⟩ := hb
    have hbs : b ∈ S := he ▸ mem_union_right S hb
    refine ⟨S.erase b,erase_subset _ _,{b},singleton_subset_iff.mpr hb,?_,
      singleton_nonempty _,?_,?_⟩
    · exact card_pos.mp (by rw [card_erase_of_mem hbs]; omega)
    · simp
    · rw [union_comm,singleton_union,insert_erase hbs]
  · refine ⟨A,Subset.rfl,B \ A,sdiff_subset,ha,?_,?_,?_⟩
    · by_contra he'
      have hsub : B ⊆ A := by
        intro b hb
        exact by_contra fun hne => he' ⟨b,mem_sdiff.mpr ⟨hb,hne⟩⟩
      exact h ((union_eq_left.mpr hsub).symm.trans he)
    · exact disjoint_sdiff_self_right
    · rw [union_sdiff_self_eq_union,he]

variable [Fintype E] [DecidableEq V]

theorem PortConnected.allowed {port : E → P} (hc : PortConnected S allow)
    (hs : (inc L.a L.b q).image port = S) (hn : 2 ≤ S.card) :
    Allowed L q (fun d k => port d ≠ port k ∧ allow (port d) (port k)) := by
  intro side hside
  let part (b : Bool) := ((inc L.a L.b q).filter (fun d => side d = b)).image port
  have iff (b : Bool) (p : P) : p ∈ part b ↔
      ∃ d, side d = b ∧ (L.a d = q ∨ L.b d = q) ∧ port d = p := by
    simp only [part,inc,mem_image,mem_filter,mem_univ,true_and]
    grind
  have non (b : Bool) : (part b).Nonempty := by
    obtain ⟨d,hd,hi⟩ := hside b
    exact ⟨_,(iff b _).mpr ⟨d,hd,hi,rfl⟩⟩
  have he : part true ∪ part false = S := by
    rw [← hs]
    ext p
    simp only [mem_union,iff,mem_image,inc,mem_filter,mem_univ,true_and]
    constructor
    · rintro (⟨d,_,hi,hp⟩|⟨d,_,hi,hp⟩) <;> exact ⟨d,hi,hp⟩
    · rintro ⟨d,hi,rfl⟩
      cases h : side d
      · exact Or.inr ⟨d,h,hi,rfl⟩
      · exact Or.inl ⟨d,h,hi,rfl⟩
  obtain ⟨A,hA,B,hB,ha,hb,hd,he'⟩ := refine_cover _ _ (non true) (non false) he hn
  obtain ⟨i,hi,j,hj,hij⟩ := hc A B ha hb hd he'
  obtain ⟨d,hd',hdi,rfl⟩ := (iff _ _).mp (hA hi)
  obtain ⟨k,hk',hki,rfl⟩ := (iff _ _).mp (hB hj)
  exact ⟨d,k,hd',hk',hdi,hki,fun e => disjoint_left.mp hd hi (e.symm ▸ hj),hij⟩

omit [Fintype E] [DecidableEq V] in
theorem connected_except_pair (hn : 3 ≤ S.card) {s t : P} (hst : s ≠ t) :
    PortConnected S (fun i j => (s ≠ i ∧ s ≠ j) ∨ (t ≠ i ∧ t ≠ j)) := by
  intro A B ha hb hd he
  obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card (s := {s,t}) (t := S)
    (by have := card_insert_le s ({t} : Finset P); simp at this; omega)
  simp only [mem_insert,mem_singleton] at hp'
  rw [← he] at hp
  rcases mem_union.mp hp with hpa|hpb
  · obtain ⟨j,hj⟩ := hb
    exact ⟨p,hpa,j,hj,by grind⟩
  · obtain ⟨i,hi⟩ := ha
    exact ⟨i,hi,p,hpb,by grind⟩

variable [Fintype V] {side : E → Bool}

/-- The dummy-free path between the two copies of the root has the
prescribed turn at q, witnessed by two of its labels. -/
def EarThrough (L : Ends V E) (z : V) (side : E → Bool) (q : V)
    (port : E → P) (allow : P → P → Prop) : Prop :=
  ∃ A, none ∉ A ∧ Path (split L z side) A (some z) none ∧
    ∃ d k, some d ∈ A ∧ some k ∈ A ∧ d ≠ k ∧
      (L.a d = q ∨ L.b d = q) ∧ (L.a k = q ∨ L.b k = q) ∧
      port d ≠ port k ∧ allow (port d) (port k)

theorem first_ear_ports (h : Nonseparable L) (hp : Proper L z side) (hq : q ≠ z)
    (port : E → P) (hn : 2 ≤ ((inc L.a L.b q).image port).card)
    (hc : PortConnected ((inc L.a L.b q).image port) allow) :
    EarThrough L z side q port allow :=
  first_ear_turn h hp hq (hc.allowed rfl hn)

/-- At three or more ports one of any two distinct external sites can be
left out, allowing it to be used for a private component. -/
theorem first_ear_omit (h : Nonseparable L) (hp : Proper L z side) (hq : q ≠ z)
    (port : E → P) (hn : 3 ≤ ((inc L.a L.b q).image port).card)
    {s t : P} (hst : s ≠ t) :
    EarThrough L z side q port (fun i j => (s ≠ i ∧ s ≠ j) ∨ (t ≠ i ∧ t ≠ j)) :=
  first_ear_ports h hp hq port (by omega) (connected_except_pair hn hst)

/-- A central close turn is available except possibly in the two-port
case or the odd three-port case. -/
theorem first_ear_close {n : ℕ} (h : Nonseparable L) (hp : Proper L z side) (hq : q ≠ z)
    (port : E → Fin n) (hn : 4 ≤ n) (hs : 2 ≤ ((inc L.a L.b q).image port).card) :
    EarThrough L z side q port Circle.Close ∨
      ((inc L.a L.b q).image port).card = 2 ∨
      (((inc L.a L.b q).image port).card = 3 ∧ Odd n) := by
  by_cases hc : PortConnected ((inc L.a L.b q).image port) Circle.Close
  · exact Or.inl (first_ear_ports h hp hq port hs hc)
  unfold PortConnected at hc
  push Not at hc
  obtain ⟨A,B,ha,hb,hd,he,hfar⟩ := hc
  exact Or.inr (he ▸ Circle.disconnected_ports hn A B ha hb hd hfar)

/-- With two or more nonroot members, force a first ear through a
nonroot edge. Its endpoints give consecutive centers. -/
theorem first_ear_two_centers (h : Nonseparable L) (hp : Proper L z side)
    {i j : V} (hi : i ≠ z) (hj : j ≠ z) (hij : i ≠ j) :
    ∃ A, none ∉ A ∧ Path (split L z side) A (some z) none ∧
      ∃ d, some d ∈ A ∧ ∃ v, v ≠ z ∧ i ≠ v ∧ L.joins d i v := by
  obtain ⟨u,hu,v,_,hv,huv,d,hd⟩ := h.noCut z {i} (by simpa using hi.symm)
    (singleton_nonempty _) ⟨j,by simpa using hij.symm,hj⟩
  obtain rfl := mem_singleton.mp hu
  obtain ⟨A,hA,hAd,p⟩ := first_ear h hp d
  exact ⟨A,hA,p,d,hAd,v,hv,huv,hd⟩

end Gap.Separation
