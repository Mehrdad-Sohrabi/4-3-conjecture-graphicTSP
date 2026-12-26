import Gap.EarSolid

/-! # Choosing a paid central turn

The two-port case needs only one extra incidence outside the two main
sites. If it is present, its component is private by the collapse and
the side prescription can isolate that site. Otherwise the chord
alternative of the local rim hypothesis applies.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K D H U : Finset V}
  {q : ↥D} {side : E → Bool} {F : Finset E} {f : V → V}

abbrev Requests (V E : Type) := Finset V → E → Bool

def Updates (L : Ends V E) (K : Finset V) (old new : Requests V E) :=
  ∀ H, old H = new H ∨ (H ⊆ K ∧ Request L H (new H))

omit [DecidableEq V] in
lemma no_updates (L : Ends V E) (K : Finset V) (old : Requests V E) :
    Updates L K old old := fun _ => .inl rfl

def Extra (K D : Finset V) (q : ↥D) (R : Rim L q.val) (p a : Fin R.n) (new : Requests V E) :=
  ∃ H, hanging L K D q.val H ∧ Request L H (new H) ∧
    ∃ t, t ≠ p ∧ t ≠ a ∧ ∀ e, new H e = true ↔ R.port e = t

def Single (C : Course L K D side q) (R : Rim L q.val) (new : Requests V E) :=
  let p := R.port C.a.val
  let a := R.port C.b.val
  p ≠ a ∧ (Circle.Close p a ∨ R.chord p a ∨ Extra K D q R p a new)

lemma isolate {R : Rim L q.val} (hR : Adequate R) (hh : hanging L K D q.val H)
    {p a : Fin R.n} (e : E) (he : boundary L H e) (hp : R.port e ≠ p) (ha : R.port e ≠ a)
    (old : Requests V E) :
    ∃ new, Updates L K old new ∧ Extra K D q R p a new := by
  let g (d : E) := decide (R.port d = R.port e)
  let new (S : Finset V) := if S = H then g else old S
  have hnew : new H = g := ite_eq_left rfl
  have hr : Request L H (new H) := by
    rw [hnew]
    rintro (_|_)
    · obtain ⟨u,v,hu,hv,hn⟩ := hR.two H hh.attached
      by_cases he : R.port u = R.port e
      · exact ⟨v,hv,by simp [g,← he,hn.symm]⟩
      exact ⟨u,hu,by simp [g,he]⟩
    exact ⟨e,he,by simp [g]⟩
  refine ⟨new,?_,_,hh,hr,_,hp,ha,by simp [hnew,g]⟩
  intro S
  by_cases hs : S = H
  · subst S
    exact .inr ⟨hh.1.trans sdiff_subset,hr⟩
  exact .inl (ite_eq_right hs).symm

variable [Fintype E]

lemma Course.main (C : Course L K D side q) (R : Rim L q.val) :
    R.port C.a.val ∈ mainSites K D q R ∧ R.port C.b.val ∈ mainSites K D q R := by
  have hh (d : Live L K D) (hd : d = C.a ∨ d = C.b) (ho : ∃ i, C.net.label i = d) :
      R.port d.val ∈ mainSites K D q R := by
    obtain ⟨i,rfl⟩ := ho
    apply mem_main R
    have he := C.net.joins i
    rw [(C.net.central i).mpr hd] at he
    unfold Ends.joins at he
    tauto
  exact ⟨hh _ (.inl rfl) C.net.occurs.1,hh _ (.inr rfl) C.net.occurs.2⟩

variable [Fintype V]

lemma Collapse.hidden (h : Collapse L K D f) (R : Rim L q.val) {e : E}
    (hi : L.a e = q.val ∨ L.b e = q.val) (ho : R.port e ∉ mainSites K D q R) :
    ∃ H, hanging L K D q.val H ∧ boundary L H e := by
  obtain ⟨i,hi⟩ : ∃ i, L.joins e q.val i := by
    rcases hi with ha|hb
    · exact ⟨_,.inl ⟨ha,rfl⟩⟩
    exact ⟨_,.inr ⟨rfl,hb⟩⟩
  have hx : ¬ (i ∈ D ∨ i ∉ K) := by
    intro hh
    obtain ⟨d,rfl,hd⟩ := to_core hi q.property (h.sub q.property) hh
    exact ho (mem_main R d (by unfold Ends.joins at hd; tauto))
  push Not at hx
  have he : f i = q.val := by
    by_contra hn
    exact hx.1 (h.common _ hx.2 _ (h.sub q.property)
      ⟨(ne_of_mem_of_not_mem q.property hx.1).symm,e,hi.symm⟩ (by rwa [h.fixes _ q.property]))
  obtain ⟨H,hi',hh⟩ := h.private_fibre hx.2 hx.1
  rw [he] at hh
  exact ⟨_,hh,i,hi',q.val,hh.attached.2.1,hi.symm⟩

lemma two_turn (h : Collapse L K D f) (R : Rim L q.val) (hR : Adequate R)
    (C : Course L K D side q) (hne : R.port C.a.val ≠ R.port C.b.val)
    (ht : (mainSites K D q R).card = 2) (old : Requests V E) :
    ∃ new, Updates L K old new ∧ Single C R new := by
  by_cases hc : Circle.Close (R.port C.a.val) (R.port C.b.val)
  · exact ⟨old,no_updates _ _ _,hne,.inl hc⟩
  rcases hR.rescue _ _ hne hc with hd|⟨e,he,hp,ha⟩
  · exact ⟨old,no_updates _ _ _,hne,.inr (.inl hd)⟩
  have hm := C.main R
  have heq : {R.port C.a.val,R.port C.b.val} = mainSites K D q R :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,hm.1,hm.2]) (by simp [ht,hne])
  obtain ⟨H,hh,hb⟩ := h.hidden R he (by rw [← heq];simp [hp,ha])
  obtain ⟨new,hu,hex⟩ := isolate hR hh _ hb hp ha old
  exact ⟨_,hu,hne,.inr (.inr hex)⟩

def Lucky (K D : Finset V) (q : ↥D) (R : Rim L q.val) :=
  PortConnected (mainSites K D q R) Circle.Close ∨
    (mainSites K D q R).card = 2 ∨ ∃ H, hanging L K D q.val H

theorem lucky_turn (h : Block L K D f) (hk : Cohesive (graph L) K)
    (hl : ∀ e, L.a e ≠ L.b e) (hr : Request L K side) (R : Rim L q.val) (hR : Adequate R)
    (hc : Lucky K D q R) (old : Requests V E) :
    ∃ C : Course L K D side q, ∃ new, Updates L K old new ∧ Single C R new := by
  have g := h.nonseparable hk hl hr
  have hp := h.proper hr
  have ht := h.two hr q R hR
  have hn : some q ≠ none := by simp
  rcases hc with hc|h2|⟨H,hh⟩
  · obtain ⟨a,b,p,r,hab,hd,hc,ht,⟨N⟩⟩ := ports g hp hn (site R) ht hc
    exact ⟨⟨h.sub,a,b,hab,p,r,ht,N⟩,old,no_updates _ _ _,hd,.inl hc⟩
  · obtain ⟨a,b,p,r,hab,hd,_,ht,⟨N⟩⟩ := first_cases g hp hn (site R) R.large ht
      (s := ⟨0,by have := R.large; omega⟩) (t := ⟨1,by have := R.large; omega⟩) (by simp)
    let C : Course L K D side q := ⟨h.sub,a,b,hab,p,r,ht,N⟩
    exact ⟨C,two_turn h.toCollapse R hR C hd h2 old⟩
  obtain ⟨e,d,he,hd,hne⟩ := hR.two _ hh.attached
  obtain ⟨a,b,p,r,hab,hp,hc,ht,⟨N⟩⟩ := first_cases g hp hn (site R) R.large ht hne
  let C : Course L K D side q := ⟨h.sub,a,b,hab,p,r,ht,N⟩
  refine ⟨C,?_⟩
  rcases hc with hc|h₂|⟨_,_,ho⟩
  · exact ⟨old,no_updates _ _ _,hp,.inl hc⟩
  · exact two_turn h.toCollapse R hR C hp h₂ old
  have hex : ∃ new, Updates L K old new ∧ Extra K D q R (site R a) (site R b) new := by
    rcases ho with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact isolate hR hh _ he h1 h2 old
    exact isolate hR hh _ hd h1 h2 old
  obtain ⟨new,hu,hex⟩ := hex
  exact ⟨new,hu,hp,.inr (.inr hex)⟩

end Gap.Ear
