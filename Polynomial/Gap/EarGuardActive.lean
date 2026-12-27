import Gap.EarGuardHost

/-! # From a site bypass on the quotient to a physical stem -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Missing Contraction Circle.Stem Cover
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}

lemma lift_contact (e : ↥X.labels) {u : C.Piece}
    (he : Touch (startF C.exterior X.labels) (stopF C.exterior X.labels) k e u) :
    u ≠ k ∧ C.owner (C.contact k e.val) = k ∧
      ∃ i, C.owner i = u ∧ Touch X.a X.b (C.contact k e.val) (.inr e) i := by
  have hn : part C.packing e.val.val.1 ≠ part C.packing e.val.val.2 := e.val.property.2.1
  have h := X.original e
  simp only [Touch,startF,stopF,Cover.exterior,Ear.host,left,right] at he
  simp only [Ends.joins] at h
  rcases he with ⟨ha,hb⟩|⟨hb,ha⟩
  · refine ⟨by grind,by rw [contact,ite_eq_left ha];exact ha,_,hb,?_⟩
    simp only [Touch,contact,ite_eq_left ha]
    tauto
  have hx : part C.packing e.val.val.1 ≠ k := by grind
  refine ⟨by grind,by rw [contact,ite_eq_right hx];exact hb,_,ha,?_⟩
  simp only [Touch,contact,ite_eq_right hx]
  tauto

omit [DecidableEq V] in
lemma code_eq {i j : V} (h : code i = code j) : i = j :=
  (Fintype.equivFin V).injective (Fin.ext (congrArg (@Fin.val (2 * Fintype.card V + 4)) h))

lemma active_port (hk : ¬Contraction.Plain k) (v : V) (hv : C.owner v = k)
    (h : Effective X.labels (C.physical k) (code v)) : X.Active k v := by
  obtain ⟨e,d,u,w,he',hd',he,hd,ho⟩ := h
  obtain ⟨hu,_,i,hi,hie⟩ := X.lift_contact e he
  obtain ⟨hw,hdc,j,hj,hjd⟩ := X.lift_contact d hd
  have h₁ : C.contact k e.val = v := code_eq (of_decide_eq_true he')
  have h₂ : C.contact k d.val ≠ v := by
    intro hh
    have h' : (C.physical k).port d.val = Cover.code v := congrArg Cover.code hh
    simp [h'] at hd'
    exact hd' rfl
  rw [h₁] at hie
  have hp := mem_fiber.mpr hv
  have hh := Contraction.degree (M:=C.packing) (i:=v) (by rw [show part C.packing v = k from hv];exact hk)
  rw [← X.inner_card k _ hp] at hh
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hh)
  obtain ⟨hif,hu',hv'⟩ := mem_filter.mp hf
  have hadj := X.physical f
  have touch : ∃ t ∈ fiber k, t ≠ v ∧ Touch X.a X.b v f t := by
    rcases (mem_filter.mp hif).2 with h|h
    · exact ⟨_,hv',h ▸ hadj.ne.symm,.inl ⟨h,rfl⟩⟩
    exact ⟨_,hu',h ▸ hadj.ne,.inr ⟨h,rfl⟩⟩
  obtain ⟨t,ht,ht',hlt⟩ := touch
  have hf' : Flip X.a X.b X.a X.b (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have hop := hf'.bypass (X.member k C.subcubic (three k hk))
    _ hp t ht _ (mem_fiber.mpr hdc) ht' h₂
  have hjk : C.owner j ≠ k := hj.symm ▸ hw
  have hik : C.owner i ≠ k := hi.symm ▸ hu
  have hsep := X.apart hv hik hjk (by
    change Outside _ _ k (C.owner i) (C.owner j);rwa [hi,hj])
  have heout : Sum.inr e ∉ X.insideAt k v := fun h =>
    X.unequal _ ((mem_fiber.mp (mem_filter.mp h).2.1).trans (mem_fiber.mp (mem_filter.mp h).2.2).symm)
  refine ⟨f,_,t,i,decide_eq_true hf,decide_eq_false heout,hlt,hie,?_⟩
  intro S hS
  refine (hop _ hS).trans (Iff.trans ?_ (hsep _ hS).symm)
  have hjp : j ≠ v := fun eq => hjk ((congrArg _ eq).trans hv)
  change C.contact k d.val ∈ S ↔ j ∈ S
  rcases hjd with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact ha ▸ hb ▸ hS (.inr d) (ha.symm ▸ h₂) (hb.symm ▸ hjp)
  exact ha ▸ hb ▸ (hS (.inr d) (ha.symm ▸ hjp) (hb.symm ▸ h₂)).symm

def ForestActive := ∀ k : C.Piece, ∀ v ∈ C.fixedSites k,
  v ∈ (X.outs k).image X.a ∨ X.Active k v

lemma logged_active
    (hh : ∀ k j, (prescribed C.packing).Adj k j → Layer.Recorded C.rail C.mixed X.labels X.rank k j) :
    X.ForestActive := by
  intro k v hv
  obtain ⟨w,hvw,hn⟩ := lower_fixed hv
  obtain ⟨e,_,he,ha,_⟩ := hh _ _ (collapse _ hvw hn)
  have hc := C.rail_contact hvw hn he
  have hmem : C.owner v = k := mem_fiber.mp (mem_filter.mp hv).1
  subst k
  have hp : ¬Contraction.Plain (C.owner v) := fun hh => C.plain_off_ring hh (mem_filter.mp hv).2.1
  have ho : ¬C.Ordinary (C.owner v) := fun hh =>
    no_ring_ordinary hh ⟨v,rfl,(mem_filter.mp hv).2.1⟩
  change Layer.Earned C.mixed X.labels X.rank (C.owner v) e at ha
  have hm : C.mixed (C.owner v) = C.physical (C.owner v) := by
    rw [Cover.mixed,ite_eq_right ho,ite_eq_right hp]
  unfold Layer.Earned at ha
  rw [hm] at ha
  rcases ha with h|⟨d,hd,y,hj,hr,hh⟩
  · right
    apply X.active_port hp v rfl
    change Effective X.labels (C.physical (C.owner v)) (Cover.code (C.contact (C.owner v) e)) at h
    rwa [hc] at h
  left
  have h₁ := (X.external hd hj hr).1
  have h₂ := (X.outgoing_iff _).mpr h₁
  refine mem_image.mpr ⟨_,h₂,?_⟩
  exact (X.contact_eq _ _ h₂).symm.trans ((code_eq hh).trans hc)

end Gap.Ear.Wiring

namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

theorem guarded (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece) :
    ∃ X : Wiring C.packing G, X.outs r = ∅ ∧ X.GoodGroup ({r}ᶜ) ∧ X.ForestActive := by
  obtain ⟨X,h₀,hg,hl⟩ := C.forest_layout hg hn r
  exact ⟨X,h₀,hg,X.logged_active hl⟩

end Gap.Cover
