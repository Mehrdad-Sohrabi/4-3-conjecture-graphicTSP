import Gap.EarMember

/-! # Site tests on the expanded physical graph -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Missing Contraction Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] {M G : SimpleGraph V}
  (X : Wiring M G) {k : Member M} {i j v : V}

lemma apart (hv : part M v = k) (hi : part M i ≠ k) (hj : part M j ≠ k)
    (h : Outside (startF (Ear.host M G) X.labels) (stopF (Ear.host M G) X.labels)
      k (part M i) (part M j)) : Outside X.a X.b v i j := by
  intro S hs
  have eq {x y : V} (he : part M x = part M y) (hx : part M x ≠ k) : x ∈ S ↔ y ∈ S := by
    have hh := Contraction.same.mp he
    clear he
    rw [SimpleGraph.reachable_iff_reflTransGen] at hh
    induction hh with
    | refl => rfl
    | @tail y z ht he ih =>
      have hy : part M y ≠ k := fun h => hx ((Contraction.same.mpr
        (by rw [SimpleGraph.reachable_iff_reflTransGen]; exact ht)).trans h)
      have hy' : y ≠ v := by rintro rfl; exact hy hv
      have hz : z ≠ v := by rintro rfl; exact hy ((internal.mp he).2.trans hv)
      obtain ⟨e,hh⟩ := X.kept he
      apply ih.trans
      apply (same_iff hh _).mp
      apply hs <;> simp only [Ends.joins] at hh <;> grind
  let T := S.image (part M)
  have mem (x : V) (hx : part M x ≠ k) : part M x ∈ T ↔ x ∈ S := by
    refine ⟨fun hh => ?_,mem_image_of_mem _⟩
    obtain ⟨u,hu,he⟩ := mem_image.mp hh
    exact (eq he.symm hx).mpr hu
  rw [← mem i hi,← mem j hj]
  apply h
  intro e h₁ h₂
  change part M e.val.val.1 ≠ k at h₁
  change part M e.val.val.2 ≠ k at h₂
  change part M e.val.val.1 ∈ T ↔ part M e.val.val.2 ∈ T
  rw [mem _ h₁,mem _ h₂]
  have he := X.original e
  have hn₁ : e.val.val.1 ≠ v := fun h => h₁ ((congrArg _ h).trans hv)
  have hn₂ : e.val.val.2 ≠ v := fun h => h₂ ((congrArg _ h).trans hv)
  apply (same_iff he _).mp
  refine hs (.inr e) ?_ ?_ <;> simp only [Ends.joins] at he <;> grind

lemma lift_touch (W : Wheel G k) (e : ↥X.labels) {u : Member M}
    (he : Touch (startF (Ear.host M G) X.labels) (stopF (Ear.host M G) X.labels) k e u) :
    u ≠ k ∧ ∃ i, part M i = u ∧ Touch X.a X.b (W.point (W.port e.val)) (.inr e) i := by
  have hn : part M e.val.val.1 ≠ part M e.val.val.2 := e.val.property.2.1
  have h := X.original e
  simp only [Touch,startF,stopF,Ear.host,left,right] at he
  simp only [Ends.joins] at h
  rcases he with ⟨ha,hb⟩|⟨hb,ha⟩
  · refine ⟨by grind,_,hb,?_⟩
    simp only [Touch,Wheel.port,ite_eq_left ha,W.point_pos ha]
    tauto
  refine ⟨by grind,_,ha,?_⟩
  have hx : part M e.val.val.1 ≠ k := by grind
  simp only [Touch,Wheel.port,ite_eq_right hx,W.point_pos hb]
  tauto

lemma port_start (W : Wheel G k) (e : ↥X.labels) (he : part M (X.start e) = k) :
    W.point (W.port e.val) = X.start e := by
  have h := X.original e
  have hh : X.start e = e.val.val.1 ∨ X.start e = e.val.val.2 := h.imp And.left And.left
  have hn := e.val.property.2.1
  rcases hh with hh|hh <;> rw [hh] at he ⊢
  · simp only [Wheel.port,ite_eq_left he,W.point_pos he]
  have hx : part M e.val.val.1 ≠ k := by grind
  simp only [Wheel.port,ite_eq_right hx,W.point_pos he]

variable [DecidableEq V]

def Active (k : Member M) (x : V) :=
  Safe X.a X.b x (fun e => decide (e ∈ X.insideAt k x))

lemma activate (W : Wheel G k) (hs : Subcubic M) {p : Fin (fiber k).card}
    (h : Effective X.labels W.rim p) : X.Active k (W.point p) := by
  obtain ⟨e,d,u,w,he',hd',he,hd,ho⟩ := h
  obtain ⟨hu,i,hi,hie⟩ := X.lift_touch W e he
  obtain ⟨hw,j,hj,hjd⟩ := X.lift_touch W d hd
  have h₁ : W.port e.val = p := of_decide_eq_true he'
  have h₂ : W.port d.val ≠ p := of_decide_eq_false hd'
  rw [h₁] at hie
  have hp : W.point p ∈ fiber k := (W.atPos p).property
  have hn : W.point (W.port d.val) ≠ W.point p :=
    fun h => h₂ (W.atPos.injective (Subtype.ext h))
  have hn' : ¬Contraction.Plain k := fun hh =>
    hn (hh _ _ (W.owner _) (W.owner _))
  have hh := Contraction.degree (M:=M) (i:=W.point p) (by rwa [W.owner])
  rw [← X.inner_card k _ hp] at hh
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hh)
  obtain ⟨hif,hu',hv'⟩ := mem_filter.mp hf
  have hadj := X.physical f
  have touch : ∃ t ∈ fiber k, t ≠ W.point p ∧ Touch X.a X.b (W.point p) f t := by
    rcases (mem_filter.mp hif).2 with h|h
    · exact ⟨_,hv',h ▸ hadj.ne.symm,.inl ⟨h,rfl⟩⟩
    exact ⟨_,hu',h ▸ hadj.ne,.inr ⟨h,rfl⟩⟩
  obtain ⟨t,ht,ht',hlt⟩ := touch
  have hf' : Flip X.a X.b X.a X.b (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have hop := hf'.bypass (X.member k hs (le_trans (by decide) W.large))
    _ hp t ht _ (W.atPos (W.port d.val)).property ht' hn
  have hjk : part M j ≠ k := hj.symm ▸ hw
  have hik : part M i ≠ k := hi.symm ▸ hu
  have hsep := X.apart (W.owner p) hik hjk (by rwa [hi,hj])
  have heout : Sum.inr e ∉ X.insideAt k (W.point p) := fun h =>
    X.unequal _ ((mem_fiber.mp (mem_filter.mp h).2.1).trans (mem_fiber.mp (mem_filter.mp h).2.2).symm)
  refine ⟨f,_,t,i,decide_eq_true hf,decide_eq_false heout,hlt,hie,?_⟩
  intro S hS
  refine (hop _ hS).trans (Iff.trans ?_ (hsep _ hS).symm)
  have hjp : j ≠ W.point p := fun eq => hjk ((congrArg _ eq).trans (W.owner _))
  change W.point (W.port d.val) ∈ S ↔ j ∈ S
  rcases hjd with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact ha ▸ hb ▸ hS (.inr d) (ha.symm ▸ hn) (hb.symm ▸ hjp)
  exact ha ▸ hb ▸ (hS (.inr d) (ha.symm ▸ hjp) (hb.symm ▸ hn)).symm

end Gap.Ear.Wiring
