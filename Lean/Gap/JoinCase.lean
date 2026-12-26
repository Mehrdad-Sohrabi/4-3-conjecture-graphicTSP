import Gap.SourceProtected
import Gap.JoinThin
import Gap.AdaptiveTriple

/-! # Final price for a protected pair and an ordinary third exit -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}
    {p q : ↥(fiber k)} {i j t : ↥X.labels}

variable {l m n : X.Wire}
lemma triple_corners (h : X.ForestActive) (h₀ : C.allowance k = 0)
    (hl : X.LinkedExits k)
    (hout : X.outs k = {l,m,n}) (hi : X.a l = p.val) (hj : X.a m = p.val)
    (ht : X.a n = q.val) (hne : p ≠ q) : X.EffectiveCorners k := by
  have hi' : l ∈ X.outs k := by simp [hout]
  have ht' : n ∈ X.outs k := by simp [hout]
  have hp := X.linked_active C.subcubic hi' ht' hi ht hne (hl _ hi' _ ht')
  have hq := X.linked_active C.subcubic ht' hi' ht hi hne.symm (hl _ ht' _ hi')
  intro v hv hc hd
  rcases h.off h₀ v hv hc hd with h|h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    simp only [hout,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · rwa [hi]
    · rwa [hj]
    rwa [ht]
  exact h

theorem triple_price (h : X.ForestActive) (hl : X.LinkedExits k) (hr : C.RingMember k)
    (hd : X.Down k) (hout : X.outs k = {l,m,n}) (hi : X.a l = p.val)
    (hj : X.a m = p.val) (ht : X.a n = q.val)
    (hij : l ≠ m) (hne : p ≠ q) (dp : (neigh (inside k) p).card = 2) :
    X.MixRate k ∅ (base k + 2 * C.allowance k) := by
  have hi' : l ∈ X.outs k := by simp [hout]
  have hj' : m ∈ X.outs k := by simp [hout]
  have ht' : n ∈ X.outs k := by simp [hout]
  have hit : l ≠ n := fun h => hne (Subtype.ext (by rw [← hi,← ht,h]))
  have hjt : m ≠ n := fun h => hne (Subtype.ext (by rw [← hj,← ht,h]))
  obtain ⟨e,rfl,hpe,hte⟩ := X.face_exit hi'
  obtain ⟨d,rfl,hpd,htd⟩ := X.face_exit hj'
  obtain ⟨f,rfl,hqf,htf⟩ := X.face_exit ht'
  have hed : e ≠ d := fun h => hij (congrArg _ h)
  have hef : f ≠ e := fun h => hit (congrArg _ h.symm)
  have hdf : f ≠ d := fun h => hjt (congrArg _ h.symm)
  let T : Finset ↥X.labels := {e,d}
  have hp (g) (hg : g ∈ T) : Exit (X.face k) p g := by
    simp only [T,mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact ⟨hpe.incident,hpe.site.trans (Subtype.ext hi)⟩
    exact ⟨hpd.incident,hpd.site.trans (Subtype.ext hj)⟩
  have hsafe : Safe (X.face k).a (X.face k).b (X.face k).z (picked T) :=
    ⟨e,f,_,_,by simp [T,picked],by simp [T,picked,hef,hdf],hte,htf,hl _ hi' _ ht'⟩

  let K := collected (X.face k) p T hsafe
  have htn : f ∉ T := by simp [T,hef,hdf]
  obtain ⟨hc,he,hf⟩ := group_links (L:=X.face k) (T:=T) hte htf (hl _ hi' _ ht')
    (by simp [T]) htn (hqf.site.trans (Subtype.ext ht)) hsafe p
  by_cases hz : C.allowance k = 0
  case neg =>
    right
    apply ReadyFare.mono (X.triple_paid hd hout hed hef.symm hdf.symm hne dp hsafe hp hc)
    have hh : (1:ℝ) ≤ C.allowance k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    linarith
  rw [hz,Nat.cast_zero,mul_zero,add_zero]
  have hx : ¬ C.Exceptional k := fun h => by have := C.exceptional_allowance h; omega
  have ha := X.triple_corners h hz hl hout hi hj ht hne
  have heq (v) (hv : Inner p q v) : K.Effective v ↔ X.Active k v.val :=
    (collected_iff hv.1 (fun d hd => (hp d hd).site) hsafe).trans
      ⟨X.active_face C.subcubic, X.face_active v.property⟩
  have lift (hh : Estimate (inside k) K p q (some f) none) : X.MixRate k ∅ (base k) :=
    .inr (X.triple_quoted hd hout hi hj ht hed hne dp hsafe hh)
  by_cases hoff : ∃ v, Inner p q v ∧ K.Effective v
  case neg =>
    exact .inr (X.quiet_triple hr hx ha hd hl hout hi hj ht hij hne dp
      (fun v hv hv' => hoff ⟨v,hv,(heq v hv).mpr hv'⟩))
  have hdeg := X.degree_range k (nonplain_ring k hr) q.val q.property
  rw [← X.vertex_measure k Subset.rfl q] at hdeg
  rcases hdeg with dq|dq
  · apply lift
    refine X.thin_estimate hr hx ha hne dq hc he hf heq hoff ?_
    intro b hb
    simp only [hout,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl
    · exact .inl hi
    · exact .inl hj
    exact .inr ht
  rcases X.protected_quote hr hx ha hne dp dq hc he hf heq with hpair|hquote
  · obtain ⟨Z,U,hz',hu',hz,hu,hdis,hpz,hpu,hqz,hqu⟩ := hpair
    exact .inl (.inl (X.triple_disjoint hr hx ha hd hout hi hj ht hne dp hz' hu'
      hz hu hdis hpz hpu hqz hqu))
  exact lift hquote

end Gap.Ear.Wiring
