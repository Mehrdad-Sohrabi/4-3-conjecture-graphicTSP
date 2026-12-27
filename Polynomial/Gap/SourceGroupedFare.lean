import Gap.SourceGrouped
import Gap.SourceMixedRing

/-! A used pair at the quotient attaches both exits at one physical
site. Each is charged only its ordinary marginal. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {t : V}

def outLabels (k : C.Piece) := univ.filter (fun d : ↥X.labels => Sum.inr d ∈ X.outs k)

lemma in_outLabels (d : ↥X.labels) : d ∈ X.outLabels k ↔ Sum.inr d ∈ X.outs k := by
  simp [outLabels]

lemma outLabels_subset (k : C.Piece) : X.outLabels k ⊆ inc X.firstEnd X.lastEnd k :=
  fun _ hd => (X.step_inc _).mpr (.inl ((X.outgoing_iff k).mp ((X.in_outLabels _).mp hd)))

lemma outLabels_count (k : C.Piece) : (X.outLabels k).card = (X.outs k).card := by
  apply card_bij (fun d _ => Sum.inr d)
  · exact fun _ hd => (X.in_outLabels _).mp hd
  · exact fun _ _ _ _ h => Sum.inr.inj h
  intro e he
  obtain ⟨d,rfl,_⟩ := X.face_exit he
  exact ⟨d,(X.in_outLabels _).mpr he,rfl⟩

lemma outLabels_safe (h : X.Through k) : Safe X.firstEnd X.lastEnd k (picked (X.outLabels k)) := by
  obtain ⟨e,d,he,hd,hp⟩ := h
  have hn : part C.packing (X.start d) ≠ k := fun hh => X.unequal d (hh.trans hd.symm)
  have he' := (X.outgoing_iff k).mpr he
  obtain ⟨u,hu,_,ht⟩ := X.face_exit he'
  cases Sum.inr.inj hu
  have hd' : Touch X.firstEnd X.lastEnd k d (part C.packing (X.start d)) := by
    have := X.part_step d
    unfold Touch
    grind
  exact ⟨e,d,_,_,decide_eq_true ((X.in_outLabels _).mpr he'),
    decide_eq_false (fun h => hn ((X.outgoing_iff k).mp ((X.in_outLabels _).mp h))),ht,hd',hp⟩

lemma fare_held (hd : X.Down k) (ho : (X.outs k).card = 2)
    (h : Mobile X.firstEnd X.lastEnd k
      (Assessed X.firstEnd X.lastEnd (Held (inside k) (X.face k) (X.outLabels k)))) :
    X.ReadyFare k ∅ (base k) := by
  apply Mobile.map h
  rintro I f w B _ hl ⟨hm,he⟩
  apply X.fare_body hd hl hm (fun _ => false)
  · intro i _
    obtain ⟨d,h₁,h₂⟩ := he i
    exact ⟨d,(X.in_outLabels _).mp h₁,.inr h₂⟩
  simp only [price,Bool.false_eq_true,ite_false,sum_const,ho,nsmul_eq_mul,baseline,
    Fintype.card_coe,base]
  norm_num
  linarith

lemma Prepared.together {X : Wiring C.packing G} (h : X.Prepared k)
    (hd : X.Down k) (hp : X.Together k t) (hu : X.Through k) (ht : t ∈ fiber k) :
    X.ReadyFare k ∅ (base k) := by
  let p : ↥(fiber k) := ⟨t,ht⟩
  obtain ⟨H,hh,hg,c,hn,hc,he⟩ := h
  obtain ⟨e,h₁⟩ := card_pos.mp (show 0 < (X.outs k).card by rw [hp.1];decide)
  have hne : c ≠ p := fun h => hn (mem_image.mpr ⟨_,h₁,(hp.2 _ h₁).trans (congrArg Subtype.val h.symm)⟩)
  have hs : Subcubic C.packing := C.subcubic
  obtain ⟨E,f,A,B,g,hm⟩ := reduced_plan hg (Shore.down (hs.part _) hh) hh hc hne
  have h₀ (d) (hd : d ∈ X.outLabels k) : Exit (X.face k) p d := by
    have he := (X.in_outLabels _).mp hd
    obtain ⟨u,hu,hx,_⟩ := X.face_exit he
    cases Sum.inr.inj hu
    exact ⟨hx.incident,hx.site.trans (Subtype.ext (hp.2 _ he))⟩
  apply X.fare_held hd hp.1
  exact @Source.Plan.held C.Piece ↥(fiber k) ↥X.labels E _ _ _ f _ _
    (inside k) p c A B g (X.face k) (X.outLabels k) hm he h₀
    ((X.outLabels_count k).trans hp.1) (X.outLabels_safe hu)

end Gap.Ear.Wiring
