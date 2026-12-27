import Gap.JoinPrice

/-! # Reorienting the incidences of one member toward a temporary root -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k r : C.Piece}
open Circle.Stem
variable (X : Wiring C.packing G) (k : C.Piece)


abbrev reset := { X with rank := fun j => if j = k then 0 else 1 }

lemma reset_level (v : V) (hv : v ∈ fiber k) : (X.reset k).level v = 0 := by
  simp only [level,mem_fiber.mp hv,ite_true]

lemma reset_root : (X.reset k).outs k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨d,rfl,ha⟩ := (X.reset k).outgoing_label k he
  have hn := (mem_filter.mp he).2.2
  have hh : part C.packing ((X.reset k).stop d) ≠ k := mt mem_fiber.mpr hn
  have h := (X.reset k).lower d
  rw [level,level,ha] at h
  change (if part C.packing ((X.reset k).stop d) = k then 0 else 1 : ℕ) ≤
    (if k = k then 0 else 1) at h
  simp [hh] at h

lemma reset_swap : Flip X.a X.b (X.reset k).a (X.reset k).b univ := by
  rintro (e|d)
  · exact .inl ⟨rfl,rfl⟩
  simp only [a,b,Sum.elim_inr,start,stop,mem_univ]
  split_ifs <;> simp

lemma reset_inc (v : V) : inc (X.reset k).a (X.reset k).b v = inc X.a X.b v := by
  ext e
  simp only [inc,mem_filter,mem_univ,true_and]
  have := X.reset_swap k e
  grind

lemma reset_inner (v : V) : (X.reset k).insideAt k v = X.insideAt k v := by
  unfold insideAt Missing.inner
  rw [X.reset_inc]
  apply filter_congr
  intro e _
  have := X.reset_swap k e
  grind

lemma reset_active (v : V) (h : X.Active k v) : (X.reset k).Active k v := by
  unfold Active
  rw [X.reset_inner]
  exact (X.reset_swap k).safe h

lemma reset_tail (e : X.Wire) (h : (X.reset k).a e ∈ fiber k) :
    X.a e ∈ fiber k := by
  have hh := (X.reset k).no_exits k (X.reset_root k) e h
  have := X.reset_swap k e
  grind

lemma reset_bill (B : X.Wire → Bool) (v : V) :
    Accounts.bill (X.reset k).a (X.reset k).b (fiber k) B v = marks X.a X.b (fiber k) B v := by
  unfold Accounts.bill
  have he : ((inc (X.reset k).a (X.reset k).b v).filter
      (fun e => (X.reset k).a e ∈ fiber k ∧ B e)) =
      ((X.reset k).insideAt k v).filter fun e => B e := by
    rw [insideAt,Missing.inner,filter_filter]
    exact filter_congr fun e _ => by
      have := (X.reset k).no_exits k (X.reset_root k) e
      tauto
  rw [he,X.reset_inner]
  rfl

end Gap.Ear.Wiring

