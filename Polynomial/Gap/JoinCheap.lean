import Gap.SourceCold
import Gap.JoinLinked
import Gap.AdaptiveQuietTriple

/-! # A degree-two protected site can itself be the source when an allowance is available -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}
    {p q : ↥(fiber k)} {i j t : ↥X.labels}

theorem triple_paid (hd : X.Down k) (hout : X.outs k = {.inr i,.inr j,.inr t})
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (hne : p ≠ q)
    (dp : (neigh (inside k) p).card = 2)
    (hs : Safe X.firstEnd X.lastEnd k (picked {i,j}))
    (hp : ∀ e ∈ ({i,j} : Finset ↥X.labels), Exit (X.face k) p e)
    (hl : (collected (X.face k) p {i,j} hs).Linked p q) :
    X.ReadyFare k ∅ (base k + 2) := by
  let L := X.face k
  have hsub : ({i,j} : Finset ↥X.labels) ⊆ inc X.firstEnd X.lastEnd k :=
    fun _ hv => (hp _ hv).incident
  have hsc : Subcubic C.packing := C.subcubic
  obtain ⟨E,inst,A,B,g,hm⟩ := reduced_plan (member_twoConnected C.subcubic k)
    (hsc.part _) (le_refl (inside k)) dp hne
  apply Mobile.map (Mobile.group_pair L.loopless hsub (card_pair hij) hs (hm.mobile (hl.active hne)))
  rintro I ki w D _ hw ⟨F,hF,hh,hL,m,h₁,h₂,h₃⟩
  have hv (l) (v : ↥(fiber k)) : Even (deg (m l) v + L.load (D l) v) := by
    have hu := collected_load (L:=L) (p:=p) (fun d hd => (hp d hd).site) hs (C:=F l)
      (hL.even l none) v
    simp_rw [hF] at hu
    rw [Nat.even_add,hu]
    exact Nat.even_add.mp (h₂ l v)
  apply X.fare_body (c:=baseline ↥(fiber k)) hd hw ⟨m,h₁,hv,h₃⟩ (fun _ => false)
  · intro l _
    obtain ⟨e,he,h⟩ := hh l
    exact ⟨e,by simp [hout];simp at he;tauto,.inr h⟩
  unfold baseline base
  rw [Fintype.card_coe,hout]
  simp [price,hij,hit,hjt]
  linarith

end Gap.Ear.Wiring
