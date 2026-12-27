import Gap.JoinCollectPair
import Gap.JoinCover

/-! # A protected exit is billed exactly for its two old bits -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}
    {p q : ↥(fiber k)} {i j t : ↥X.labels}

lemma three_length (hout : X.outs k = {.inr i,.inr j,.inr t})
    (hne : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (s : Bool)
    {B : X.Wire → Bool} {D : Option ↥X.labels → Bool}
    (he : ∀ d, D (some d) = B (.inr d))
    (hh : ∃ d ∈ ({i,j} : Finset ↥X.labels), B (.inr d) = true)
    (hf : Missing.flag {i,j} (fun d => D (some d)) = D none)
    (M : ↥(fiber k) → ↥(fiber k) → ℕ) :
    length (append X.a X.b (fiber k) (Source.reserve (.inr t) s false) B M) =
      length M + charge true (D none) + charge s (D (some t)) := by
  have hp : charge true (D none) = (charge false (B (.inr i))) + (charge false (B (.inr j))) := by
    rw [← hf,Missing.flag,card_filter,sum_pair hne,he,he]
    simp only [mem_insert,mem_singleton] at hh
    obtain ⟨d,hd,hd'⟩ := hh
    rcases hd with hd|hd <;> rw [hd] at hd' <;> cases h₁ : B (.inr i) <;> cases h₂ : B (.inr j) <;>
      simp [h₁,h₂] at hd' <;> decide
  rw [append_length,show outgoing X.a X.b (fiber k) = _ from hout,
    sum_insert (by simp [hne,hit]),sum_pair (by simpa using hjt),
    reserved_bit,other_bit (by simpa using hit),other_bit (by simpa using hjt),hp,he]
  push_cast
  ring

end Gap.Ear.Wiring
