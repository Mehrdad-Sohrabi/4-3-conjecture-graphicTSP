import Gap.SourceLeafGlue

/-! Parity of the overlap construction. Each of the two uses of p
in the smaller graphs has the same virtual-edge parity correction. -/
noncomputable section
namespace Gap.Source.Leaf
open Finset Slots Blocks Replacement
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c x : V} {Y : Finset V}
    {L : Exterior X V D} {B : D → Bool}

local notation "W" => (insert p Y)
local notation "K" => (part G W)
variable (h : Leaf G p c x Y)
include h

theorem inside_parity {n : ↥W → ↥W → ℕ} {k : ℕ} (hk : k ≤ 2)
    (hn : State K (port p Y) h.tip n k) (i : V) :
    Even (deg (extend n) i + (if i = p then k else 0) + (if i = x then k else 0)) := by
  rw [deg_extend]
  split
  · rename_i hi
    let j : ↥W := ⟨i,hi⟩
    have hp : j = port p Y ↔ i = p := Subtype.ext_iff
    have hx : j = h.tip ↔ i = x := Subtype.ext_iff
    change Even (deg n j + (if i = p then k else 0) + (if i = x then k else 0))
    have hpx := h.different
    unfold State at hn
    rw [Nat.even_iff]
    split at hn
    · have ht := hn.odd j
      rw [Nat.odd_iff] at ht
      split_ifs <;> grind
    have ht := Nat.even_iff.mp (hn.even j)
    split_ifs <;> omega
  rename_i hi
  have hp : i ≠ p := fun he => hi (mem_insert.mpr (.inl he))
  have hx : i ≠ x := fun he => hi (he.symm ▸ mem_insert_of_mem h.after)
  simp [hp,hx]

theorem outside_parity {M : ↥Yᶜ → ↥Yᶜ → ℕ} {k : ℕ}
    (hi : ∀ i ∈ Y, ¬ L.Effective i)
    (hm : Outcome h.outside (L.shrink h.top) B (link M h.top h.start k)) (i : V) :
    Even (deg (extend M) i + (if i = p then k else 0) + (if i = c then k else 0) +
      L.load B i) := by
  rw [deg_extend]
  split
  · rename_i ho
    let j : ↥Yᶜ := ⟨i,ho⟩
    have hp : j = h.top ↔ i = p := Subtype.ext_iff
    have hc : j = h.start ↔ i = c := Subtype.ext_iff
    have hs := Exterior.shrink_parity (L:=L) (B:=B)
      (fun i hi' => hi i (by simpa using hi')) hm.external h.top j
    have ht := hm.parity j
    simp only [link_deg,Nat.even_add,hp,hc,hs] at ht
    rw [Nat.even_add,Nat.even_add,Nat.even_add]
    exact ht
  rename_i ho
  have hy : i ∈ Y := by simpa using ho
  have hp := ne_of_mem_of_not_mem hy h.endpt
  have hc := ne_of_mem_of_not_mem hy h.before
  simpa [hp,hc] using Exterior.even_load (hi _ hy) hm.external

theorem combine {M : ↥Yᶜ → ↥Yᶜ → ℕ} {n : ↥W → ↥W → ℕ} {k : ℕ} (hk : k ≤ 2)
    (hi : ∀ i ∈ Y, ¬ L.Effective i)
    (hm : Outcome h.outside (L.shrink h.top) B (link M h.top h.start k))
    (hz : M h.top h.start = 0) (hn : State K (port p Y) h.tip n k) :
    Outcome G L B (glue M n c x k) := by
  refine ⟨h.physical hm.physical hz hn.physical,?_,hm.external,hm.saturation⟩
  intro i
  have ho := h.outside_parity hi hm i
  have hu := h.inside_parity hk hn i
  rw [degree_glue]
  rw [Nat.even_iff] at ho hu ⊢
  omega

end Gap.Source.Leaf
