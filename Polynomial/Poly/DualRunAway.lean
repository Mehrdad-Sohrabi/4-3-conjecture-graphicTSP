import Poly.PruneBridgeMember
import Poly.TrimSafe
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}
open Gap.Source Gap.Slots Gap.Links Gap.Circle.Stem

theorem unified_exterior (hl : X.LinkedExits k) {e f : X.Wire}
    (he : e ∈ X.outs k) (hf : f ∈ X.outs k) (U : Finset (Fin n))
    (ha : ∀ i, C.owner (X.a i) ≠ k → C.owner (X.b i) ≠ k → (X.a i ∈ U ↔ X.b i ∈ U)) :
    X.b e ∈ U ↔ X.b f ∈ U := by
  let T := U.image C.owner
  have eq (x) (hx : C.owner x ≠ k) : C.owner x ∈ T ↔ x ∈ U := by
    refine ⟨fun hh => ?_,mem_image_of_mem _⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    let p (u : Fin n) := C.owner u ≠ k ∧ u ∈ U
    have hc (u v : Fin n) (huv : (Contraction.core C.packing).Adj u v) : p u ↔ p v := by
      have ht : C.owner u = C.owner v := (internal.mp huv).2
      simp only [p,←ht,and_congr_right_iff]
      intro hne
      obtain ⟨i,hi⟩ := X.kept huv
      change X.a i = u ∧ X.b i = v ∨ X.a i = v ∧ X.b i = u at hi
      have := ha i (by grind) (by grind)
      grind
    exact ((constant (p:=p) hc he.symm).mpr ⟨he ▸ hx,hy⟩).2
  rw [← eq _ (mt mem_fiber.mpr (mem_filter.mp he).2.2),
      ← eq _ (mt mem_fiber.mpr (mem_filter.mp hf).2.2)]
  apply hl e he f hf
  intro z h₁ h₂
  change C.owner z.val.val.1 ≠ k at h₁
  change C.owner z.val.val.2 ≠ k at h₂
  change C.owner z.val.val.1 ∈ T ↔ C.owner z.val.val.2 ∈ T
  rw [eq _ h₁,eq _ h₂]
  have hod := X.original z
  apply (same_iff hod _).mp
  change X.a (.inr z) = z.val.val.1 ∧ X.b (.inr z) = z.val.val.2 ∨ X.a (.inr z) = z.val.val.2 ∧ X.b (.inr z) = z.val.val.1 at hod
  refine ha (.inr z) ?_ ?_ <;> grind

theorem avoid_all {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V}
    {p q z : V} (hr : Region J p q) (P : V → Prop)
    (he : ∀ x y, x ≠ z → y ≠ z → J.Adj x y → (P x ↔ P y))
    (hu : Inner p q z → (P p ↔ P q)) (x y : V) (hx : x ≠ z) (hy : y ≠ z) :
    P x ↔ P y := by
  by_cases hh : Inner p q z
  · exact hr.avoid hh P (hu hh) he x y hx hy
  have hi (v : V) (hv : Inner p q v) : v ≠ z := by rintro rfl; contradiction
  have ho := hr.inside P (fun i j ha hb => he i j (hi _ ha) (hi _ hb))
  obtain ⟨u,h₁,h₂⟩ := hr.left
  obtain ⟨v,h₃,h₄⟩ := hr.right
  have one (i : V) (hn : i ≠ z) : P i ↔ P u := by
    by_cases hp : i = p
    · subst i; exact he _ _ hn (hi _ h₁) h₂
    by_cases hq : i = q
    · subst i; exact (he _ _ hn (hi _ h₃) h₄).trans (ho _ _ h₃ h₁)
    exact ho _ _ ⟨hp,hq⟩ h₁
  exact (one x hx).trans (one y hy).symm

end Poly.Layout.Physical.Remote
