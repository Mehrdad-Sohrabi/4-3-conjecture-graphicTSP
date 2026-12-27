import Poly.TrimDetour

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}

variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ} {U : Finset (Fin n)}

theorem uniform_ends (L : ∀ k, Option (X.Pivot k)) (hk : L k = none) (hx : X.LinkedExits k)
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hb : Detour h hw D)
    (hu : ∀ i, ((encoding h hw).idx i).val ∉ D → (X.a i ∉ fiber k ∨ X.b i ∉ fiber k) →
      (Batch.source L i ∈ U ↔ X.b i ∈ U)) :
    Unified X k U := by
  let T := U.image C.owner
  have eq (x) (hx : C.owner x ≠ k) : C.owner x ∈ T ↔ x ∈ U := by
    refine ⟨fun hh => ?_,mem_image_of_mem _⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    exact (steady hb L (fun e a b => hu e a (.inl b)) he.symm hx).mpr hy
  have he (e) (ha : C.owner (X.a e) ≠ k) (hn : C.owner (X.a e) ≠ C.owner (X.b e)) :
      X.a e ∈ U ↔ X.b e ∈ U :=
    (steady hb L (fun e a b => hu e a (.inl b)) ((Batch.valid L).same e).symm ha).trans
      (hu e (fun h => hn (hd _ h)) (.inl (mt mem_fiber.mp ha)))

  have hf (e) (h₁ : e ∈ X.outs k) : X.a e ∈ U ↔ C.owner (X.b e) ∈ T := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp h₁
    have ht : C.owner (X.b e) ≠ k := mt mem_fiber.mpr hb
    have hh := hu e (fun h => ht ((hd _ h).symm.trans (mem_fiber.mp ha))) (.inr hb)
    rw [Batch.unchanged L hk e h₁] at hh
    exact hh.trans (eq _ ht).symm
  intro e he' i hi
  rw [hf e he',hf i hi]
  apply hx e he' i hi
  intro z h₁ h₂
  change C.owner z.val.val.1 ≠ k at h₁
  change C.owner z.val.val.2 ≠ k at h₂
  change C.owner z.val.val.1 ∈ T ↔ C.owner z.val.val.2 ∈ T
  rw [eq _ h₁,eq _ h₂]
  have hod := X.original z
  have ho : C.owner (X.a (.inr z)) ≠ k := by
    rcases hod with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact fun he => h₁ ((congrArg C.owner ha).symm.trans he)
    exact fun he => h₂ ((congrArg C.owner ha).symm.trans he)
  exact (same_iff hod _).mp (he _ ho (X.unequal z))

end Poly.Layout.Physical.Remote
