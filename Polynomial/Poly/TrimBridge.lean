import Poly.TrimUniform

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

variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

theorem detour_bridge (L : ∀ k, Option (X.Pivot k)) (ho : ∀ k, X.LinkedExits k)
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hl : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (hb : Detour h hw D) :
    noBridge (fun e : Kept h hw D => Batch.source L e.val) (fun e => X.b e.val) := by
  intro U e he hf
  by_contra hbad
  obtain ⟨i,hne,hi⟩ := (Batch.valid L).solid U e.val he hf
  by_cases hit : ((encoding h hw).idx i).val ∈ D
  · rw [(Batch.valid L).fixed i (hd i hit)] at hi
    have hu (_ : ((encoding h hw).idx e.val).val ∉ D)
        (ha : X.a e.val ∈ fiber (C.owner (X.a i))) (hb' : X.b e.val ∈ fiber (C.owner (X.a i))) :
        Unified X (C.owner (X.a i)) U := by
      refine uniform_ends L (hl _ hit) (ho _) hd hb ?_
      intro d hh hn
      by_contra hdiff
      refine hbad ⟨⟨d,hh⟩,?_,?_⟩
      · intro h
        have heq : d = e.val := congrArg Subtype.val h
        rw [heq] at hn
        exact hn.elim (fun hx => hx ha) (fun hx => hx hb')
      change Batch.source L d ∈ U ↔ X.b d ∉ U
      tauto
    obtain ⟨j,hj,hn,ha,hb',hc⟩ := hb i hit U hi e.val hu
    apply hbad
    refine ⟨⟨j,hj⟩,fun he => hn (congrArg Subtype.val he),?_⟩
    change Batch.source L j ∈ U ↔ X.b j ∉ U
    rwa [(Batch.valid L).fixed j ((mem_fiber.mp ha).trans (mem_fiber.mp hb').symm)]
  exact hbad ⟨⟨i,hit⟩,fun he => hne (congrArg Subtype.val he),hi⟩

end Poly.Layout.Physical.Remote
