import Poly.RedRunStageOrder
import Poly.TrimExit

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Gap.Links Gap.Labelled Gap.Circle.Stem Gap.Slots Poly.Weave
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece}
  {p q c x : ↥(fiber k)} {s : Trio}

variable {h : Recorded d C} {hw : Written d C X w}
    {A B : Kept h hw (localDrop (job d C r) w (name d C k) s) → Fin n} {f : Fin n → ℕ}

theorem stage_orient
    (hflip : Flip (fun e => X.a e.val) (fun e => X.b e.val) A B (fiber k))
    (hd : ∀ e, A e ∈ fiber k → B e ∈ fiber k → f (B e) < f (A e))
    (u v : ↥(fiber k)) (he : (subGraph d C k s).Adj u v) (hf : f v.val < f u.val) :
    ∃ e, A e = u.val ∧ B e = v.val := by
  obtain ⟨i,hi,hh⟩ := (sub_live h hw r k s u v).mp he
  let e : Kept h hw (localDrop (job d C r) w (name d C k) s) := ⟨i,hi⟩
  have h' := hflip e
  change (X.a e.val = u.val ∧ X.b e.val = v.val) ∨
    (X.a e.val = v.val ∧ X.b e.val = u.val) at hh
  have h₁ : (A e = u.val ∧ B e = v.val) ∨ (A e = v.val ∧ B e = u.val) := by grind
  refine ⟨e,h₁.resolve_right ?_⟩
  rintro ⟨ha,hb⟩
  have hx := hd e (ha.symm ▸ v.property) (hb.symm ▸ u.property)
  rw [ha,hb] at hx
  exact hf.not_gt hx

theorem stage_mid
    (hf : StageOrder (subGraph d C k s) p q c x (fun i => f i.val))
    (hflip : Flip (fun e => X.a e.val) (fun e => X.b e.val) A B (fiber k))
    (hd : ∀ e, A e ∈ fiber k → B e ∈ fiber k → f (B e) < f (A e)) :
    ((exits A q.val).filter fun e => B e ∈ fiber k).card ≤ 1 := by
  let T := (exits A q.val).filter fun e => B e ∈ fiber k
  have edge (e) (he : e ∈ T) :
      (subGraph d C k s).Adj q ⟨B e,(mem_filter.mp he).2⟩ ∧
      f (B e) < f q.val ∧ X.a e.val ∈ fiber k ∧ X.b e.val ∈ fiber k := by
    have ha := (mem_filter.mp (mem_filter.mp he).1).2
    have hb := (mem_filter.mp he).2
    have h₀ : A e ∈ fiber k := ha.symm ▸ q.property
    have hl := hd e h₀ hb
    have he' := hflip e
    refine ⟨(sub_live h hw r k s _ _).mpr ⟨_,e.property,?_⟩,by rwa [ha] at hl,by grind⟩
    dsimp only
    grind
  apply card_le_one.mpr
  intro e he i hi
  obtain ⟨he',h₁,he₁,he₂⟩ := edge _ he
  obtain ⟨hi',h₂,hi₁,hi₂⟩ := edge _ hi
  have eq : B e = B i := congrArg Subtype.val (hf.middle _ _ he' hi' h₁ h₂)
  apply Subtype.ext
  apply X.unique_inner k he₁ he₂ hi₁ hi₂
  have het := (mem_filter.mp (mem_filter.mp he).1).2
  have hit := (mem_filter.mp (mem_filter.mp hi).1).2
  have := hflip e
  have := hflip i
  grind

end Poly.Layout.Physical.Remote
