import Poly.TrimLocal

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

section Survive
variable {E : Type} [Fintype E] {a b : E → Fin n} {Z : Finset (Fin n)}
    {live : E → Prop} [DecidablePred live] {mask : E → Bool}
    {i j : Fin n} {e : E}

theorem retained_outside (hv : v ∈ Z)
    (hd : ∀ d, ¬ live d → a d ∈ Z ∧ b d ∈ Z)
    (hb : Missing.Bypass (fun d : Subtype live => a d.val) (fun d => b d.val) Z)
    (hx : Outside a b v i j) :
    Outside (fun d : Subtype live => a d.val) (fun d => b d.val) v i j := by
  intro S hs
  apply hx S
  intro d ha hc
  by_cases h : live d
  · exact hs ⟨d,h⟩ ha hc
  exact hb v hv (a d) (hd d h).1 (b d) (hd d h).2 ha hc S hs

theorem retained_touch (hl : ∀ e, a e ≠ b e) (hv : v ∈ Z)
    (hd : ∀ d, ¬ live d → a d ∈ Z ∧ b d ∈ Z)
    (hb : Missing.Bypass (fun d : Subtype live => a d.val) (fun d => b d.val) Z)
    (hm : ∀ d ∈ Missing.inner a b Z v, ∀ f ∈ Missing.inner a b Z v, mask d = mask f)
    (he : (Missing.inner (fun d : Subtype live => a d.val) (fun d => b d.val) Z v).Nonempty)
    (ht : Touch a b v e i) :
    ∃ f : Subtype live, ∃ u, Touch (fun d : Subtype live => a d.val) (fun d => b d.val) v f u ∧
      mask f.val = mask e ∧ Outside (fun d : Subtype live => a d.val) (fun d => b d.val) v i u := by
  by_cases hy : live e
  · exact ⟨⟨e,hy⟩,i,ht,rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨ha,hb'⟩ := hd e hy
  have hi : i ∈ Z ∧ i ≠ v := by
    have := hl e
    unfold Touch at ht
    grind
  obtain ⟨f,hf⟩ := he
  obtain ⟨hc,hu,hw⟩ := mem_filter.mp hf
  have hf' : f.val ∈ Missing.inner a b Z v := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩,hu,hw⟩
  have hm' := hm f.val hf' e (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht.imp And.left And.left⟩,ha,hb'⟩)
  rcases (mem_filter.mp hc).2 with h|h
  · exact ⟨f,b f.val,.inl ⟨h,rfl⟩,hm',hb _ hv _ hi.1 _ hw hi.2 (fun eq => hl _ (h.trans eq.symm))⟩
  exact ⟨f,a f.val,.inr ⟨h,rfl⟩,hm',hb _ hv _ hi.1 _ hu hi.2 (fun eq => hl _ (eq.trans h.symm))⟩

theorem retained_safe (hl : ∀ e, a e ≠ b e) (hv : v ∈ Z)
    (hd : ∀ d, ¬ live d → a d ∈ Z ∧ b d ∈ Z)
    (hn : Separation.Nonseparable (induced (fun d : Subtype live => a d.val) (fun d => b d.val) Z))
    (hm : ∀ d ∈ Missing.inner a b Z v, ∀ f ∈ Missing.inner a b Z v, mask d = mask f)
    (he : (Missing.inner (fun d : Subtype live => a d.val) (fun d => b d.val) Z v).Nonempty)
    (hs : Safe a b v mask) :
    Safe (fun d : Subtype live => a d.val) (fun d => b d.val) v (fun d => mask d.val) := by
  have hb := Flip.bypass (fun _ => .inl ⟨rfl,rfl⟩) hn
  obtain ⟨e,f,i,j,h₁,h₂,h₃,h₄,h₅⟩ := hs
  obtain ⟨g,u,hu,hg,hi⟩ := retained_touch hl hv hd hb hm he h₃
  obtain ⟨z,y,hy,hz,hj⟩ := retained_touch hl hv hd hb hm he h₄
  exact ⟨g,z,u,y,hg.trans h₁,hz.trans h₂,hu,hy,fun S h =>
    (hi S h).symm.trans ((retained_outside hv hd hb h₅ S h).trans (hj S h))⟩
end Survive

end Poly.Layout.Physical.Remote
