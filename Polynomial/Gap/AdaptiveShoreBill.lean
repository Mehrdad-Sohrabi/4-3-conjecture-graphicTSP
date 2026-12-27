import Gap.SourceMixedRing
import Gap.AdaptiveTwoSplit
import Gap.AdaptiveForks

/-! A strict quiet shore pays four per vertex with two outgoing
labels and saves two with one outgoing label. -/

noncomputable section
namespace Gap.Adaptive
open Finset Labelled Missing Assembly Accounts Circle.Stem
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b A D : E → V} {rank g : V → ℕ} {S Z T U : Finset V}
  {s t q u : V}

omit [Fintype V] in
lemma boundary_active {e : E} {x : ↥Z}
    (hg : ∀ e, G.Adj (a e) (b e))
    (hn : Separation.Nonseparable (induced a b S))
    (hz : Z ⊆ S) (he : e ∈ crosses a b S Z) (hx : OuterSite a b Z e x.val)
    (h : (Missing.inner a b Z x.val).Nonempty) :
    Accounts.Active a b Z x.val := by
  obtain ⟨_,he₁,he₂,_⟩ := mem_filter.mp he
  rcases hx with ⟨hx,hz'⟩|⟨hx,hz'⟩
  · rw [← hx] at h ⊢
    exact split_available hg hn hz (hx.symm ▸ x.property) he₂ hz' h
  let A (f : E) := if f = e then b f else a f
  let D (f : E) := if f = e then a f else b f
  have hf : Flip a b A D S := by
    intro f
    by_cases hh : f = e
    · subst f; exact .inr ⟨by simp [A],by simp [D],he₁,he₂⟩
    exact .inl ⟨by simp [A,hh],by simp [D,hh]⟩
  have hn' : Separation.Nonseparable (induced A D S) := by
    exact ⟨fun i he => (hf.host hg i.val).ne (congrArg Subtype.val he),
      by rw [graph_flip hf]; exact hn.connected,by rw [graph_flip hf]; exact hn.noCut⟩
  have h₁ : A e = x.val := by simp [A,hx]
  have h₂ : D e = a e := by simp [D]
  apply (active_flip hf _).mp
  rw [← h₁]
  exact split_available (hf.host hg) hn' hz (h₁.symm ▸ x.property) (h₂.symm ▸ he₁)
    (by rw [h₂];exact hz') (by rw [h₁,inner_flip hf];exact h)
end Gap.Adaptive

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

lemma quiet_bill (hr : C.RingMember k) (hex : ¬ C.Exceptional k) (ha : X.EffectiveCorners k)
    (hm : Narrow X.a X.b (fiber k) Z) (hq : ∀ i ∈ Z, ¬X.Active k i)
    {A D : X.Wire → V} {f : V → ℕ}
    (hf : Flip X.a X.b A D (fiber k)) (ho : Descends A D Z f) (hu : (outgoing A D Z).Nonempty) :
    GateCan G A D Z ∅ f (4 * (Z.card : ℝ) - 4 + 2 * (outgoing A D Z).card) := by
  have hk := nonplain_ring k hr
  have hmem := X.member k C.subcubic (three k hk)
  have hst := sturdy_of_member hmem (three k hk)
  obtain ⟨x,y,e,d,hc,hx,hy,hne,dx,dy,heq⟩ :=
    hm.ends hst (fun e => (X.physical e).ne) (X.small k C.subcubic)
  obtain ⟨c,o,hc',ho',hl⟩ := X.narrow_strict k hm hr hex x y hne dx dy heq
    (fun v hv hcorner h₂ => hq _ hv (ha _ (hm.sub.1 hv) hcorner h₂))
  have hact := boundary_active (x:=x) X.physical hmem hm.sub.1 (by rw [hc];simp) hx
    (card_pos.mp (by rw [dx];decide))
  have hin (v : V) (hv : v ∈ Z) (h₁ : v ≠ x.val) (h₂ : v ≠ y.val) : ¬ Accounts.Active A D Z v := by
    rw [active_flip hf]
    unfold Accounts.Active
    rw [heq _ hv h₁ h₂]
    exact hq _ hv
  obtain ⟨w,hw⟩ := hu
  let r (e : X.Wire) := decide (e = w)
  apply (Accounts.terminal (r:=r) (hf.host X.physical) ho ⟨w,hw,by simp [r]⟩ (K:=Blocks.part G Z)
    (fun _ _ h => h) hne ((active_flip hf _).mpr hact) hin hc' ho').mono
  have he (e) : price r e = 2 + (if e = w then 2 else 0 : ℝ) := by
    by_cases h : e = w <;> norm_num [price,r,h]
  simp_rw [he]
  rw [sum_add_distrib,sum_const]
  simp [hw]
  linarith

end Gap.Ear.Wiring
