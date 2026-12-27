import Poly.ScopeLaw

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

open Gap.Assembly

variable {h : Recorded d C} {hw : Written d C X w} {U : List ℕ} {z : ℝ}

theorem scope_direct (hz : Scoped h hw P l k) {R : Finset (Fin n)} (hr : R ⊆ {v})
    (hm : Mode d U X k R z P) :
    Hybrid.DirectPrice X v d U k (weight l) ((encoding h hw).row l) z := by
  let B := (encoding h hw).row l
  have ha := hz.accounts
  have hs : Accounts.SiteLaw X.a X.b (fiber k) (weight l) B :=
    ⟨ha.pos,ha.prob,ha.even,fun e he => ha.marginal _ (.inl he)⟩
  have he : Equipped P (fiber k) (weight l) B :=
    ⟨fun i u _ => hz.hits i u,fun u _ => hz.frequencies u⟩
  unfold Mode at hm
  refine ⟨R,hr,?_⟩
  split at hm
  · rename_i hu
    obtain ⟨ho,hi,hn,r,hout,hz'⟩ := hm
    have hd := family_on (X:=X) hu
    have hc : (X.J k).card = (fiber k).card := internal_count (fun e => (X.physical e).ne) hi
    obtain ⟨W,hW,hpar,hcost⟩ := circuit_bits (J:=X.J k) (by rw [hc]; exact hn)
      (weight l) B ha.pos ha.prob (fun e he => ha.marginal e (.inl (mem_filter.mp he).2.1))
    have hx (i : Idx l) (hu' : Disjoint (fiber k) R) : ∃ e ∈ X.outs k, 0 < copies r (B i) e := by
      rcases hout hu' with ⟨e,h₁,h₂⟩|⟨u,h₁,h₂,h₃⟩|⟨u,h₁,V,h₂,h₃,h₄⟩
      · exact ⟨e,h₁,by cases h' : B i e <;> simp [copies,h',h₂]⟩
      · obtain ⟨e,he,hb⟩ := he.1 i u h₁ h₂
        exact ⟨e,h₃ he,by simp [copies,hb]⟩
      obtain ⟨e,he,hb⟩ := ha.retained i _ h₁ V h₂ h₃ h₄
      exact ⟨e,h₃ he,by change (0 < copies r ((encoding h hw).row l i) e); simp [copies,hb]⟩
    refine ⟨fun i => matrix X.a X.b (cycleCount X.a X.b (fiber k) (W i) r (B i)),
      fun i => Wiring.toggle_local (X:=X) (k:=k) (r:=r) ho (hW i) hi (hx i),
      fun i => hd.reflects (C:=B i) (W:=W i) (fun e => (X.physical e).ne) r (hpar i),?_⟩
    rw [cycle_price hs W r]
    rw [hc] at hcost
    exact le_trans (add_le_add_left hcost _) hz'
  rename_i hu
  obtain ⟨M,hM,hR,hc⟩ := hm (weight l) B hs he
  exact ⟨M,hM,fun i => (hR i).transfer (fun e he => by simp [swap,family_off hu e he,B]),hc⟩

end Poly.Layout.Physical.Remote
