import Poly.AllPrepared
import Poly.AllCertificates
import Poly.AllEach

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

namespace All

/-- Simultaneous compatible requests for every selected piece, and the
price theorem for the resulting joint distribution. -/
theorem prepare_all : Preparation := by
  intro n G C X d w r Y P T h hw hm hx hg ht hq hb
  have cert := fun k (hk : All.Selected d C w r k) => All.certify h hw hm hx hk
  have ha (k) (hk : All.Selected d C w r k) :
      ∃ P, Outer.Requests (encoding h hw) (All.tickets (job d C r) w (name d C k)) P ∧
        All.Clean h hw P r k := by
    obtain ⟨P,hP,hc,_⟩ := (cert k hk).2
    exact ⟨P,hP,hc⟩
  obtain ⟨Q,hz⟩ := All.approve h hw hm ha (fun k hk => (cert k hk).1) hq hb
  refine Prepared.of_each hg hm ht hz ?_
  intro k hk
  obtain ⟨A,hA,_,h₁⟩ := (cert k hk).2
  obtain ⟨B,hB,h₂⟩ := hz.ticket k hk
  have he := request_equal hA hB
  subst B
  exact each_price hm hz hk (plan_local h₁ h₂)

end All

end Poly.Layout.Physical.Remote
