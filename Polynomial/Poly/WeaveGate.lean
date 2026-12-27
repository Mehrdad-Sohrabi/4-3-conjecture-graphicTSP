import Poly.WeaveLaw
import Poly.WeaveInstall

/-! # A computed two-terminal branch

Under the gate and kernel hypotheses the actual sweep earns the terminal
price. No witness matrices, states, or prices are supplied to the machine.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Gap.Ear Gap.Contraction Gap.Labelled
variable {M : SimpleGraph (Fin n)} {X : Wiring M G} {k : Member M}
  {D : ↥X.labels → Bool} {B : X.Wire → Bool}
open Poly.Kernel Gap.Missing Gap.Circle.Stem
variable {AUX : MGraph} {Y : Finset ℕ} {u : Station}
    {P : Fin n → Finset X.Wire} {j : Outer.Encoding X.a X.b AUX}
    {law : Coupling.Law (List Bool)} {r : Idx law → Common}

theorem Earns.gated (hz : Outer.Bundled j P law)
    (hx : ∀ i, Tracks X (fun e => j.row law i (.inr e)) (r i).2.2)
    (hb : ∀ i, (r i).1 = base.val)
    (z : Inside G (fiber k) u.1.1) (hd : X.Down k)
    (hr : ∃ e : ↥X.labels, X.start e ∈ fiber k ∧
      u.2.1 = ((X.start e).val,(X.stop e).val))
    (hc : u.1.1.IsConnected)
    (hJ : Cut.Kernel (duoKernel u)) (hY : Cut.Block (duoKernel u) Y)
    {a b : Fin n} (ha : u.1.2.1 = a.val) (ha' : u.1.2.2.1 = b.val)
    (hne : a ≠ b) (hP : P a = X.insideAt k a) (hg : (P a).Nonempty)
    (hn : ∀ v ∈ fiber k, v ≠ a → v ≠ b →
      ¬ Safe X.a X.b v (fun e => decide (e ∈ X.insideAt k v))) :
    Earns G (fiber k) base X.level r (weight law) u
      (4 * (u.1.1.card : ℝ) - 6 + (2 * ((leaving X k).card : ℝ) + 2)) := by
  let state := fun i => flag (X.insideAt k a) (j.row law i)
  have ht : (∑ i, if state i then weight law i else 0) = 2/3 := by
    have hf := hz.frequencies a hg
    rw [hP] at hf
    exact hf
  have hm (e : ↥X.labels) :
      (∑ i, if j.row law i (.inr e) then weight law i else 0) = 2/3 :=
    hz.accounts.marginal (.inr e)
  have he : (leaving X k).Nonempty := by
    obtain ⟨e,he,_⟩ := hr
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  refine Earns.duo (u:=u) (r:=r) (weight:=weight law) (Y:=Y)
    (fun i => permit (hx i) (hb i) z hd (.inr hr)) hz.accounts.prob hc hJ hY state ht ?_
    (reserve_mean (u:=u) (r:=r) hx z.sites hz.accounts.pos hz.accounts.prob hm he)
  intro i v hv
  exact (hx i).gated (B:=j.row law i) (u:=u)
    (fun _ => rfl) (hz.accounts.even i) ha ha' hne hn v hv

end Poly.Weave
