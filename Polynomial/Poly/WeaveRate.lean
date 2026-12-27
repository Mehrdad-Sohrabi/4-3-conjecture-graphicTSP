import Poly.WeavePay
import Poly.WeaveFees

/-! # Realized conditional prices on the terminal offers -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling.Physical Gap.Labelled
variable {H : MGraph} {x : List ℕ} {σ : Type} {T : σ → ℕ → ℕ} {w : Witness σ}
variable {I : Type} [Fintype I] {weight : I → ℝ} {u : Station} {r : I → Common}

def Earns (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (base : Fin n)
    (h : Fin n → ℕ) (r : I → Common) (weight : I → ℝ) (u : Station) (fee : ℝ) :=
  ∃ q : I → ℝ, (∀ i, Eligible G base h (r i) S (offer n (r i) u) (q i)) ∧
    ∑ i, weight i * q i ≤ fee

variable {q b : ℝ} {Y : Finset ℕ}

theorem Earns.accept (hz : ∀ i, Permitted G S base h (r i) u)
    (state : I → σ) (T : σ → ℕ → ℕ) (W : σ → List ℕ)
    (hm : ∀ j, W j ∈ tables u) (hw : ∀ j, Accept u.1.1 T (j,W j))
    (hp : ∀ i, ∀ v ∈ S, Even (T (state i) v.val + exitsAt (r i).2.2 v.val))
    (hc : ∑ i, weight i * (3 * ((W (state i)).sum : ℝ)) ≤ q)
    (he : ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ b) :
    Earns G S base h r weight u (q + b) := by
  refine ⟨fun i => 3 * (((W (state i)).sum : ℝ) + (pay (r i) u).length),
    fun i => (hz i).terminal (T:=T) (w:=(state i,W (state i))) (hw (state i)) (hm (state i)) (hp i),?_⟩
  simp only [mul_add,sum_add_distrib]
  exact add_le_add hc he

theorem Earns.duo (hz : ∀ i, Permitted G S base h (r i) u)
    (hw : ∑ i, weight i = 1)
    (hc : u.1.1.IsConnected) (hJ : Cut.Kernel (duoKernel u)) (hb : Cut.Block (duoKernel u) Y)
    (state : I → Bool) (ht : (∑ i, if state i then weight i else 0) = 2 / 3)
    (hp : ∀ i, ∀ v ∈ S, Even (twoNeed u (state i) v.val + exitsAt (r i).2.2 v.val))
    (he : ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ b) :
    Earns G S base h r weight u (4 * (u.1.1.card : ℝ) - 6 + b) := by
  have hn : (univ : Finset I).Nonempty := by by_contra! hh;simp [hh] at hw
  obtain ⟨i,_⟩ := hn
  obtain ⟨W,hm,ha,hd⟩ := two_table (u:=u) (hz i).room.wf hc hJ hb
  exact Earns.accept (u:=u) (r:=r) (weight:=weight) (q:=4 * (u.1.1.card : ℝ) - 6) (b:=b) hz state (twoNeed u) W hm ha hp (two_mean (H:=u.1.1) (W:=W) state hw ht hd) he

theorem Earns.trio (hz : ∀ i, Permitted G S base h (r i) u)
    (hw : ∑ i, weight i = 1)
    (hc : u.1.1.IsConnected) (hJ : Cut.Kernel (trioKernel u)) (hb : Cut.Block (trioKernel u) Y)
    (state : I → Fin 3) (ht : ∀ j, (∑ i, if state i = j then weight i else 0) = 1 / 3)
    (hp : ∀ i, ∀ v ∈ S, Even (threeNeed u (state i) v.val + exitsAt (r i).2.2 v.val))
    (he : ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ b) :
    Earns G S base h r weight u (4 * (u.1.1.card : ℝ) - 6 + b) := by
  have hn : (univ : Finset I).Nonempty := by by_contra! hh;simp [hh] at hw
  obtain ⟨i,_⟩ := hn
  obtain ⟨W,hm,ha,hd⟩ := three_table (u:=u) (hz i).room.wf hc hJ hb
  exact Earns.accept (u:=u) (r:=r) (weight:=weight) (q:=4 * (u.1.1.card : ℝ) - 6) (b:=b) hz state (threeNeed u) W hm ha hp (three_mean (H:=u.1.1) (W:=W) state ht hd) he

end Poly.Weave
