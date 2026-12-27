import Poly.OuterDirectScripts
import Poly.OuterDirectNames

/-! # Prices that require no local rounding oracle

Charge four thirds per non-representative vertex, two thirds per exit,
and another two thirds when a nonroot piece needs to reserve an exit.
The final charge disappears if a registered pair guarantees attachment.
-/

namespace Poly.Outer.Direct
open Finset Gap Gap.Ear Gap.Contraction Gap.Accounts Gap.Missing Gap.Labelled
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {P : Fin n → Finset X.Wire}
    {d : Trim.Record} {k : C.Piece} {R : Finset (Fin n)}

def Held (X : Wiring C.packing G) (P : Fin n → Finset X.Wire) (k : C.Piece) :=
  ∃ v ∈ fiber k, (P v).card = 2 ∧ P v ⊆ X.outs k

noncomputable def fee (X : Wiring C.packing G) (P : Fin n → Finset X.Wire)
    (k : C.Piece) (R : Finset (Fin n)) : ℝ :=
  4 * (((fiber k).card : ℝ) - 1) + 2 * (X.outs k).card +
    if Disjoint (fiber k) R ∧ ¬ Held X P k then 2 else 0

theorem ordinary_fee (ho : X.Down k) (hi : ∀ v ∈ fiber k, (X.insideAt k v).card = 2)
    (hn : 4 ≤ (fiber k).card) (hx : Disjoint (fiber k) R → (X.outs k).Nonempty) :
    Circuit X k R (fee X P k R) P := by
  refine ⟨ho,hi,hn,?_⟩
  by_cases hh : Disjoint (fiber k) R ∧ ¬ Held X P k
  · obtain ⟨f,hf⟩ := hx hh.1
    let r (e : X.Wire) := decide (e = f)
    refine ⟨r,fun _ => .inl ⟨f,hf,by simp [r]⟩,?_⟩
    have he (e : X.Wire) : price r e = 2 + if e = f then 2 else 0 := by
      by_cases h : e = f <;> norm_num [r,price,h]
    simp only [fee,ite_eq_left hh,he,sum_add_distrib,sum_const,nsmul_eq_mul,
      sum_ite_eq',hf,ite_true]
    linarith
  refine ⟨fun _ => false,fun hd => .inr (.inl (by_contra fun he => hh ⟨hd,he⟩)),?_⟩
  simp [fee,hh,price,mul_comm]

theorem point_fee (ho : X.Down k) {v : Fin n} (he : fiber k = {v})
    (hx : Disjoint (fiber k) R → (X.outs k).Nonempty)
    (hr : ¬ Disjoint (fiber k) R → X.outs k = ∅) :
    Rule G X.a X.b (fiber k) R X.level (fee X P k R) P := by
  have hu : Labelled.exits X.a v = X.outs k := by
    ext e
    simp only [Labelled.exits,Wiring.outs,outgoing,mem_filter,mem_univ,true_and,he,mem_singleton]
    exact ⟨fun h => ⟨h,fun hh => (X.physical e).ne (h.trans hh.symm)⟩,And.left⟩
  rw [Wiring.Down,he] at ho
  rw [he]
  intro I inst p B hw hh'
  rcases em (Disjoint (fiber k) R) with hd|hd
  · have hm : (Labelled.exits X.a v).Nonempty := hu.symm ▸ hx hd
    rcases em (Held X P k) with hp|hp
    · have hh : (P v).card = 2 ∧ P v ⊆ Labelled.exits X.a v := by
        obtain ⟨w,hw,h₁,h₂⟩ := hp
        rw [he,mem_singleton] at hw
        subst w
        exact ⟨h₁,hu.symm ▸ h₂⟩
      refine Rule.mono (d:=fee X P k R) (singleton_pair (R:=R) (P:=P) X.physical ho hh.1 hh.2) ?_ p B hw hh'
      rw [fee,ite_eq_right (fun h => h.2 hp)]
      simp [hu,he]
    refine Rule.mono (d:=fee X P k R) (singleton_reserve (R:=R) (P:=P) X.physical ho hm) ?_ p B hw hh'
    rw [fee,ite_eq_left ⟨hd,hp⟩]
    simp [hu,he]
  have hv : v ∈ R := by simpa [he] using hd
  refine Rule.mono (d:=fee X P k R) (singleton_root (rank:=X.level) (P:=P) X.physical (hu.trans (hr hd)) hv) ?_ p B hw hh'
  rw [fee,ite_eq_right (fun h => hd h.1)]
  simp [hr hd,he]

theorem simple_mode (hd : Trim.Recorded d C) (ho : X.Down k)
    (hc : (∃ v, fiber k = {v}) ∨
      (∀ v ∈ fiber k, (X.insideAt k v).card = 2) ∧ 4 ≤ (fiber k).card)
    (hx : Disjoint (fiber k) R → (X.outs k).Nonempty)
    (hr : ¬ Disjoint (fiber k) R → X.outs k = ∅) :
    Mode d (circuits d) X k R (fee X P k R) P := by
  unfold Mode
  rcases hc with ⟨v,hv⟩|⟨hi,hn⟩
  · rw [ite_eq_right (mt (circuit_mem hd k).mp (by simp [hv]))]
    exact point_fee ho hv hx hr
  rw [ite_eq_left ((circuit_mem hd k).mpr (by omega))]
  exact ordinary_fee ho hi hn hx

end Poly.Outer.Direct
