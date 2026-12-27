import Poly.MarkSingle

/-! # Prices for plain members of the computed wiring

A two-exit plain member with zero allowance has a bypass across its
two ports. The machine's safe-pair search therefore pays the base
price there. -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {G : MGraph} {v : Fin n} {q : Bool}
  {s w : List ℕ} {P : Fin n → Finset X.Wire} {c : ℝ}


noncomputable section

theorem Certified.mono {c' : ℝ}
    (h : Certified M X.a X.b (fiber k) X.level q c P) (hle : c ≤ c') :
    Certified M X.a X.b (fiber k) X.level q c' P := by
  obtain ⟨h,v,hv,hr⟩ := h
  refine ⟨h,v,hv,?_⟩
  intro I _ p B
  exact Outer.Direct.Rule.mono hr hle p B

theorem singleton_vertex (h : Contraction.Plain k) :
    ∃ v : Fin n, fiber k = {v} ∧ Labelled.exits X.a v = X.outs k := by
  obtain ⟨v,hv⟩ := Contraction.onto C.packing k
  have hs : fiber k = {v} := by
    ext w
    exact ⟨fun hw => mem_singleton.mpr (h _ _ (mem_fiber.mp hw) hv),
      fun h => by rw [mem_singleton.mp h]; exact mem_fiber.mpr hv⟩
  refine ⟨v,hs,?_⟩
  ext e
  simp only [Labelled.exits,Wiring.outs,outgoing,mem_filter,mem_univ,true_and,hs,mem_singleton]
  exact ⟨fun h => ⟨h,fun hh => (X.physical e).ne (h.trans hh.symm)⟩,And.left⟩

theorem plain_target (hg : TwoConnected M) (hk : Contraction.Plain k) (ha : X.GoodAt k)
    (hv : fiber k = {v}) (he : Labelled.exits X.a v = X.outs k) :
    PointTarget X.a X.b v false (base k + 2 * C.allowance k) := by
  obtain ⟨_,h₁,h₂,hr⟩ := ha
  rw [base,hv,card_singleton,Nat.cast_one,mul_one]
  have hpos : Labelled.exits X.a v ≠ ∅ := by
    rw [he]
    exact ne_empty_iff_nonempty.mpr (card_pos.mp h₁)
  refine ⟨.inr hpos,?_⟩
  intro T ht
  by_cases h2 : (X.outs k).card = 2
  · by_cases h0 : C.allowance k = 0
    · have htr := (hr h2 (plain_costly hg hk h0)).resolve_right (fun h => h.2.1 hk)
      have hs := X.through_safe hk htr v (by simp [hv])
      rw [←he] at h2 hs
      have hh := (point_pair (q:=false) h2 hs).2 T ht
      simpa [h0] using hh
    have hp : (1 : ℝ) ≤ C.allowance k := by exact_mod_cast (show 1 ≤ C.allowance k by omega)
    unfold units
    rw [he,h2]
    split <;> push_cast <;> linarith
  have hx : (Labelled.exits X.a v).card = 1 := by rw [he];omega
  exact ((point_low (b:=X.b) (q:=false) hx).2 T ht).trans (by simp)

namespace Tape
variable (D : Tape X.a X.b G)

theorem plain (h : Fits X.a X.b (fiber k) X.level s w) (hg : TwoConnected M)
    (hk : Contraction.Plain k) (ha : X.GoodAt k)
    (hp : Emits D (fiber k) s w false P) :
    Certified M X.a X.b (fiber k) X.level false (base k + 2 * C.allowance k) P := by
  obtain ⟨u,hu,he⟩ := singleton_vertex (X:=X) hk
  have ht := plain_target hg hk ha hu he
  rw [hu] at h hp ⊢
  exact D.point_rule h X.physical ht hp

theorem plain_root (h : Fits X.a X.b (fiber k) X.level s w)
    (hk : Contraction.Plain k) (ha : X.outs k = ∅)
    (hp : Emits D (fiber k) s w true P) :
    Certified M X.a X.b (fiber k) X.level true (base k - 4) P := by
  obtain ⟨u,hu,he⟩ := singleton_vertex (X:=X) hk
  rw [base,hu,card_singleton,Nat.cast_one,mul_one,sub_self]
  rw [hu] at h hp
  exact D.point_rule h X.physical (point_free (he.trans ha)) hp

end Tape
end
end Poly.Layout.Mandate
