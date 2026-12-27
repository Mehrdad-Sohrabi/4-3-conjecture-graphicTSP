import Poly.MarkLight
import Poly.MarkPoint

/-! # Structural prices for direct ordered members -/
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

theorem root_target (he : X.outs k = ∅) (hk : ¬Contraction.Plain k) :
    Target X.a X.b (fiber k) true (base k - 4 + 2) := by
  have hs := C.subcubic
  have h₃ := three k hk
  obtain ⟨v,hv⟩ := Contraction.onto C.packing k
  have hvm := mem_fiber.mpr hv
  obtain ⟨s,hm,hn⟩ : ∃ s ∈ fiber k, s ≠ v := by
    by_contra! hh
    have hh' : fiber k ⊆ {v} := fun x hx => mem_singleton.mpr (hh _ hx)
    have hx := card_le_card hh'
    rw [card_singleton] at hx
    omega
  have h := Mandate.sites (q:=true) (fun e => (X.physical e).ne) (X.member k hs h₃)
    hm hvm hn (singleton_subset_iff.mpr hm) (X.small k hs) (X.no_ports k he hm)
    (by simp) (fun w hw _ => by
      rw [X.no_ports k he hw,card_empty]
      exact ⟨by decide,fun _ => X.small k hs _ hw⟩)
    (by simp [X.no_ports k he hvm]) (by simp [X.no_ports k he hvm]) (.inl rfl)
  simp only [X.no_ports k he hvm,ite_true,card_singleton,Nat.cast_one] at h
  apply Target.mono h
  unfold base
  linarith

def Light (X : Wiring C.packing M) (k : C.Piece) :=
  (∃ e ∈ X.outs k, X.Separate k ∧
    ∀ d ∈ X.outs k, d ≠ e → (X.insideAt k (X.a d)).card ≤ 2) ∨
  ∃ v ∈ fiber k, X.Together k v ∧ X.Through k

theorem light_target (hk : ¬Contraction.Plain k) (hu : (X.outs k).card ≤ 2)
    (hl : Light X k) : Target X.a X.b (fiber k) false (base k + 2) := by
  rcases hl with ⟨e,he,hs,h⟩|⟨v,hv,ht,hw⟩
  · exact Mandate.light hk hu hs he h
  exact Mandate.together hk ht hw hv

def Price (X : Wiring C.packing M) (k : C.Piece) (q : Bool) (c : ℝ) :=
  (¬Contraction.Plain k ∧ Target X.a X.b (fiber k) q c) ∨
  ∃ v, fiber k = {v} ∧ PointTarget X.a X.b v q c

def Enough (X : Wiring C.packing M) (k : C.Piece) :=
  Contraction.Plain k ∨ (X.outs k).card ≤ C.allowance k ∨
    (1 ≤ C.allowance k ∧ Light X k) ∨ Target X.a X.b (fiber k) false (base k)

theorem good_price (hg : TwoConnected M) (ha : X.GoodAt k) (hc : Enough X k) :
    Price X k false (base k + 2 * C.allowance k) := by
  by_cases hk : Contraction.Plain k
  · obtain ⟨u,hu,he⟩ := singleton_vertex (X:=X) hk
    exact .inr ⟨u,hu,plain_target hg hk ha hu he⟩
  refine .inl ⟨hk,?_⟩
  rcases hc with hp|h|⟨h,hl⟩|h
  · exact (hk hp).elim
  · apply Target.mono (unrestricted hk ha.2.1 ha.2.2.1)
    gcongr
  · apply Target.mono (light_target hk ha.2.2.1 hl)
    have : (1 : ℝ) ≤ C.allowance k := by exact_mod_cast h
    linarith
  exact Target.mono h (by simp)

theorem root_price (he : X.outs k = ∅) (hk : Contraction.Plain k ∨ 1 ≤ C.allowance k) :
    Price X k true (base k - 4 + 2 * C.allowance k) := by
  by_cases hp : Contraction.Plain k
  · obtain ⟨u,hu,he'⟩ := singleton_vertex (X:=X) hp
    have ht := point_free (b:=X.b) (he'.trans he)
    refine .inr ⟨u,hu,.inl rfl,fun T hb => (ht.2 T hb).trans ?_⟩
    simp [base,hu]
  refine .inl ⟨hp,Target.mono (root_target he hp) ?_⟩
  have : (1 : ℝ) ≤ C.allowance k := by exact_mod_cast hk.resolve_left hp
  linarith

namespace Tape
variable (D : Tape X.a X.b G)

theorem cover_rule (h : Fits X.a X.b (fiber k) X.level s w) (ht : Price X k q c)
    (hp : Emits D (fiber k) s w q P) :
    Certified M X.a X.b (fiber k) X.level q c P := by
  rcases ht with ⟨hk,ht⟩|⟨v,hv,ht⟩
  · exact D.local_rule h X.physical (X.member k C.subcubic (three k hk)) ht hp
  rw [hv] at h hp ⊢
  exact D.point_rule h X.physical ht hp

end Tape
end
end Poly.Layout.Mandate
