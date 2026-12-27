import Poly.MarkRings

/-! # Direct fees on the classified part of the output

A non-circuit member can only need a different price estimate at a ring
with at most one allowance. The positive-allowance case requires at
most one fixed site. -/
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

def ShortTriple (X : Wiring C.packing M) (k : C.Piece) : Prop :=
  C.RingMember k ∧ ∃ e d f, X.outs k = {e,d,f} ∧ e ≠ d ∧ X.a e = X.a d ∧
    X.a e ≠ X.a f ∧ X.a e ∈ C.fixedSites k ∧ C.allowance k < surcharge X k f

def Short (X : Wiring C.packing M) (k : C.Piece) : Prop :=
  ShortSource X k ∨ ShortPair X k ∨ ShortTriple X k

theorem classified (hg : TwoConnected M) (hl : X.LinkedExits k)
    (ha : X.Admissible k) (h : ¬Short X k) :
    Price X k false (base k + 2 * C.allowance k) := by
  rcases ha with ⟨ha,hp⟩|ht
  · exact classified_good hg ha hp (fun hh => h (.inl hh)) (fun hh => h (.inr (.inl hh)))
  apply triple_price hl ht
  exact fun e d f he hd h₁ h₂ h₃ => le_of_not_gt fun hh =>
    h (.inr (.inr ⟨ht.2.1,e,d,f,he,hd,h₁,h₂,h₃,hh⟩))

theorem fixed_degree (X : Wiring C.packing M) (h : v ∈ C.fixedSites k) :
    (X.insideAt k v).card = 2 := by
  obtain ⟨hv,_,hh,_⟩ := mem_filter.mp h
  rw [insideAt,X.inner_card k _ hv,hh]

theorem short_pair_sites (ha : X.ForestActive) (hp : ShortPair X k)
    (h : 1 ≤ C.allowance k) : C.fixedSites k = ∅ := by
  obtain ⟨_,hc,hh⟩ := hp
  have hs : C.fixedSites k ⊆ (X.outs k).image X.a := by
    by_contra hs
    rw [ite_eq_left (forest_free ha hs)] at hh
    omega
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp (hs hv)
  have h₃ := hc.2.2 _ he
  rw [fixed_degree X hv] at h₃
  contradiction

theorem short_triple_sites (ha : X.ForestActive) (hp : ShortTriple X k)
    (h : 1 ≤ C.allowance k) : (C.fixedSites k).card ≤ 1 := by
  obtain ⟨_,e,d,f,he,_,hd,_,_,hh⟩ := hp
  unfold surcharge at hh
  have hs : C.fixedSites k ⊆ (X.outs k).image X.a := by
    by_contra hs
    rw [ite_eq_left (forest_free ha hs)] at hh
    split at hh <;> omega
  have ht : ¬(X.insideAt k (X.a f)).card ≤ 2 := by
    intro ht
    rw [ite_eq_left ht] at hh
    split at hh <;> omega
  have hsub : C.fixedSites k ⊆ {X.a e} := by
    intro v hv
    have hv' := hs hv
    simp only [he,image_insert,image_singleton,← hd,mem_insert,mem_singleton] at hv'
    rw [mem_singleton]
    rcases hv' with h|h|h
    · exact h
    · exact h
    subst v
    exact (ht (fixed_degree X hv).le).elim
  exact (card_le_card hsub).trans (by simp)

def Critical (C : Cover M) (k : C.Piece) : Prop :=
  C.RingMember k ∧ ¬C.circlePart k ∧ C.allowance k ≤ 1 ∧
    (1 ≤ C.allowance k → (C.fixedSites k).card ≤ 1)

theorem short_critical (ha : X.ForestActive) (hn : ¬C.circlePart k)
    (h : Short X k) : Critical C k := by
  rcases h with ⟨ho,h₀,_⟩|hp|ht
  · refine ⟨ho.resolve_left (fun ho => hn (Cover.Installed.closed_circle X ho)),hn,by omega,?_⟩
    intro hh
    omega
  · refine ⟨hp.1,hn,?_,fun h => by simp [short_pair_sites ha hp h]⟩
    have hh := hp.2.2
    split at hh <;> omega
  refine ⟨ht.1,hn,?_,short_triple_sites ha ht⟩
  obtain ⟨_,e,d,f,_,_,_,_,_,hh⟩ := ht
  unfold surcharge at hh
  split_ifs at hh <;> omega

theorem regular_price (hg : TwoConnected M) (ha : X.ForestActive) (hl : X.LinkedExits k)
    (ht : X.Admissible k) (hn : ¬C.circlePart k) (hc : ¬Critical C k) :
    Price X k false (base k + 2 * C.allowance k) :=
  classified hg hl ht (fun h => hc (short_critical ha hn h))

theorem regular_root (ha : X.ForestActive) (he : X.outs k = ∅) (hn : ¬C.circlePart k)
    (hc : ¬Critical C k) : Price X k true (base k - 4 + 2 * C.allowance k) :=
  classified_root he (fun h => hc (short_critical ha hn (.inl h)))

end
end Poly.Layout.Mandate
