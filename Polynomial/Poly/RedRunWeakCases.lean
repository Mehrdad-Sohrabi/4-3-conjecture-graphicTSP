import Poly.RedRunWeakRows

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Poly.Unlock Poly.Outer.Direct

open Gap.Shore Gap.Adaptive Gap.Slots Gap.Ear.Wiring

def LockedSites {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (a b : V) :=
  (neigh H a).card = 3 ∧ (neigh H b).card = 3 ∧
    ¬Removable H a ∧ ¬Removable H b

theorem unlocked_four {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {a b : V} (hb : ConnectedOn H univ 2) (h₄ : Fintype.card V = 4) (hne : a ≠ b) :
    ¬LockedSites H a b := by
  rintro ⟨da,db,h,_⟩
  have he : H.Adj a b := by
    have hh : insert a (neigh H a) = univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem (by simp),da,h₄]
    exact mem_neigh.mp ((mem_insert.mp (hh.symm ▸ mem_univ b)).resolve_left hne.symm)
  apply h
  refine ⟨b,he,?_⟩
  intro S ha hnb
  by_contra! hh
  have hs : Shore.d H S = 2 :=
    le_antisymm (by omega) (hb S _ (mem_univ _) ha _ (mem_univ _) hnb)
  have h₁ := rich_three hb (S:=S) ⟨hs,a,ha,da⟩
  have h₂ := rich_three hb (S:=Sᶜ) ⟨by rwa [Shore.flip],b,mem_compl.mpr hnb,db⟩
  have h₃ := card_add_card_compl S
  omega

theorem red_weak_cases (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i) (ha : ActivePair X k a b)
    (hc : Mandate.Critical C k) (he : internalDemand X r k ≤ C.allowance k + 2)
    (hh : ¬LockedSites (Contraction.inside k) a b) :
    RedWeakEarns d X w v l k (limit r k) := by
  have hd (i : ↥(fiber k)) :
      (neigh (Contraction.inside k) i).card = 2 ∨ (neigh (Contraction.inside k) i).card = 3 := by
    rw [X.vertex_measure k Subset.rfl i]
    exact X.degree_range k (nonplain_ring k hc.1) i i.property
  have ht (h₁ : Physical.ThinPair (C:=C) k a b) : InternalDue X r k :=
    ⟨2,⟨a,b,ha.isolated,.inl ⟨rfl,h₁⟩⟩,he⟩
  rcases hd a with da|da
  · exact (internal_due_rows h hw hm hv hz hi (ht (.inl da))).red.weak
  rcases hd b with db|db
  · exact (internal_due_rows h hw hm hv hz hi (ht (.inr db))).red.weak
  by_cases ht : Removable (Contraction.inside k) a
  · exact red_weak_rows h hw hm hv hz hi ha hc da ht he
  have h₁ : Removable (Contraction.inside k) b := by_contra fun h₂ => hh ⟨da,db,ht,h₂⟩
  have h₂ : ActivePair X k b a := ⟨ha.1.symm,ha.2.2.1,ha.2.1,
    fun i hi h₁ h₂ => ha.2.2.2 i hi h₂ h₁⟩
  exact red_weak_rows h hw hm hv hz hi h₂ hc db h₁ he

theorem red_exceptional (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i) (ha : ActivePair X k a b)
    (hc : Mandate.Critical C k) (he : (X.outs k).card ≤ 2) (hx : C.Exceptional k) :
    RedWeakEarns d X w v l k (limit r k) := by
  have h₄ : Fintype.card ↥(fiber k) = 4 := by
    rw [Fintype.card_coe]
    exact (quartet (C.exceptional_cycle hx).1).1
  have hm' := member_twoConnected C.subcubic k
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by omega
  have hb := Source.base (hm'.connected hn) (hm'.bridgeless hn)
  refine red_weak_cases h hw hm hv hz hi ha hc ?_ (unlocked_four hb h₄ ha.1)
  have := C.exceptional_allowance hx
  by_cases hk : k = r
  · subst k
    simp [internalDemand,hm.1]
  rw [internalDemand,ite_eq_right hk]
  omega

end Poly.Layout.Physical
