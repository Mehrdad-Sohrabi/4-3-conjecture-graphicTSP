import Poly.RedRunLeafInner

/-! # The two departures at the terminal receive exactly one joint request -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {p q c x : ↥(fiber k)} {s : Weave.Trio}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay Gap.Source Gap.Slots Gap.Shore

variable {F : Fin n → ℕ} {A B : X.Wire → Fin n} {Y : Finset ↥(fiber k)}
    {i j : X.Wire} {t : ↥(fiber k)} {Z : Finset (Fin n)}

theorem LeafWork.conserved (b : LeafWork X r k F P A B)
    (e : X.Wire) (he : B e ∉ fiber k) : X.a e = A e ∧ X.b e = B e := by
  rcases b.flip e with ⟨ha,hb⟩|⟨ha,hb,h₁,h₂⟩
  · exact ⟨ha.symm,hb.symm⟩
  exact (he (hb.symm ▸ h₁)).elim

theorem LeafWork.flow (b : LeafWork X r k F P A B)
    (hu : RedDepart X r k p q) (hne : p ≠ q)
    (hL : Leaf (Contraction.inside k) q c x Y) (hp : p ∉ Y)
    (hy : ∀ i ∈ Y, F q.val < F i.val)
    (hcut : Accounts.crosses X.a X.b (fiber k) (zone (insert q Y)) = {i,j})
    (hi : A i = c.val) (hj : A j = q.val) :
    ∀ e, A e ∈ zone (insert q Y) → (B e ∉ zone (insert q Y) ↔ A e = q.val) := by
  let Z := zone (insert q Y)
  have hc : c.val ∉ Z := by simp [Z,in_zone,hL.distinct.symm,hL.before]
  have hp' : p.val ∉ Z := by simp [Z,in_zone,hne,hp]
  intro e ha
  have he := zone_sub _ ha
  constructor
  · intro hb
    by_cases hh : B e ∈ fiber k
    · have hx : e ∈ Accounts.crosses A B (fiber k) Z :=
        mem_filter.mpr ⟨mem_univ _,he,hh,iff_of_true ha hb⟩
      rw [cross_flip b.flip,hcut,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (hc (hi ▸ ha)).elim
      exact hj
    by_contra hq
    have hport := hu.1.alone (A e) he (fun h => hp' (h ▸ ha)) hq
    obtain ⟨hx,hy⟩ := b.conserved e hh
    have hm : e ∈ Missing.ports X.a X.b (fiber k) (A e) :=
      mem_filter.mpr ⟨mem_univ _,hx,by rwa [hy]⟩
    simp [hport] at hm
  intro heq hb
  have hh := b.rank e he (zone_sub _ hb)
  rw [heq] at hh
  obtain ⟨v,hv,hev⟩ := mem_image.mp hb
  rw [← hev] at hh
  rcases mem_insert.mp hv with rfl|hv
  · exact lt_irrefl _ hh
  exact (hy v hv).not_ge hh.le

theorem LeafWork.two (b : LeafWork X r k F P A B)
    (hu : RedDepart X r k p q) (hne : p ≠ q) (hq : q.val ∈ Z)
    (hcut : Accounts.crosses X.a X.b (fiber k) Z = {i,j})
    (hi : A i ∉ Z) (hj : A j = q.val) (ht : B j ∈ fiber k)
    (hflow : ∀ e, A e ∈ Z → (B e ∉ Z ↔ A e = q.val)) :
    (exits A q.val).card = 2 := by
  obtain ⟨f,hf⟩ := card_eq_one.mp (hu.2.2.resolve_left hne).2.2.2.1
  have hmem : f ∈ Missing.ports X.a X.b (fiber k) q.val := by rw [hf];exact mem_singleton_self f
  obtain ⟨_,hfa,hfb⟩ := mem_filter.mp hmem
  have hf' : A f = q.val ∧ B f ∉ fiber k := by have := b.flip f;grind
  have hne' : j ≠ f := by rintro rfl;exact hf'.2 ht
  have he : exits A q.val = {j,f} := by
    ext e
    simp only [Labelled.exits,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro ha
      by_cases hb : B e ∈ fiber k
      · have hx : e ∈ Accounts.crosses A B (fiber k) Z :=
          mem_filter.mpr ⟨mem_univ _,ha.symm ▸ q.property,hb,
            iff_of_true (ha.symm ▸ hq) ((hflow e (ha.symm ▸ hq)).mpr ha)⟩
        rw [cross_flip b.flip,hcut,mem_insert,mem_singleton] at hx
        exact .inl (hx.resolve_left (by rintro rfl; exact hi (ha.symm ▸ hq)))
      obtain ⟨hh,ht'⟩ := b.conserved e hb
      have hm : e ∈ Missing.ports X.a X.b (fiber k) q.val :=
        mem_filter.mpr ⟨mem_univ _,hh.trans ha,by rwa [ht']⟩
      rw [hf,mem_singleton] at hm
      exact .inr hm
    rintro (rfl|rfl)
    · exact hj
    exact hf'.1
  rw [he,card_pair hne']

end Poly.Layout.Physical.Remote
