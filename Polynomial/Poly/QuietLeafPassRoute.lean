import Poly.QuietLeafPassMachine

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
open Poly.Weave Mandate.Staged
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {P : Fin n → Finset X.Wire} {A B : X.Wire → Fin n} {s : Sheet} {z : Quadruple}
    {Z : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire}

section
variable {E : Type} [Fintype E] [DecidableEq E] {a b A B : E → Fin n}
    {H : MGraph} (D : Mandate.Tape a b H) {p : Mandate.Input}
    {L : List ℕ} {i j : E}

theorem leafEnd_read (hz : ∀ v : Fin n, v.val ∈ L ↔ v ∈ Z)
    (hi : OuterSite a b Z i x.val) :
    leafEnd H L (D.pos i) = x.val.val := by
  have he : H.endsN (D.pos i) = H.ends (D.idx i) := H.endsN_eq (D.idx i).isLt
  have hx := x.property
  unfold OuterSite at hi
  rcases D.ends i with hm|hm <;> simp only [leafEnd,he,hm,List.contains_iff_mem,hz] <;>
    split <;> grind

theorem leafRoute_iff {S : Finset (Fin n)}
    (hg : p.1.1 = H) (hs : Z ⊆ S) (hz : ∀ v : Fin n, v.val ∈ L ↔ v ∈ Z)
    (hf : Flip a b A B S)
    (he : ∀ v ∈ Z, D.Lists (Mandate.Staged.exitsAt p z v.val) (exits A v)) :
    leafRoute p z L y.val.val = true ↔ ∀ e, A e ∈ Z → (B e ∉ Z ↔ A e = y.val) := by
  have hh (e) (v : Fin n) (ha : A e = v) : Mandate.away H v.val (D.pos e) = (B e).val := by
    have h : Touch a b v e (B e) := by specialize hf e; unfold Touch; grind
    exact (D.contact.mpr h).2
  unfold leafRoute
  rw [hg,D.verts,Unlock.alln]
  simp only [Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    List.all_eq_true,List.contains_iff_mem,hz]
  constructor
  · intro h e he'
    have hi : D.pos e ∈ Mandate.Staged.exitsAt p z (A e).val :=
      (D.member (he _ he')).mpr (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    have htest := ((h (A e)).resolve_left (not_not.mpr he')) _ hi
    rw [hh _ _ rfl,beq_iff_eq,Bool.eq_iff_iff,Bool.not_eq_true',← Bool.not_eq_true,
      List.contains_iff_mem,hz,beq_iff_eq,Fin.val_inj] at htest
    exact htest
  intro h v
  apply or_iff_not_imp_left.mpr
  intro hv d hd
  obtain ⟨e,he',rfl⟩ := (he v (not_not.mp hv) _).mp hd
  have ha := (mem_filter.mp he').2
  rw [hh e _ ha,beq_iff_eq,Bool.eq_iff_iff,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,hz,beq_iff_eq,Fin.val_inj,← ha]
  exact h e (ha.symm ▸ not_not.mp hv)

end
end Poly.Layout.Physical.Remote
