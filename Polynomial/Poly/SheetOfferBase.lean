import Poly.SheetOfferPages
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}

namespace Offer

def bundles (R : List Sheet) : List (List Sheet) :=
  [] :: ((R.map fun u => [u]) ++ R.flatMap fun u =>
    (R.filter fun v => u.1.1.all fun a => !(v.1.1.contains a)).map fun v => [u,v])

def menu (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) :=
  bundles ((sheets j.1 w i).filter (checkedQuiet j w i D))

theorem menu_iff {j : Job} {i : ℕ} {A : List Sheet} :
    A ∈ menu j w i D ↔ Pages j w i D A := by
  simp only [menu,bundles,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_filter,List.all_eq_true,Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem]
  constructor
  · rintro (rfl|⟨u,hu,rfl⟩|⟨u,hu,v,⟨hv,hn⟩,rfl⟩)
    · exact empty _ _ _ _
    · exact ⟨.inr (.inl ⟨u,rfl⟩),by simpa using hu⟩
    exact ⟨.inr (.inr ⟨u,v,rfl,hn⟩),by simpa using And.intro hu hv⟩
  rintro ⟨h,h'⟩
  rcases h with rfl|⟨u,rfl⟩|⟨u,v,rfl,hn⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨u,h' _ (by simp),rfl⟩)
  exact .inr (.inr ⟨u,h' _ (by simp),v,⟨h' _ (by simp),hn⟩,rfl⟩)

end Offer
end Poly.Layout.Physical.Remote
