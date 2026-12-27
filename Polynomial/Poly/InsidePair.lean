import Poly.Frontier

/-! # Two-site prices for the internal request table

The signal is read on the inside of a piece. It applies even when
incoming wires make its exterior signal unavailable. -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b : ↥(fiber k)}

def EitherWay (k : C.Piece) (a b : ↥(fiber k)) :=
  Unlock.Bud.Supplied (Contraction.inside k) a b ∨
    Unlock.Bud.Supplied (Contraction.inside k) b a

def IsolatedSites (X : Wiring C.packing G) (k : C.Piece) (a b : ↥(fiber k)) :=
  a ≠ b ∧ X.Active k a.val ∧ ∀ y ∈ fiber k, y ≠ a.val → y ≠ b.val → ¬ X.Active k y

theorem ActivePair.isolated (ht : ActivePair X k a b) : IsolatedSites X k a b :=
  ⟨ht.1,ht.2.1,ht.2.2.2⟩

theorem IsolatedSites.support (hs : IsolatedSites X k a b) (ht : StrictInterior X k a b) :
    EitherWay (C:=C) k a b := by
  rcases ht with ht|⟨T,F,ht⟩|⟨hr,hex,ha,ht⟩
  · exact .inl (Unlock.Bud.supplied (Unlock.Seam.prepared ht))
  · exact .inl (Unlock.Bud.supplied (Unlock.Seam.marked ht))
  have hx (z : ↥(fiber k)) (hh : Source.Inner a b z) : ¬ X.Active k z.val :=
    hs.2.2 _ z.property (Subtype.val_injective.ne hh.1) (Subtype.val_injective.ne hh.2)
  rcases ht with (ht|ht)|ht
  · exact .inl (Unlock.Bud.supplied (Unlock.Seam.quiet X hr hex ha hs.1 ht hx))
  · exact .inr (Unlock.Bud.supplied
      (Unlock.Seam.quiet X hr hex ha hs.1.symm ht (fun z hh => hx z ⟨hh.2,hh.1⟩)))
  exact .inl ((Unlock.Bud.quiet_or_disjoint X hr hex ha hs.1 hx).resolve_right ht)

theorem inside_signal (ha : X.Active k v) (he : P v = X.requestAt k v) :
    Signal X P k v := by
  refine ⟨X.insideAt k v,.inl rfl,.inl ⟨?_,?_⟩⟩
  · rw [he,Wiring.requestAt,ite_eq_left ha]
  obtain ⟨e,_,_,_,hh,_⟩ := ha
  exact ⟨_,of_decide_eq_true hh⟩

def InternalLevel (X : Wiring C.packing G) (k : C.Piece) (m : ℕ) :=
  ∃ a b, IsolatedSites X k a b ∧
    ((m = 2 ∧ ThinPair (C:=C) k a b) ∨ (m = 3 ∧ EitherWay (C:=C) k a b))

theorem internal_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    {m : ℕ} (hd : InternalLevel X k m) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 2 * (m:ℝ) + toll X P v k) := by
  obtain ⟨a,b,hs,ht⟩ := hd
  have ho := down hm.1 hm.2.1
  have he : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  have hp := pair_state (v:=v) h hw ho hz hs.1 hs.2.2 (inside_signal hs.2.1 (hi _ a.property))
  rcases ht with ⟨rfl,ht⟩|⟨rfl,ht⟩
  · rw [show 2 * ((2:ℕ):ℝ) = 4 by norm_num]
    have hb := ht.bridgeless
    have hc := (show Subcubic C.packing from C.subcubic).part (fiber k)
    rcases ht with ht|ht
    · exact weak_pair h hw ho he hz hs.1 hp hb hc ht
    exact weak_pair h hw ho he hz hs.1.symm (reverse_state hp) hb hc ht
  rw [show 2 * ((3:ℕ):ℝ) = 6 by norm_num]
  rcases ht with ht|ht
  · exact leaf_pair h hw ho he hz hs.1 hp ht
  exact leaf_pair h hw ho he hz hs.1.symm (reverse_state hp) ht

end Poly.Layout.Physical
