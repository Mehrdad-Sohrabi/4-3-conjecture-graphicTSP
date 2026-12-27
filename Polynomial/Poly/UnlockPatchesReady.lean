import Poly.UnlockPatchesSolve
import Poly.UnlockPatchesPrice

/-! # End-to-end extraction from a printed exterior schedule -/
namespace Poly.Unlock.Patches
open GraphicTSP Poly.Trim Poly.Block Poly.Unlock.Seam
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {a b : ↥T}

variable {x y : V} {L K : List ℕ} {B D : Trim.Pair} {I : Type} [Fintype I]
    {pool : List Rows} {w : I → ℝ} {M : I → Rows} {p q d : I → Bool}

theorem ready (s : Ticket f G A S u v L B) (t : Ticket f G A T a b K D)
    (hA : Codes A (G.comap f)) (h : Schedule f G x y u v a b pool w M p q d) :
    Table f G x y (solve ((A,coords f x,coords f y),pool)) := by
  obtain ⟨c,o,ht⟩ := select_pair s t hA h
  let r : Input := ((A,coords f x,coords f y),pool)
  have mem (i : I) : row A (M i) L K B D (p i) (q i) ∈ batch r :=
    List.mem_flatMap.mpr ⟨_,h.printed i,listed s t _ _ _⟩
  apply accepts hA
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨_,mem c,List.mem_map.mpr ⟨_,mem o,rfl⟩⟩),ht⟩

def Scheduled (f : Fin n ≃ V) (G : SimpleGraph V) (x y : V)
    (u v : ↥S) (a b : ↥T) (pool : List Rows) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (M : I → Rows) (p q d : I → Bool),
    Schedule f G x y u v a b pool w M p q d

open Gap.Adaptive Gap.Slots Gap.Shore Gap.Source
open Gap.Ear Gap.Ear.Wiring Gap.Contraction Gap.Accounts Gap.Missing
variable {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {r z : ↥(fiber k)}
    (e : Fin n ≃ ↥(fiber k))

theorem quiet (hA : Codes A ((inside k).comap e))
    (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hne : r ≠ z)
    (hq : ∀ v, Inner r z v → ¬ X.Active k v.val)
    (he : ∀ (S T : Finset ↥(fiber k)), Disjoint S T → r ∉ S → r ∉ T → z ∉ S → z ∉ T →
      Shore.d (inside k) S = 2 → Shore.d (inside k) T = 2 →
      ∀ (u v : ↥S) (a b : ↥T), u ≠ v → a ≠ b →
      ∀ i j l m, i ∉ S → j ∉ S → l ∉ T → m ∉ T →
      (inside k).Adj i u.val → (inside k).Adj j v.val →
      (inside k).Adj l a.val → (inside k).Adj m b.val →
      Scheduled e (inside k) r z u v a b pool) :
    Table e (inside k) r z (solve ((A,coords e r,coords e z),pool)) := by
  rcases quiet_supply X e hA hr hex ha hne hq with h|⟨S,T,hs,h₁,h₂,h₃,h₄,d₁,d₂,ls,lt⟩
  · apply accepts hA
    exact ⟨_,List.mem_cons_self,h⟩
  obtain ⟨u,v,i,j,hu,hi,hj,hui,hvj,L,B,s⟩ := draw ls
  obtain ⟨a,b,l,m,hb,hl,hm,hal,hbm,K,D,t⟩ := draw lt
  obtain ⟨I,inst,w,M,p,q,d,h⟩ := he S T hs h₁ h₂ h₃ h₄ d₁ d₂ u v a b hu hb i j l m
    hi hj hl hm hui hvj hal hbm
  exact ready s t hA h

end Poly.Unlock.Patches
