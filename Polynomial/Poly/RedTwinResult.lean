import Poly.RedTwinRows
import Poly.RedTwinAuction
import Poly.RingRunCritical

/-! # Polynomial two-terminal prices in the disjoint rich shore case -/
namespace Poly.Unlock.RedTwin
open Finset Gap Gap.Shore Gap.Slots Poly.Unlock.Seam
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} {G : SimpleGraph V}
    {s t : V} {e : Fin n ≃ V} {W : Trim.Rows} {S T : Finset V}

theorem disjoint (hW : Trim.Codes W (G.comap e)) (hg : ConnectedOn G univ 2)
    (hd : Subcubic G) (hst : s ≠ t) (hs : (neigh G s).card = 3)
    (hu : Disjoint S T) (h₁ : s ∉ S) (h₂ : s ∉ T) (h₃ : t ∉ S) (h₄ : t ∉ T)
    (d₁ : Shore.d G S = 2) (d₂ : Shore.d G T = 2)
    (ls : Detached.Realized e G S (Detached.list W))
    (lt : Detached.Realized e G T (Detached.list W)) :
    Table e G s t (run (W,coords e s,coords e t)) := by
  obtain ⟨a,b,f,R,I,i,w,C,D,M,ho,hl,hm,hr⟩ := available e hW hg hd hst hs
  obtain ⟨u,v,o,p,huv,ho',hp,hou,hpv,K,F,tk⟩ := Patches.draw ls
  obtain ⟨x,y,r,q,hxy,hr',hq,hrx,hqy,H,Y,th⟩ := Patches.draw lt
  obtain ⟨j,k,hjk⟩ := ho.gate h₁ h₃ d₁ huv ho' hp hou hpv
  obtain ⟨l,m,hlm⟩ := ho.gate h₂ h₄ d₂ hxy hr' hq hrx hqy
  exact auction ho hl hu h₁ h₃ h₂ h₄ hjk hlm tk th hW hm hr

open Gap.Ear Gap.Ear.Wiring Gap.Contraction Gap.Accounts Gap.Missing
variable {C : Cover G} {X : Wiring C.packing G} {k : C.Piece} {p q : ↥(fiber k)}

theorem quiet (hr : C.RingMember k) (hex : ¬ C.Exceptional k) (ha : X.EffectiveCorners k)
    (hne : p ≠ q) (dp : (neigh (inside k) p).card = 3)
    (hq : ∀ v, Source.Inner p q v → ¬ X.Active k v.val)
    (e : Fin n ≃ ↥(fiber k)) (hW : Trim.Codes W ((inside k).comap e)) :
    Table e (inside k) p q (run (W,coords e p,coords e q)) := by
  rcases quiet_supply X e hW hr hex ha hne hq with hh|⟨S,T,hs,h₁,h₂,h₃,h₄,d₁,d₂,ls,lt⟩
  · apply Patches.accepts hW
    exact ⟨_,List.mem_cons_self,hh⟩
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hn : 3 ≤ Fintype.card ↥(fiber k) := by
    rw [Fintype.card_coe]
    exact three k (nonplain_ring k hr)
  have hc := member_twoConnected C.subcubic k
  exact disjoint hW (Source.base (hc.connected hn) (hc.bridgeless hn)) hd hne dp
    hs h₁ h₂ h₃ h₄ d₁ d₂ ls lt

section
open Poly.Layout.Physical
variable {N : ℕ} {J : SimpleGraph (Fin N)} {D : Cover J} {Y : Wiring D.packing J}
    {l : D.Piece} {a b : ↥(fiber l)}

theorem supplied (hr : D.RingMember l) (hex : ¬ D.Exceptional l)
    (ha : Y.EffectiveCorners l) (hp : ActivePair Y l a b) (hn : TwinBarrier (C:=D) l a b)
    {m : ℕ} (f : Fin m ≃ ↥(fiber l)) {A : Trim.Rows} (hA : Trim.Codes A ((inside l).comap f)) :
    Table f (inside l) a b (run (A,coords f a,coords f b)) := by
  apply quiet hr hex ha hp.1 hn.1 _ f hA
  intro i hi
  exact hp.2.2.2 _ i.property (Subtype.val_injective.ne hi.1) (Subtype.val_injective.ne hi.2)

end
end Poly.Unlock.RedTwin
