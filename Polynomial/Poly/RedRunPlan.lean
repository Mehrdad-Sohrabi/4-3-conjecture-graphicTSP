import Poly.RedRunFunded

/-! # Order certificates independent of exterior probability laws -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source Gap.Lines
open scoped Classical

namespace RedPlan
variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {p c a x y q : V} {C U Y Z S : Finset V} {act : V → Prop}


def On (G : SimpleGraph V) (act : V → Prop) (U : Finset V) :=
  ∃ i ∈ U, act i ∧ (neigh G i).card = 2

def Parts (G : SimpleGraph V) (act : V → Prop) (p a : V) :=
  ∃ U, Slice G p a U ∧ On G act U ∧
    ((neigh G a \ U).card = 1 ∨ ∃ Y, Slice G p a Y ∧ Disjoint U Y ∧
      On G act Y ∧ (neigh G a \ (U ∪ Y)).card = 1)

def Single (G : SimpleGraph V) (act : V → Prop) (p a : V) :=
  ∃ H ≤ G, ConnectedOn H univ 2 ∧
    ((∃ c, Inner p a c ∧ act c ∧ (neigh H c).card = 2 ∧ (neigh H a).card = 2) ∨
      Parts H act p a)

def Dual (G : SimpleGraph V) (act : V → Prop) (p a : V) :=
  ∃ H ≤ G, Region H p a ∧ ∃ c, Inner p a c ∧ act c ∧ (neigh H c).card = 2

def Run (G : SimpleGraph V) (act : V → Prop) (p a : V) :=
  Single G act p a ∨ ((neigh G p).card = 3 ∧ Single G act a p) ∨ Dual G act p a

theorem Single.mono (h : Single H act p a) (hh : H ≤ G) : Single G act p a := by
  obtain ⟨J,hj,hJ⟩ := h
  exact ⟨J,hj.trans hh,hJ⟩

theorem Dual.mono (h : Dual H act p a) (hh : H ≤ G) : Dual G act p a := by
  obtain ⟨J,hj,hJ⟩ := h
  exact ⟨J,hj.trans hh,hJ⟩

theorem Three.base (hg : TwoConnected H) (h₂ : (neigh H c).card = 2) :
    ConnectedOn H univ 2 := by
  have h := card_lt_univ_of_notMem (s:=neigh H c) (x:=c) (by simp)
  have hn : 3 ≤ Fintype.card V := by omega
  exact Source.base (hg.connected hn) (hg.bridgeless hn)

theorem slice_single (h : Slice G p a U) (hg : TwoConnected G)
    (hc : c ∈ U) (h₂ : (neigh G c).card = 2)
    (hr : (neigh G a \ U).card = 1) (he : act c) : Single G act p a :=
  ⟨_,le_rfl,Three.base hg h₂,.inr ⟨U,h,⟨c,hc,he,h₂⟩,.inl hr⟩⟩

theorem slice_reduce (h : Slice G p a U)
    (hc : c ∈ U) (he : act c) (hc₂ : (neigh G c).card = 2)
    (h₃ : (neigh G a).card = 3)
    (hx : x ∉ U) (hadj : G.Adj a x) (hdel : TwoConnected (breakAt G a x)) :
    Single G act p a := by
  have hs := break_le G a x
  have hca := (h.inside _ hc).2
  have hcx : x ≠ c := ne_of_mem_of_not_mem hc hx |>.symm
  have hc' : (neigh (breakAt G a x) c).card = 2 := by
    rw [← Shore.singleton,Shore.away hadj hca hcx,Shore.singleton,hc₂]
  have ha' : (neigh (breakAt G a x) a).card = 2 := by
    rw [← Shore.singleton,Shore.ends hadj (by rwa [Shore.singleton])]
  exact ⟨_,hs,Three.base hdel hc',.inl ⟨c,h.inside _ hc,he,hc',ha'⟩⟩

end RedPlan

theorem red_single_rate {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k : C.Piece} {p q : ↥(fiber k)} (hne : p ≠ q)
    (h : RedPlan.Single (Contraction.inside k) (fun i => X.Active k i.val) p q) :
    RedWays X k p q := by
  obtain ⟨J,hj,hh,⟨c,hi,hc,hd⟩|hs⟩ := h
  · refine .inl ⟨c,⟨hi.1,hi.2,hc⟩,.inl ?_⟩
    rw [ite_eq_right hne]
    exact ⟨J,hj,hh,hd⟩
  exact .inr (.inr ⟨J,hj,hh,hs⟩)

theorem red_run_rate {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {k : C.Piece} {p q : ↥(fiber k)} (hne : p ≠ q)
    (h : RedPlan.Run (Contraction.inside k) (fun i => X.Active k i.val) p q) :
    RedWays X k p q ∨ ((neigh (Contraction.inside k) p).card = 3 ∧ RedWays X k q p) := by
  rcases h with h|⟨dp,h⟩|⟨J,hj,hr,c,hm,ha,hd⟩
  · exact .inl (red_single_rate hne h)
  · exact .inr ⟨dp,red_single_rate hne.symm h⟩
  exact .inl (.inr (.inl ⟨_,hj,hr,c,⟨hm.1,hm.2,ha⟩,.inl hd⟩))

end Poly.Layout.Physical
