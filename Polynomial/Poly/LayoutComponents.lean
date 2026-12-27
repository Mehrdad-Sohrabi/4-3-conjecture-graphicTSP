import Poly.LayoutExterior

/-! # Deterministic selection of an unreached component on member names -/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Ear GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

variable {V : Type} [Fintype V] {I : V → ℕ} {vs s : List ℕ} {A : Rows} {H : SimpleGraph V}

structure Read (I : V → ℕ) (vs : List ℕ) (A : Rows) (H : SimpleGraph V) : Prop where
  inj : Function.Injective I
  names : ∀ i, i ∈ vs ↔ ∃ v, I v = i
  adj : ∀ u v, I v ∈ row A (I u) ↔ H.Adj u v

def decode (I : V → ℕ) (s : List ℕ) : Finset V := univ.filter fun v => I v ∈ s

@[simp] theorem in_decode {v : V} : v ∈ decode I s ↔ I v ∈ s := by simp [decode]

theorem Read.named (h : Read I vs A H) (v) : I v ∈ vs := (h.names _).mpr ⟨v,rfl⟩

theorem Read.top (h : Read I vs A H) : decode I vs = univ := by
  ext v
  exact iff_of_true (in_decode.mpr (h.named v)) (mem_univ _)

def component (A : Rows) (s : List ℕ) (v : ℕ) := reachIn ((A,v),s)

@[fun_prop] theorem component_time {α : Type} {e : α ↪ List Bool}
    {a : α → Rows} {b : α → List ℕ} {i : α → ℕ}
    (ha : ComputableInPolyTime a e ER) (hb : ComputableInPolyTime b e EL)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun p => component (a p) (b p) (i p)) e EL :=
  reachIn_time.comp ((ha.prod hi).prod hb)

theorem component_sub {x : ℕ} : component A s x ⊆ s :=
  sound (p:=((A,x),s)) (· ∈ s) (fun _ h _ => h) (fun _ h _ _ _ => h)

theorem comp_self {x : ℕ} (hx : x ∈ s) : x ∈ component A s x := closed hx (.inl rfl)

namespace Read
variable (h : Read I vs A H) {x y : V}
include h

theorem component_step (hs : I y ∈ s) (ha : H.Adj x y) {i : ℕ}
    (hx : I x ∈ component A s i) : I y ∈ component A s i :=
  closed hs (.inr ⟨_,hx,(h.adj _ _).mpr ha⟩)

theorem propagate (hs : s ⊆ vs) (P : V → Prop) (hx : P x)
    (step : ∀ i ∈ decode I s, ∀ j ∈ decode I s, H.Adj i j → P i → P j)
    (hy : I y ∈ component A s (I x)) : P y := by
  have hh := sound (p:=((A,I x),s))
    (fun a => ∃ v : V, I v = a ∧ v ∈ decode I s ∧ P v)
    (fun _ ha he => ⟨x,he.symm,in_decode.mpr (by rw [← show _ = I x from he];exact ha),hx⟩)
    (by
      rintro a ha _ ⟨u,rfl,hu,hp⟩ hadj
      obtain ⟨v,rfl⟩ := (h.names _).mp (hs ha)
      exact ⟨v,rfl,in_decode.mpr ha,step _ hu _ (in_decode.mpr ha) ((h.adj u v).mp hadj) hp⟩)
    _ hy
  obtain ⟨v,he,_,hv⟩ := hh
  exact h.inj he ▸ hv

theorem symmetric (hs : s ⊆ vs) (_hx : I x ∈ s) (hy : I y ∈ component A s (I x)) :
    I x ∈ component A s (I y) := by
  have hh := h.propagate hs (fun z => I z ∈ component A s (I y) → I x ∈ component A s (I y))
    (fun hh => hh) (fun i hi _ _ he f hz =>
      f (h.component_step (in_decode.mp hi) he.symm hz)) hy
  exact hh (comp_self (component_sub hy))

theorem transitive (hs : s ⊆ vs) {z : V} (hy : I y ∈ component A s (I x))
    (hz : I z ∈ component A s (I y)) : I z ∈ component A s (I x) :=
  h.propagate hs (fun v => I v ∈ component A s (I x)) hy
    (fun _ _ _ hv he hu => h.component_step (in_decode.mp hv) he hu) hz

theorem private_component [DecidableEq V] (hs : s ⊆ vs) (hx : I x ∈ s) :
    Private H (decode I s)ᶜ (decode I (component A s (I x))) := by
  refine ⟨fun _ hv => notMem_compl.mpr (in_decode.mpr (component_sub (in_decode.mp hv))),?_,?_⟩
  · intro i hi j he
    by_cases hj : I j ∈ s
    · exact .inr (in_decode.mpr (h.component_step hj he (in_decode.mp hi)))
    exact .inl (mem_compl.mpr (mt in_decode.mp hj))
  intro S
  rintro ⟨i,hi,hi'⟩ ⟨j,hj,hj'⟩
  by_contra! hn
  have hix := h.symmetric hs hx (in_decode.mp hi)
  have hij := h.transitive hs hix (in_decode.mp hj)
  have hh := h.propagate hs (fun v => I v ∈ component A s (I x) ∧ v ∈ S)
    ⟨in_decode.mp hi,hi'⟩ (by
      intro u _ v hv he hu
      have hh := h.component_step (in_decode.mp hv) he hu.1
      exact ⟨hh,by_contra fun hn' => hn u (in_decode.mpr hu.1) hu.2 v (in_decode.mpr hh) hn' he⟩) hij
  exact hj' hh.2

end Read

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

theorem host_read (h : Recorded d C) :
    Read (name d C) (pieces d) (Layout.host (graphInput G,d)) (Separation.graph C.exterior) := by
  refine ⟨name_inj h,fun _ => mem_pieces h,?_⟩
  intro k l
  rw [host_mem h]
  refine ⟨host_adj,?_⟩
  rintro ⟨hne,z,⟨hk,hl⟩|⟨hl,hk⟩⟩
  · exact ⟨hne,_,_,hk,hl,z.property.1⟩
  exact ⟨hne,_,_,hk,hl,z.property.1.symm⟩

theorem forest_read (h : Recorded d C) :
    Read (name d C) (pieces d) (forest d) (prescribed C.packing) :=
  ⟨name_inj h,fun _ => mem_pieces h,forest_mem h⟩

end Poly.Layout
