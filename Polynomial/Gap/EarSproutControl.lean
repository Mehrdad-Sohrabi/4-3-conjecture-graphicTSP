import Gap.EarSproutRun

/-! # Identifying the wires of an augmented block -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Contraction Accounts Sprout
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G}
  {K T U D : Finset C.Piece} {side : Edge C.packing G → Bool} {B J : Finset (Edge C.packing G)}
  {old new : Requests C.Piece (Edge C.packing G)}
  {W E : Type} [Fintype W] [Fintype E] {r o k : C.Piece}
  {P : Layer.Plan C.exterior K D side (rooted C o) (prescribed C.packing) r}
  {Y : Layer.Frame P W E}

def canExtend (C : Cover G) (k : C.Piece) (e : Edge C.packing G) :=
  ¬Contraction.Plain k ∧ C.packing.Adj e.val.1 e.val.2

def Settled (X : Wiring C.packing G) (k : C.Piece) :=
  (X.GoodAt k ∧ (¬Contraction.Plain k → (X.outs k).card = 2 → X.Through k ∨ X.Separate k)) ∨
    X.ProtectedTriple k

structure Branching (X : Wiring C.packing G) (Y : Layer.Frame P W E) (U : Finset C.Piece)
    (B : Finset (Edge C.packing G)) : Prop where
  sub : D ⊆ K
  extra : Sprout.Extra Y C.mixed (canExtend C) U B X.rank
  control : X.Control U B

namespace Branching
variable (M : X.Branching Y U B)

def wire (u : Y.Index) : X.Wire :=
  .inr ⟨Y.edge u,M.control.1 (M.extra.keeps (Y.edge_mem u))⟩

include M
lemma inj : Function.Injective M.wire := by
  intro i j h
  unfold wire at h
  have h₁ := congrArg Subtype.val (Sum.inr.inj h)
  exact Y.edge_inj h₁

lemma located (u : Y.Index) : C.owner (X.a (M.wire u)) = Y.start u ∧ C.owner (X.b (M.wire u)) = Y.stop u :=
  X.external _ (Y.joins_edge u) (Sprout.original M.extra M.sub u)

lemma out {u : Y.Index} (hu : Y.start u = k) : M.wire u ∈ X.outs k :=
  (X.outgoing_iff _).mpr ((M.located u).1.trans hu)

lemma all_out (hk : k ∈ U) {e : X.Wire} (he : e ∈ X.outs k) :
    ∃ d : ↥X.labels, e = .inr d ∧ d.val ∈ B ∧ Leads C.exterior X.rank d.val k := by
  obtain ⟨d,rfl,hd⟩ := X.outgoing_label k he
  have hm := M.control.2 d (hd.symm ▸ hk)
  obtain ⟨v,_,w,hj,hw⟩ := M.extra.up _ hm
  have hv := (X.external d.property hj hw).1
  exact ⟨d,rfl,hm,(hv.symm.trans hd) ▸ (show Leads C.exterior X.rank d.val v from ⟨_,hj,hw⟩)⟩

lemma down (hk : k ∈ U) : X.Down k := by
  intro e ha hb
  obtain ⟨d,rfl,_,w,hj,hw⟩ := M.all_out hk (e:=e) (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
  obtain ⟨hx,hy⟩ := X.external d.property hj hw
  change X.rank (part C.packing (X.stop d)) < X.rank (part C.packing (X.start d))
  rw [hx,hy];exact hw

lemma goes {d : Edge C.packing G} (hd : d ∈ B) (hh : Leads C.exterior X.rank d k) :
    Sum.inr (⟨d,M.control.1 hd⟩ : ↥X.labels) ∈ X.outs k := by
  obtain ⟨w,hj,hw⟩ := hh
  exact (X.outgoing_iff _).mpr (X.external _ hj hw).1

lemma outlet (hk : k ∈ U) : X.Outlet k := by
  obtain ⟨d,hd,hh⟩ := has_exit M.extra M.sub k hk
  exact ⟨M.down hk,card_pos.mpr ⟨_,M.goes hd hh⟩⟩

lemma base_wire {d : ↥X.labels} (hd : d.val ∈ Y.labels) (hh : Leads C.exterior X.rank d.val k) :
    ∃ u, M.wire u = .inr d ∧ Y.start u = k := by
  obtain ⟨u,hu,he⟩ := starts M.extra M.sub hd hh
  exact ⟨u,congrArg Sum.inr (Subtype.ext hu),he⟩

lemma remote (hk : k ∈ U) (hn : k ∉ Y.used) : X.Settled k := by
  have unique (d) (hd : Leads C.exterior X.rank d k) : d ∉ Y.labels := by
    intro hm
    obtain ⟨u,_,hu⟩ := starts M.extra M.sub hm hd
    exact hn (hu ▸ Y.start_used _)
  have h : (X.outs k).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro e he f hf
    obtain ⟨d,rfl,hd,hh⟩ := M.all_out hk he
    obtain ⟨c,rfl,hc,ht⟩ := M.all_out hk hf
    exact congrArg Sum.inr (Subtype.ext (M.extra.unique k _ hd (unique _ hh) hh _ hc (unique _ ht) ht))
  exact .inl ⟨⟨M.down hk,(M.outlet hk).2,by omega,by intros;omega⟩,by intros;omega⟩

end Branching
end Gap.Ear.Wiring
