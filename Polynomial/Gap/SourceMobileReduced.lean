import Gap.SourceMobileSingle
import Gap.RingShore

/-! If a bridgeless subgraph has a degree-two active source away
from the exits, the order rule remains available in any batch. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p q c : V} {L : Exterior X V D} {d e : D}

theorem mobile_reduced (hg : TwoConnected H) (hd : Subcubic H) (hle : H ≤ G)
    (h₂ : (neigh H c).card = 2) (hₐ : (neigh H q).card ≤ 2)
    (he : L.Effective c) (hc : Inner p q c) (hne : p ≠ q)
    (ha : Exit L q d) (hp : Exit L p e) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Quote G L p q d e)) := by
  have hl := card_lt_univ_of_notMem (s:=neigh H c) (x:=c) (by simp)
  have hn : 3 ≤ Fintype.card V := by omega
  have hh := Source.base (hg.connected hn) (hg.bridgeless hn)
  have hq := hh {q} q (mem_univ _) (mem_singleton_self _) p (mem_univ _) (by simp [hne])
  rw [Shore.singleton] at hq
  intro Y F fy dy ff A B y j hn hs ht
  have h : Relay L A B y j := ⟨ht,hn,hs⟩
  have hr : Realizable G (h.network p) p q (j d) (j e) :=
    .inl ((two_sites hg hd (h.effective he) h₂ (le_antisymm hₐ hq)
      hc.1 hc.2.symm hne.symm (h.exit ha) (h.exit hp)).mono hle)
  apply Program.map hr.postpone
  intro I f w U _ _ _
  exact h.quote I w U

theorem reduced_plan (hg : TwoConnected H) (hd : Subcubic H) (hle : H ≤ G)
    (h₂ : (neigh H c).card = 2) (hne : c ≠ p) :
    ∃ (E : Type) (_ : Fintype E) (A B : E → V) (f : V → ℕ), Plan G c p A B f := by
  obtain ⟨E,inst,A,B,f,hb,hadj,hf,hinc,_,hl,hu⟩ :=
    Terminal.orient hg hne h₂ (fun i _ => hd i)
  exact ⟨E,inst,A,B,f,hne,fun e => hle (hadj e),hb,hf,
    (hinc c).trans h₂.le,fun i => (hinc i).trans (hd i),hl,hu⟩

end Gap.Source

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}

def Prepared (X : Wiring C.packing G) (k : C.Piece) :=
  ∃ H ≤ inside k, TwoConnected H ∧ ∃ c : ↥(fiber k), c.val ∉ (X.outs k).image X.a ∧
    (neigh H c).card = 2 ∧ (X.face k).Effective c

lemma Prepared.closed (h : X.Prepared k) : X.Internal k := by
  obtain ⟨H,hh,hg,c,_,hc,he⟩ := h
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (neigh H c).card by omega)
  have hs : Subcubic C.packing := C.subcubic
  obtain ⟨E,f,A,B,g,hm⟩ := reduced_plan hg (Shore.down (hs.part _) hh) hh hc (mem_neigh.mp hp).ne
  exact @Source.Plan.mobile C.Piece ↥(fiber k) ↥X.labels E _ _ _ f _ (inside k) p c A B g (X.face k) hm he

lemma Prepared.two (h : X.Prepared k) (hd : X.Down k) (hu : (X.outs k).card = 2)
    (hs : X.Separate k) (ht : X.ThinPair k) : X.ReadyFare k ∅ (base k) := by
  obtain ⟨H,hh,hg,c,hn,hc,he⟩ := h
  obtain ⟨i,hi,ht⟩ := ht
  obtain ⟨j,hj⟩ := card_eq_one.mp (show ((X.outs k).erase i).card = 1 by
    rw [card_erase_of_mem hi,hu])
  have hout : X.outs k = {i,j} := by rw [← hj,insert_erase hi]
  have hj' : j ∈ X.outs k := by simp [hout]
  have hij : i ≠ j := by intro hij; simp [hout,hij] at hu
  let p : ↥(fiber k) := ⟨X.a i,(mem_filter.mp hi).2.1⟩
  let q : ↥(fiber k) := ⟨X.a j,(mem_filter.mp hj').2.1⟩
  have hq : (neigh H q).card ≤ 2 := by
    apply le_trans (card_le_card (show neigh H q ⊆ neigh (inside k) q from
      fun _ ht => mem_neigh.mpr (hh (mem_neigh.mp ht))))
    rw [X.vertex_measure k Subset.rfl]
    exact ht j hj' hij.symm
  have hv : Inner p q c :=
    ⟨fun h => hn (mem_image.mpr ⟨i,hi,congrArg Subtype.val h.symm⟩),
     fun h => hn (mem_image.mpr ⟨j,hj',congrArg Subtype.val h.symm⟩)⟩
  have hne : p ≠ q := fun h => hij (hs hi hj' (congrArg Subtype.val h))
  obtain ⟨e,rfl,hpe,_⟩ := X.face_exit hi
  obtain ⟨d,rfl,hqd,_⟩ := X.face_exit hj'
  have hsub : Subcubic C.packing := C.subcubic
  exact @fare_of_quote V _ _ G C X k p q d e hd hout rfl rfl hij
    (mobile_reduced (L:=X.face k) hg (Shore.down (hsub.part _) hh) hh hc hq he hv hne hqd hpe)

end Gap.Ear.Wiring
