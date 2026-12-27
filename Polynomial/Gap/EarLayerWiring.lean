import Gap.EarLayerNumber

/-! # Transferring a local bypass and degree bounds to the physical wiring -/
noncomputable section
namespace Gap.Ear.Layer.Frame
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} [Fintype W] [Fintype J] {P : Plan L K D side A F r} (Y : Frame P W J)

lemma has_label {x : E} (h : x ∈ Y.labels) : ∃ i, Y.edge i = x := by
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  exact ⟨i,hi⟩

end Gap.Ear.Layer.Frame
namespace Gap.Ear.Wiring
open Finset Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K T U D : Finset C.Piece} {side : Edge C.packing G → Bool} {B J : Finset (Edge C.packing G)}
  {old new : Requests C.Piece (Edge C.packing G)}


def GoodAt (k : C.Piece) :=
  X.Down k ∧ 1 ≤ (X.outs k).card ∧ (X.outs k).card ≤ 2 ∧
  ((X.outs k).card = 2 →
    Layer.Frame.costly C.exterior (prescribed C.packing) C.mandatory k →
    X.Through k ∨ (¬C.Ordinary k ∧ ¬Contraction.Plain k ∧ X.Separate k))

def GoodGroup (U : Finset C.Piece) :=
  ∃ S ⊆ U, X.Paid S ∧ ∀ k ∈ U, k ∉ S → X.GoodAt k

variable {W E : Type} [Fintype W] [Fintype E] {r : C.Piece}
  {P : Layer.Plan C.exterior K D side C.mandatory (prescribed C.packing) r}
  (Y : Layer.Frame P W E)

lemma frame_group (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hD : D ⊆ K) (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T)
    (hc : X.Control Y.used Y.labels)
    (hd : ∀ i, X.rank (Y.stop i) < X.rank (Y.start i)) : X.GoodGroup Y.used := by
  let d (i : Y.Index) : ↥X.labels := ⟨Y.edge i,hc.1 (Y.edge_mem i)⟩
  let w (i : Y.Index) : X.Wire := .inr (d i)
  have he (i : Y.Index) : part C.packing (X.a (w i)) = Y.start i ∧ part C.packing (X.b (w i)) = Y.stop i :=
    X.external _ (Y.joins_edge i) (hd i)
  have mem (x) (hx : x ∈ Y.used) (e) : e ∈ X.outs x ↔ ∃ i, w i = e ∧ Y.start i = x := by
    constructor
    · intro h
      obtain ⟨b,rfl,hb⟩ := X.outgoing_label _ h
      obtain ⟨i,hi⟩ := Y.has_label (hc.2 b (by rw [hb];exact hx))
      have hw : w i = .inr b := congrArg Sum.inr (Subtype.ext hi)
      exact ⟨_,hw,(he i).1.symm.trans (by rw [hw];exact hb)⟩
    rintro ⟨i,rfl,rfl⟩
    exact (X.outgoing_iff _).mpr (he i).1
  refine ⟨∅,empty_subset _,X.paid_of (by simp),?_⟩
  intro k hm _
  let u : ↥D := ⟨k,Y.used_sub hm⟩
  obtain ⟨e,he'⟩ := Y.below u hm
  have he₀ : w e ∈ X.outs k := (mem _ hm _).mpr ⟨e,rfl,he'⟩
  refine ⟨?_,card_pos.mpr ⟨_,he₀⟩,?_,?_⟩
  · intro f ha hb
    obtain ⟨i,rfl,_⟩ := (mem _ hm f).mp (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
    unfold level
    rw [(he i).1,(he i).2]
    exact hd i
  · have h1 : ((X.outs k).erase (w e)).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨i,rfl,hi⟩ := (mem _ hm a).mp (mem_erase.mp ha).2
      obtain ⟨j,rfl,hj⟩ := (mem _ hm b).mp (mem_erase.mp hb).2
      exact congrArg w (Y.two e i j u he' hi hj (fun h => (mem_erase.mp ha).1 (congrArg w h.symm))
        (fun h => (mem_erase.mp hb).1 (congrArg w h.symm)))
    rw [card_erase_of_mem he₀] at h1
    omega
  intro h2 hcost
  have hn : 0 < ((X.outs k).erase (w e)).card := by rw [card_erase_of_mem he₀,h2];decide
  obtain ⟨f,hf⟩ := card_pos.mp hn
  obtain ⟨j,rfl,hj⟩ := (mem _ hm f).mp (mem_erase.mp hf).2
  have hkept := Y.pair_kept e j (fun h => (mem_erase.mp hf).1 (congrArg w h.symm)) u he' hj
  obtain ⟨a,b,ha,hb,ht⟩ := Y.bypass_pair hk hD hp hy hc.1 u hkept hcost
  left
  refine ⟨d a,d b,(he a).1.trans ha,(he b).2.trans hb,?_⟩
  change X.Away k (part C.packing (X.b (w a))) (part C.packing (X.a (w b)))
  rw [(he a).2,(he b).1]
  intro S hS
  exact ht (· ∈ S) (fun a ha => hS ⟨a,ha⟩)

end Gap.Ear.Wiring
