import Gap.EarSproutMarked

/-! # Original exits on an unaugmented member of an enlarged frame -/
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

namespace Branching
variable (M : X.Branching Y U B)
include M

lemma inherited (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hp : Prior C.exterior T X.labels) (hy : ∃ y, y ∉ T)
    (hm : k ∈ Y.used) (hn : ∀ d ∈ B, Leads C.exterior X.rank d k → d ∈ Y.labels) :
    X.RootedAt o k := by
  let d (i : Y.Index) : ↥X.labels := ⟨Y.edge i,M.control.1 (M.extra.keeps (Y.edge_mem i))⟩
  let w (i : Y.Index) : X.Wire := .inr (d i)
  have he (i : Y.Index) : part C.packing (X.a (w i)) = Y.start i ∧ part C.packing (X.b (w i)) = Y.stop i :=
    M.located i
  have mem (e) : e ∈ X.outs k ↔ ∃ i, w i = e ∧ Y.start i = k := by
    constructor
    · intro h
      obtain ⟨a,rfl,ha,hh⟩ := M.all_out (M.extra.grows hm) h
      exact M.base_wire (hn _ ha hh) hh
    rintro ⟨i,rfl,hi⟩
    exact M.out hi
  let u : ↥D := ⟨k,Y.used_sub hm⟩
  obtain ⟨e,he'⟩ := Y.below u hm
  have he₀ : w e ∈ X.outs k := (mem _).mpr ⟨e,rfl,he'⟩
  refine ⟨M.down (M.extra.grows hm),card_pos.mpr ⟨_,he₀⟩,?_,?_⟩
  · have h1 : ((X.outs k).erase (w e)).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨i,rfl,hi⟩ := (mem a).mp (mem_erase.mp ha).2
      obtain ⟨j,rfl,hj⟩ := (mem b).mp (mem_erase.mp hb).2
      exact congrArg w (Y.two e i j u he' hi hj (fun h => (mem_erase.mp ha).1 (congrArg w h.symm))
        (fun h => (mem_erase.mp hb).1 (congrArg w h.symm)))
    rw [card_erase_of_mem he₀] at h1
    omega
  intro h2 hcost
  have hn : 0 < ((X.outs k).erase (w e)).card := by rw [card_erase_of_mem he₀,h2];decide
  obtain ⟨f,hf⟩ := card_pos.mp hn
  obtain ⟨j,rfl,hj⟩ := (mem f).mp (mem_erase.mp hf).2
  have hkept := Y.pair_kept e j (fun h => (mem_erase.mp hf).1 (congrArg w h.symm)) u he' hj
  obtain ⟨a,b,ha,hb,ht⟩ := Y.bypass_pair hk M.sub hp hy (M.extra.keeps.trans M.control.1) u hkept hcost
  left
  refine ⟨d a,d b,(he a).1.trans ha,(he b).2.trans hb,?_⟩
  change X.Away k (part C.packing (X.b (w a))) (part C.packing (X.a (w b)))
  rw [(he a).2,(he b).1]
  intro S hS
  exact ht (· ∈ S) (fun a ha => hS ⟨a,ha⟩)


end Branching
end Gap.Ear.Wiring
