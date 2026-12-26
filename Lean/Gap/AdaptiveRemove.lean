import Gap.AdaptiveForks
import Gap.ReplacementShore
import Gap.AdaptiveStrict

/-! Deleting a safe edge at an outlet preserves every two-edge
shore away from the outlet. The strict replacement bound applies
after deletion, even when the other outlet remains cubic. -/
noncomputable section
namespace Gap.Adaptive
open Finset Slots Shore Source Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p q a b : V} {S Z : Finset V}

def relabel (hz : Z ⊆ S) : ↥Z ≃ ↥(Blocks.shore S Z) where
  toFun i := ⟨⟨i.val,hz i.property⟩,Blocks.mem_shore.mpr i.property⟩
  invFun i := ⟨i.val.val,Blocks.mem_shore.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype V] in
lemma sub_strict {x y : ↥Z} (hz : Z ⊆ S) (h : Strict (Blocks.part G Z) x y) :
    Strict (Blocks.part (Blocks.part G S) (Blocks.shore S Z)) (relabel hz x) (relabel hz y) :=
  Replacement.transport_strict (G:=Blocks.part (Blocks.part G S) (Blocks.shore S Z))
    (s:=x) (t:=y) (relabel hz) h

lemma all_edges {x y : ↥S} (hs : d G S = 2) (hxy : x ≠ y)
    (ha : a ∉ S) (hb : b ∉ S) (hx : G.Adj a x.val) (hy : G.Adj b y.val) :
    ∀ i ∉ S, ∀ j ∈ S, G.Adj i j → (i = a ∧ j = x.val) ∨ (i = b ∧ j = y.val) := by
  let F := (S ×ˢ Sᶜ).filter (fun e => G.Adj e.1 e.2)
  have hf : F.card = 2 := by
    rw [← hs,d,cut]
    unfold F
    rw [card_filter,sum_product]
    rfl
  have hx' : (x.val,a) ∈ F := mem_filter.mpr
    ⟨mem_product.mpr ⟨x.property,mem_compl.mpr ha⟩,hx.symm⟩
  have hy' : (y.val,b) ∈ F := mem_filter.mpr
    ⟨mem_product.mpr ⟨y.property,mem_compl.mpr hb⟩,hy.symm⟩
  have hn : (x.val,a) ≠ (y.val,b) := fun h => hxy (Subtype.ext (congrArg Prod.fst h))
  have he : F = {(x.val,a),(y.val,b)} :=
    (eq_of_subset_of_card_le (insert_subset hx' (singleton_subset_iff.mpr hy')) (by simp [hf,hn])).symm
  intro i hi j hj hij
  have h : (j,i) ∈ F := mem_filter.mpr ⟨mem_product.mpr ⟨hj,mem_compl.mpr hi⟩,hij.symm⟩
  simp [he] at h
  tauto

lemma delete_strict {x y : ↥S} (h : Source.MinimalShore G S) (hd : Subcubic G)
    (hp : p ∉ S) (hq : q ∉ S) (hne : p ≠ q) (hc : (neigh G p).card = 3)
    (hr : Removable G p) (hxy : x ≠ y) (ha : a ∉ S) (hb : b ∉ S)
    (hx : G.Adj a x.val) (hy : G.Adj b y.val) (hs : Strict (Blocks.part G S) x y) :
    Strict G p q := by
  obtain ⟨u,he,hu⟩ := hr
  have hu' : u ∉ S := by
    intro hu'
    have ht := hu Sᶜ (mem_compl.mpr hp) (by simp [hu'])
    rw [Shore.flip,h.size] at ht
    contradiction
  let H := breakAt G p u
  have hl : H ≤ G := break_le _ _ _
  have hd' := down hd hl
  have hh : TwoConnected H := nonseparable (hu.delete h.base he) hd'
  have hc' : (neigh H p).card ≤ 2 := by
    rw [← Shore.singleton,show d H {p} = 2 from ends he (by rwa [Shore.singleton])]
  have hkeep (i j) (hj : j ∈ S) (hij : G.Adj i j) : H.Adj i j :=
    ⟨hij,fun hz => hu' (hz.2 ▸ hj),fun hz => hp (hz.2 ▸ hj)⟩
  have hh' : H.comap (Subtype.val : ↥S → V) = Blocks.part G S := by
    ext i j
    exact ⟨fun h => hl h, fun h => hkeep _ _ j.property h⟩
  have hm : Strict (H.comap (Subtype.val : ↥S → V)) x y := by rwa [hh']
  unfold Strict at hm
  rw [Fintype.card_coe] at hm
  obtain ⟨c,o,ht,ho,hcost⟩ := Replacement.shore hh hd' hne hc' S ha hb x.property y.property
    hp hq (Subtype.val_injective.ne hxy) (hkeep _ _ x.property hx) (hkeep _ _ y.property hy)
    (fun i hi j hj hij => all_edges h.size hxy ha hb hx hy i hi j hj (hl hij)) hm
  exact ⟨c,o,⟨ht.symm,fun i j h => ht.supp i j (fun he => h (hl he)),ht.even,ht.conn⟩,
    ⟨ho.symm,fun i j h => ho.supp i j (fun he => h (hl he)),ho.odd,ho.conn⟩,hcost⟩

end Gap.Adaptive
