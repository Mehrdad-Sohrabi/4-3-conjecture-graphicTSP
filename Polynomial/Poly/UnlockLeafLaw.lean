import Poly.UnlockLeafGlue
import Poly.UnlockLeafBasis

/-! # Priced physical rows for the overlapping leaf construction -/
namespace Poly.Unlock.Bud
open GraphicTSP Finset Gap Gap.Shore Gap.Slots Gap.Source Gap.Source.Leaf Gap.Replacement Gap.Blocks
open Poly.Unlock.Seam Poly.Block Poly.Trim Poly.Repair
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n m : ℕ} {r a c x : V} {Y : Finset V}

omit [Fintype V] in
theorem pull_link (f : Fin n ≃ V) (r c : V) (M : Fin n → Fin n → ℕ) (k : ℕ) :
    link (transport f M) r c k = transport f (link M (f.symm r) (f.symm c) k) := by
  funext i j
  simp [link,transport]

theorem pull (f : Fin n ≃ V) {M : Fin n → Fin n → ℕ} {k : ℕ} {b : Bool}
    (h : ExteriorState (G.comap f) (f.symm r) (f.symm c) (f.symm r) (f.symm a) M k b) :
    ExteriorState G r c r a (transport f M) k b := by
  refine ⟨⟨fun i j => h.1.symm _ _,?_,?_,h.1.cap⟩,?_,?_⟩
  · intro i j hi
    exact h.1.supp _ _ (by simpa)
  · intro S hs hn
    rw [pull_link]
    unfold transport
    rw [relabel_cut]
    exact h.1.conn _ hs.map (relabel_proper _ hn)
  · intro he i
    rw [pull_link,transport_deg]
    exact h.2.1 he _
  intro he i
  rw [pull_link,transport_deg,h.2.2 he]
  simp

variable (h : Leaf G r c x Y)
    (f : Fin n ≃ ↥Yᶜ) (g : Fin m ≃ ↥(insert r Y)) (B : Trim.Pair)

noncomputable def inserted (X : SimpleGraph (Fin n)) (c x : V) (z : Order.Row) :=
  glue (transport f (body X z))
    (chooseState (back g B.1) (back g B.2) (times z)) c x (times z)

theorem account {J : Type} [Fintype J] (w : J → ℝ) (k : J → ℕ) (T L : J → ℝ)
    (C D : ℝ) (h₁ : ∑ j, w j = 1) (h₂ : (∑ j, if k j = 1 then w j else 0) = 2/3)
    (h₃ : ∀ j, T j = L j + if k j = 1 then D else C) :
    ∑ j, w j * (3 * T j) = (∑ j, w j * (3 * L j)) + (C + 2 * D) := by
  have he : C + 2 * D = (∑ j, w j) * (3 * C) +
      (∑ j, if k j = 1 then w j else 0) * (3 * (D - C)) := by rw [h₁,h₂];ring
  rw [he,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [h₃]
  by_cases h' : k j = 1 <;> simp [h'] <;> ring

theorem order_eq (hr : r ∉ Y) (f : Fin n ≃ ↥Yᶜ) :
    (Fintype.card ↥(insert r Y) : ℝ) + Fintype.card (Fin n) =
      Fintype.card V + (1 : ℝ) := by
  rw [Fintype.card_congr f]
  norm_cast
  rw [Fintype.card_coe,Fintype.card_coe,card_insert_of_notMem hr,card_compl]
  have := card_le_univ Y
  omega

theorem leaves (hg : TwoConnected G) (hd : Subcubic G) (ha : a ∉ Y) (hne : r ≠ a)
    (hb : Table g (part G (insert r Y)) (port r Y) h.tip B) :
    let X := (part G Yᶜ).comap f
    let s := f.symm h.top
    let l := Order.roll (route X s (f.symm ⟨a,mem_compl.mpr ha⟩) s (f.symm h.start))
    ∃ z ∈ l, ∃ y ∈ l,
      Tour G (inserted f g B X c x z) ∧ OpenTour G r a (inserted f g B X c x y) ∧
      Gap.length (inserted f g B X c x z) + 2*Gap.length (inserted f g B X c x y) + 6 ≤
        4*(Fintype.card V:ℝ) := by
  let X := (part G Yᶜ).comap f
  let s := f.symm h.top
  let q : ↥Yᶜ := ⟨a,mem_compl.mpr ha⟩
  let t := f.symm q
  let d := f.symm h.start
  have hxy (i j) : (h.outside.comap f).Adj i j ↔ X.Adj i j ∨ (i = s ∧ j = d) ∨ (i = d ∧ j = s) := by
    simp only [X,s,d,Equiv.eq_symm_apply,Subtype.ext_iff]
    rfl
  have hm : ¬ X.Adj s d := by
    simp only [X,s,d,SimpleGraph.comap_adj,f.apply_symm_apply]
    exact h.missing
  have hst : s ≠ t := f.symm.injective.ne (fun he => hne (congrArg Subtype.val he))
  have hh := basis hxy hm (two_comap f (h.outer_two hg)) (Seam.sub_names f (h.outer_subcubic hd))
    hst (by rw [Seam.deg_names,show s = f.symm h.top from rfl,f.apply_symm_apply,h.top_degree])
  let e := number X s d
  let R := Order.base e s t
  let p := Kernel.weight (Order.label R)
  let F := Order.gen R
  let K := fun i => times (F i)
  let T := fun i => inserted f g B X c x (F i)
  have hp := Order.pricing e hh
  have ho (i) : ExteriorState (part G Yᶜ) h.top h.start h.top q
      (transport f (body X (F i))) (K i) (F i).1 :=
    pull f (exterior _ (hp.valid i) (hp.cap i none))
  obtain ⟨hc,hu,hcost⟩ := hb
  obtain ⟨i,j,h₁,h₂,hl⟩ := Terminal.best_states p (fun i => (F i).1)
    (fun i => Gap.length (T i)) hp.pos hp.total hp.open_prob
  refine ⟨F i,Order.gen_mem R _,F j,Order.gen_mem R _,
    closed h (ho i).1 (state_choice hc hu _) ((ho i).2.1 h₁),
    opened h ha (ho j).1 (state_choice hc hu _) ?_,?_⟩
  · intro w
    rw [(ho j).2.2 h₂];exact or_congr Iff.rfl Subtype.ext_iff
  have hprice : (∑ j, p j * (3 * Gap.length (T j))) =
      (∑ j, p j * (3 * Gap.length (Order.decoded e (F j)))) +
      (Gap.length (back g B.1) + 2 * Gap.length (back g B.2)) := by
    apply account p K (fun j => Gap.length (T j))
      (fun j => Gap.length (Order.decoded e (F j))) _ _ hp.total (hp.single none)
    intro j
    unfold T inserted K
    rw [h.price,pull_link,transport_length,read_body]
    by_cases h' : times (F j) = 1 <;> simp only [chooseState,h',ite_true,ite_false] <;> rfl
  have hn := order_eq h.endpt f
  have hh' : (∑ j, p j * (3 * Gap.length (Order.decoded e (F j)))) ≤
      4 * ((Fintype.card (Fin n):ℝ) - 1) := hp.price
  change Gap.length (T i) + 2 * Gap.length (T j) + 6 ≤ _
  linarith only [hl,hprice,hn,hcost,hh']

end Poly.Unlock.Bud
