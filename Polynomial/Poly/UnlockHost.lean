import Poly.UnlockStable
import Poly.UnlockPull
import Poly.SupportData
import Poly.BlockCapacity

/-! # Physical protected triples transfer to the *computed* suppression -/
namespace Poly.Unlock
open Finset Gap Gap.Slots Gap.Shore GraphicTSP
open Poly.Cut Poly.Coupling.Source Poly.Coupling.Physical
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n} {A : Finset (Fin n)}

theorem unit (hb : ConnectedOn G univ 2) :
    Feasible G (fun i j => (m G i j : ℝ)) := by
  refine ⟨fun i j => by simp [m,G.adj_comm i j],fun _ _ => Nat.cast_nonneg _,
    fun i j h => by simp [m,h],?_⟩
  rintro S ⟨i,hi⟩ hs
  obtain ⟨j,hj⟩ := show ∃ j, j ∉ S from by by_contra! hh; exact hs (eq_univ_of_forall hh)
  have he := hb _ i (mem_univ _) hi j (mem_univ _) hj
  unfold d cut at he
  unfold cut
  simpa only [Nat.cast_sum,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr he

theorem record_cut (hb : ConnectedOn G univ 2) (S : Finset ℕ) :
    (delta (ofSimpleGraph G) S).card = d G (Support.restrict n S) := by
  have hh := (labels G).cross (unit hb) (Support.restrict n S)
  have hl : ((delta (ofSimpleGraph G) S).card : ℝ) =
      Gap.cut (fun i j => (m G i j : ℝ)) (Support.restrict n S) := by
    rw [← hh,delta,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro e _
    have he := (labels G).valid e
    simp only [m,he,ite_true,Support.restrict_mem]
    change _ = if ((ofSimpleGraph G).ends e).1 ∈ S ↔ ((ofSimpleGraph G).ends e).2 ∈ S
      then 0 else (↑(1:ℕ) : ℝ)
    split_ifs <;> norm_num
  unfold d
  unfold cut at *
  apply Nat.cast_injective (R:=ℝ)
  simpa only [Nat.cast_sum] using hl

theorem record_degree (hb : ConnectedOn G univ 2) (v : Fin n) :
    (ofSimpleGraph G).deg v.val = (neigh G v).card := by
  rw [← delta_singleton (wf_ofSimpleGraph G),record_cut hb,
    show Support.restrict n {v.val} = {v} by ext; simp [Fin.val_inj],Shore.singleton]

theorem record_body (hb : ConnectedOn G univ 2) (hd : Subcubic G)
    (ht : p ≠ q) : Suppress.Body (ofSimpleGraph G) := by
  have hw := wf_ofSimpleGraph G
  refine ⟨hw,?_,?_,Suppress.order_of_two hw (List.mem_range.mpr p.isLt)
    (List.mem_range.mpr q.isLt) (fun hh => ht (Fin.ext hh))⟩
  · intro S hs
    rw [record_cut hb]
    obtain ⟨⟨i,hi⟩,ho⟩ := Support.proper (n:=n) rfl hs
    obtain ⟨j,hj⟩ := show ∃ j, j ∉ Support.restrict n S from by by_contra! hh; exact ho (eq_univ_of_forall hh)
    exact hb _ i (mem_univ _) hi j (mem_univ _) hj
  intro v hv
  let i : Fin n := ⟨v,List.mem_range.mp hv⟩
  exact (record_degree hb i).trans_le (hd i)

theorem protection (hb : ConnectedOn G univ 2) (hd : Subcubic G)
    (ht : p ≠ q) (hp : (neigh G p).card = 2) (hq : (neigh G q).card = 2)
    (ha : 3 ≤ A.card) (h : Adaptive.Protected G p q A) :
    Marked (ofSimpleGraph G) p.val q.val (A.image Fin.val) := by
  have body := record_body hb hd ht
  refine ⟨body,List.mem_range.mpr p.isLt,List.mem_range.mpr q.isLt,
    fun he => ht (Fin.ext he),(record_degree hb _).trans hp,(record_degree hb _).trans hq,
    by rw [card_image_of_injective _ Fin.val_injective];exact ha,?_,?_⟩
  · intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact List.mem_toFinset.mpr (List.mem_range.mpr v.isLt)
  intro S i hi j hj hi' hj'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hj
  let U := Support.restrict n S
  have hu : a ∈ U := (Support.restrict_mem S a).mpr hi'
  have hv : b ∉ U := mt (Support.restrict_mem S b).mp hj'
  rw [extra,record_cut hb,fee]
  split
  · next he =>
      rw [zero_add]
      exact h U (by simp only [U,Support.restrict_mem];tauto) a ha b hb' hu hv
  have := hb U a (mem_univ _) hu b (mem_univ _) hv
  change 3 ≤ 1 + d G U
  omega

theorem protected_duo (hb : ConnectedOn G univ 2) (hd : Subcubic G) (ht : p ≠ q)
    (hp : (neigh G p).card = 2) (hq : (neigh G q).card = 2)
    (ha : 3 ≤ A.card) (h : Adaptive.Protected G p q A) :
    let H := ofSimpleGraph G
    ∃ a b, Suppress.duo (H,p.val,q.val) = some (a,b) ∧ a.1 = false ∧ b.1 = true ∧
      Accept H (fun i => terminals i p.val q.val) a ∧
      Accept H (fun i => terminals i p.val q.val) b ∧
      a.2.sum + 2*b.2.sum + 6 ≤ 4*n := by
  have hx := protection hb hd ht hp hq ha h
  have hc : (ofSimpleGraph G).IsConnected :=
    hx.body.strong.connected hx.body.wf (B:=∅) (by simp) (by simp)
  simpa only [card_ofSimpleGraph] using
    Suppress.duo_computed hx.body.wf hc hx.completion.1 hx.completion.2

end Poly.Unlock
