import Poly.CutIdentity
import Poly.CutLeaf
/-! # Lifting child cuts to the parent -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
open Finset
variable {G : MGraph} {A T : Finset ℕ} {S : Ids} {k : ℕ}
variable {b : Bool} {x y : ℕ}

theorem Split.flank (h : Split G S) (b : Bool) : 2 ≤ (side G S b).length := by
  simp only [Split,good,decide_eq_true_eq] at h
  cases b <;> omega

theorem hub_in (h : Split G S) (b : Bool) : hub G S b ∈ Uset G S (!b) := by
  rw [Uset,List.mem_toFinset,hub]
  have := h.flank (!b)
  generalize side G S (!b) = l at *
  cases l with
  | nil => simp at this
  | cons a l => simp

theorem hub_out (h : Split G S) (b : Bool) : hub G S b ∉ Uset G S b :=
  (mem_sdiff.mp ((opposite_side G S b) ▸ hub_in h b)).2

theorem subset_U (hs : A ⊆ Uset G S b) : A ⊆ G.verts.toFinset := by
  intro i hi
  exact List.mem_toFinset.mpr (in_U.mp (hs hi)).1

theorem parent_proper (h : Split G S) (hs : A ⊆ Uset G S b) (ha : A.Nonempty) : Proper G A :=
  ⟨subset_U hs,ha,hub G S b,(in_U.mp (hub_in h b)).1,fun hh => hub_out h b (hs hh)⟩

theorem pair_shape (hp : pair G S) (b : Bool) :
    ∃ x y, pins G S b = [x,y] ∧ virtuals G S b = [(x,y)] := by
  have he : (cuts G S).length = 2 := beq_iff_eq.mp hp
  have key (l : List ℕ) (h : l.length = 2) : ∃ i j, l = [i,j] := by
    rcases l with _|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩ <;> simp_all
  obtain ⟨i,j,hh⟩ := key _ he
  exact ⟨pin G S b i,pin G S b j,by simp [pins,hh],by simp [virtuals,hp,hh]⟩

theorem kept_flip (hw : G.WF) (A : Finset ℕ) :
    cost (Uset G S b \ A) (kept G S b) = cost A (kept G S b) := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨hl,hr,_⟩ := kept_ok hw he
  simp only [fee,mem_sdiff,hl,hr,true_and,not_iff_not]

theorem pin_distinct (h : Kernel G) (hs : Split G S) (hp : pins G S b = [x,y]) : x ≠ y := by
  intro hxy
  subst y
  have hx : x ∈ Uset G S b := pins_ok h.wf (by simp [hp])
  have hn : 2 ≤ (Uset G S b).card := by rw [Uset,List.toFinset_card_of_nodup
    (show (side G S b).Nodup from h.wf.nodup.filter _)]; exact hs.flank b
  have hsub : ({x} : Finset ℕ) ⊆ Uset G S b := singleton_subset_iff.mpr hx
  have ha := account hsub
  rw [delta_singleton h.wf,h.cubic _ (in_U.mp hx).1,hp] at ha
  have hsu : Uset G S b \ {x} ⊆ Uset G S b := sdiff_subset
  have ht := h.strong _ (parent_proper hs hsu (by
    apply card_pos.mp;rw [card_sdiff_of_subset hsub,card_singleton];omega))
  rw [account hsu,kept_flip h.wf,hp] at ht
  simp [count] at ht ha
  omega

theorem virtual_cost (hn : ¬pair G S) (ha : hub G S b ∉ A) :
    cost A (virtuals G S b) = count A (pins G S b) := by
  simp only [virtuals,hn,Bool.false_eq_true,ite_false,cost,count,pins,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : pin G S b i ∈ A <;> simp [fee,ha,h]

theorem child_delta (A : Finset ℕ) (G : MGraph) (S : Ids) (b : Bool) :
    (delta (child G S b) A).card =
      cost A (kept G S b) + cost A (virtuals G S b) := by
  rw [delta_cost]
  simp [cost,child,kept,add_comm]

theorem shift (hs : Split G S) (ha : A ⊆ Uset G S b)
    (hp : ∀ x y, pins G S b = [x,y] → x ∈ A → y ∈ A → False) :
    (delta (child G S b) A).card = (delta G A).card := by
  rw [child_delta,account ha]
  apply congrArg (_ + ·)
  by_cases h : pair G S
  · obtain ⟨x,y,hx,hy⟩ := pair_shape h b
    have hh := hp x y hx
    rw [hx,hy]
    by_cases hx' : x ∈ A <;> by_cases hy' : y ∈ A <;>
      simp [count,cost,fee,hx',hy']
    tauto
  exact virtual_cost h (fun he => hub_out hs b (ha he))

end Poly.Cut
