import Poly.ParityRepair
import Poly.ListRoute

namespace Poly.Repair
open GraphicTSP GraphicTSP.MGraph GraphicTSP.Input GraphicTSP.PolyTime
open Poly.Block Gap.Labelled Finset
open Turing.MultiTapeTM ComputableInPolyTime

theorem along {H : MGraph} {S : H.Edge → Prop} (p : ℕ → Prop)
    (h : ∀ e, S e → (p (H.ends e).1 ↔ p (H.ends e).2))
    {i j} (hl : H.Linked S i j) : p i ↔ p j := by
  induction hl with
  | rel i j hij =>
    obtain ⟨e,he,heq⟩ := hij
    simpa [heq] using h e he
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def unpack (G : SimpleGraph (Fin n)) (m : (ofSimpleGraph G).Edge → ℕ) :=
  Gap.Labelled.matrix (leftEnd G) (rightEnd G) m

theorem unpack_tour {m : (ofSimpleGraph G).Edge → ℕ} (ht : (ofSimpleGraph G).IsTour m) :
    Gap.Tour G (unpack G m) := by
  refine ⟨matrix_symm _ _ _,?_,?_,?_⟩
  · intro i j hij
    unfold unpack Gap.Labelled.matrix
    apply sum_eq_zero
    intro e _
    have h := (ordered G e).2
    have h' := h.symm
    split_ifs <;> grind
  · intro v
    rw [unpack,matrix_degree _ _ _ (fun e => (ordered G e).2.ne),inc,sum_filter]
    have he := ht.1 v.val (List.mem_range.mpr v.isLt)
    have hi (e : (ofSimpleGraph G).Edge) :
        (ofSimpleGraph G).Incident e v.val ↔ leftEnd G e = v ∨ rightEnd G e = v := by
      rw [incident_iff,Fin.ext_iff,Fin.ext_iff]; rfl
    simpa only [degOf,hi] using he
  · intro S hs hn
    by_contra! hb
    have same (i j : Fin n) (h : 0 < unpack G m i j) (hi : i ∈ S) : j ∈ S := by
      by_contra hj
      have he := single_le_sum (f:=fun j => unpack G m i j) (fun _ _ => Nat.zero_le _)
        (mem_compl.mpr hj : j ∈ Sᶜ)
      have ho := single_le_sum (f:=fun i => ∑ j ∈ Sᶜ, unpack G m i j)
        (fun _ _ => Nat.zero_le _) hi
      exact (not_lt.mpr hb) ((h.trans_le he).trans_le ho)
    let p := fun x : ℕ => ∃ i ∈ S, i.val = x
    have hp (i : Fin n) : p i.val ↔ i ∈ S := by simp [p,Fin.val_inj]
    have he (e : (ofSimpleGraph G).Edge) (hm : 0 < m e) :
        p ((ofSimpleGraph G).ends e).1 ↔ p ((ofSimpleGraph G).ends e).2 := by
      change p (leftEnd G e).val ↔ p (rightEnd G e).val
      rw [hp,hp]
      have hpos := matrix_uses (leftEnd G) (rightEnd G) m e hm
      exact ⟨same _ _ hpos,same _ _ (by rw [unpack,matrix_symm]; exact hpos)⟩
    obtain ⟨i,hi⟩ := hs
    apply hn
    apply eq_univ_of_forall
    intro j
    have h := ht.2 i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)
    exact (hp j).mp ((along p he h).mp ((hp i).mpr hi))

theorem unpack_cost (m : (ofSimpleGraph G).Edge → ℕ) :
    Gap.length (unpack G m) = ((ofSimpleGraph G).size m : ℝ) := by
  rw [unpack,matrix_length,size,Nat.cast_sum]

end Poly.Repair
