import Poly.CoupleShore
import Poly.CouplePipeline

/-! # Reading the two used spokes directly from a contracted child -/
namespace Poly.Coupling.Source
open GraphicTSP Stack Stack.Bits Finset Poly.Cut
variable {G : MGraph} {S : Ids} {b : Bool} {x : List Bool}

theorem interior_hub (h : Cut.Kernel G) (hs : Split G S) (b : Bool) (x : List Bool) :
    interior G S b x (unitFee (Cut.hub G S b)) = 0 := by
  unfold interior
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have he := kept_ok (G:=G) (S:=S) (b:=b) h.wf (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have he₁ : (G.endsN i).1 ≠ Cut.hub G S b := fun heq => hub_out hs b (heq ▸ he.1)
  have he₂ : (G.endsN i).2 ≠ Cut.hub G S b := fun heq => hub_out hs b (heq ▸ he.2.1)
  simp [unitFee,he₁,he₂]

theorem hub_ok (h : Cut.Kernel G) (hs : Cut.Split G S) (hn : ¬ Cut.pair G S)
    (hx : Regular (Cut.child G S b) x) :
    Bits.read (List.range (Cut.front G S)) x = pairBits (omission (0,1) x) := by
  have hm := hx (Cut.hub G S b) (by simp [child,hn])
  rw [degree_marks (child_wf h hs b),marks_child,interior_hub h hs,add_zero] at hm
  have hl : (cuts G S).length = 3 := by
    simp only [Split,good,decide_eq_true_eq] at hs
    simp [pair] at hn
    omega
  have hcuts : ∃ i j k, cuts G S = [i,j,k] := by
    generalize cuts G S = l at *
    match l with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl
    | [i,j,k] => exact ⟨i,j,k,rfl⟩
  obtain ⟨i,j,k,he⟩ := hcuts
  have neq (l) (hu : l ∈ [i,j,k]) : pin G S b l ≠ Cut.hub G S b := by
    have hm : pin G S b l ∈ Uset G S b :=
      pins_ok h.wf (List.mem_map.mpr ⟨l,he.symm ▸ hu,rfl⟩)
    exact fun hh => hub_out hs b (hh ▸ hm)
  have hi := neq i (by simp)
  have hj := neq j (by simp)
  have hk := neq k (by simp)
  rw [front,ite_eq_right hn,hl]
  change [bit 0 x,bit 1 x,bit 2 x] = _
  simp [virtuals,hn,he,amount,show List.range 3 = [0,1,2] from rfl,
    unitFee,hi,hj,hk] at hm
  cases h₀ : bit 0 x <;> cases h₁ : bit 1 x <;> cases h₂ : bit 2 x <;>
    simp [h₀,h₁,h₂,omission] at hm ⊢ <;> decide

end Poly.Coupling.Source
