import Poly.EarPayFinal

namespace Poly.WheelTransport
open Gap Gap.Circle Gap.Ear Gap.Contraction Finset
open scoped Classical
variable {n : ℕ} {p a : Fin n}

def segment (p a : Fin n) := (arc p a).erase p
lemma sides (h : p ≠ a) {i : Fin n} (hp : i ≠ p) (ha : i ≠ a) :
    i ∈ segment p a ∨ i ∈ segment a p := by
  simp only [segment,mem_erase,arc_reverse h,hp,ha,true_and]
  tauto

lemma notEnds (h : p ≠ a) {i : Fin n} (hi : i ∈ segment p a) :
    i ≠ p ∧ i ≠ a := by
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
  exact ⟨h₁,fun he => arc_end h (he ▸ h₂)⟩

lemma seg_size (h : p ≠ a) : (segment p a).card + 1 = (arc p a).card := by
  have hh : p ∈ arc p a := (arc_reverse h.symm p).mpr (arc_end h.symm)
  exact card_erase_add_one hh

lemma constant_on (h : p ≠ a) (f : Fin n → Prop)
    (hc : ∀ i ∈ segment p a, finRotate _ i ∈ segment p a → (f i ↔ f (finRotate _ i))) :
    ∀ i ∈ segment p a, ∀ j ∈ segment p a, f i ↔ f j := by
  letI : NeZero n := ⟨by omega⟩
  let u (m : ℕ) (hm : m < n) := p + (⟨m,hm⟩ : Fin n)
  have hd (i : Fin n) : i ∈ segment p a ↔ 0 < (i-p).val ∧ (i-p).val < (a-p).val := by
    simp only [segment,mem_erase,offset_lt h,Fin.lt_def,offset_val]
    split_ifs <;> omega
  have hum (m : ℕ) (hm : m < (a-p).val) (hpos : 0 < m) :
      u m (by omega) ∈ segment p a := by
    rw [hd]
    simpa [u] using And.intro hpos hm
  have aux (m : ℕ) (hm : m < (a-p).val) (hpos : 0 < m) :
      f (u m (by omega)) ↔ f (u 1 (by omega)) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases e : m = 0
      · subst m; rfl
      have he : finRotate _ (u m (by omega)) = u (m+1) (by omega) := by
        unfold u
        rw [rotate_add]
        congr 1
        apply Fin.ext
        rw [Circle.step_val]
        simp only
        split <;> omega
      have h₀ := hum m (by omega) (by omega)
      have h₁ := hum (m+1) hm hpos
      rw [←he] at h₁ ⊢
      exact (hc _ h₀ h₁).symm.trans (ih (by omega) (by omega))
  have au (i) (hi : i ∈ segment p a) : f i ↔ f (u 1 (by omega)) := by
    obtain ⟨h₀,h₁⟩ := (hd i).mp hi
    simpa [u,add_comm] using aux _ h₁ h₀
  exact fun i hi j hj => (au i hi).trans (au j hj).symm

end Poly.WheelTransport
