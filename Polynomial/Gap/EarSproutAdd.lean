import Gap.EarSproutOrder

/-! # Recovering solidity and acyclicity when a source grows an arm -/
noncomputable section
namespace Gap.Ear.Sprout
open Finset Links Separation
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E}
  {K D U A : Finset V} {B F : Finset E} {i x y z : V} {e : E} {g h : V → ℕ}

def SourceAt (L : Ends V E) (F : Finset E) (g : V → ℕ) (i : V) :=
  ∀ d ∈ F, ∀ v, L.joins d v i → ¬g i < g v

namespace Path
variable (p : Path L K D U i x A B) (hi : i ∈ U)
    (hU : U ⊆ D) (hD : D ⊆ K) (he : L.joins e i x)

include p hi he in
lemma within (h : Within L K U F) : Within L K (U ∪ A) (F ∪ insert e B) := by
  have h' (v) (hv : v ∈ A ∨ End K U i v) : v ∈ U ∪ A ∨ v ∉ K := by
    rcases hv with h|⟨h,_⟩|h
    · exact .inl (mem_union_right _ h)
    · exact .inl (mem_union_left _ h)
    exact .inr h
  intro d hd
  rcases mem_union.mp hd with hd|hd
  · obtain ⟨a,ha,b,hb,h⟩ := h _ hd
    exact ⟨a,mem_union_left _ ha,b,hb.imp_left (mem_union_left _),h⟩
  rcases mem_insert.mp hd with rfl|hd
  · exact ⟨_,mem_union_left _ hi,_,h' _ p.start,he⟩
  obtain ⟨a,ha,b,hb,h⟩ := p.touches _ hd
  exact ⟨a,mem_union_right _ ha,b,h' _ hb,h⟩

include p hi he hU hD in
lemma solid (h : Solid L K U F) : Solid L K (U ∪ A) (F ∪ insert e B) := by
  intro c d hold hc v hv z hz
  have ho := h c d hold (fun _ hh => hc _ (mem_union_left _ hh))
  rcases mem_union.mp hv with hv|hv
  · exact ho _ hv _ hz
  let r (v) := c v ↔ c z
  have ht (v) (h : End K U i v) : r v := by
    rcases h with ⟨h,_⟩|h
    · exact ho _ h _ hz
    exact hold _ h _ hz
  have hstep (d') (hd' : d' ∈ insert e B) (hne : d' ≠ d) : Same L r d' := by
    have hh := hc d' (mem_union_right _ hd') hne
    exact iff_congr hh Iff.rfl
  obtain ⟨h₁,h₂⟩ := p.constant hD r d ht (fun _ hh => hstep _ (mem_insert_of_mem hh))
  apply h₂ _ v hv
  by_cases hh : e = d
  · subst d
    apply h₁
    intro hm
    obtain ⟨ha,hb⟩ := p.avoid (fun h => (p.part _ h).2.1 hi) (by simp [End,hD (hU hi)]) _ hm
    unfold Ends.joins at he
    grind
  exact ((same_iff he r).mp (hstep _ (mem_insert_self _ _) hh)).mp (ho _ hi _ hz)

include p hi hU hD he in
lemma ordered [Fintype V] (hl : ∀ e, L.a e ≠ L.b e)
    (hs : SourceAt L F g i) (hw : Within L K U F) :
    ∃ h, Leads L h e i ∧ Serial L (insert i A) (insert e B) h ∧
       ∀ d ∈ F, ∀ v, Leads L g d v → Leads L h d v := by
  obtain ⟨r,hr,ht⟩ := p.number hD hl g
  let h (v : V) := if v = i then univ.sup r + 1 else r v
  have h₁ : i ∉ A := fun hh => (p.part _ hh).2.1 hi
  have h₂ (a) (ha : a ∈ U ∨ a ∉ K) : r a = g a := by
    apply hr
    intro hm
    obtain ⟨ha',hn,_⟩ := p.part _ hm
    exact (ha.elim hn (fun h => h (hD ha')))
  have h₃ (v) : r v < h i := by
    rw [show h i = univ.sup r + 1 from ite_eq_left rfl]
    exact Nat.lt_succ_of_le (le_sup (s:=univ) (f:=r) (mem_univ v))
  have hh : Leads L h e i := by
    refine ⟨_,he,?_⟩
    rw [show h x = r x from ite_eq_right (p.outside hi (hU.trans hD))]
    exact h₃ x
  refine ⟨h,hh,ht.extend h₁ hh ?_,?_⟩
  · intro d hd
    obtain ⟨ha,hb⟩ := p.avoid h₁ (by simp [End,hD (hU hi)]) _ hd
    exact ⟨ite_eq_right ha,ite_eq_right hb⟩
  rintro d hd v ⟨w,hj,hle⟩
  have hwi : w ≠ i := by rintro rfl; exact hs _ hd _ hj hle
  obtain ⟨a,ha,b,hb,hj'⟩ := hw d hd
  have ha' := h₂ a (.inl ha)
  have hb' := h₂ b hb
  refine ⟨w,hj,?_⟩
  rw [show h w = r w from ite_eq_right hwi]
  by_cases hvi : v = i
  · rw [hvi];exact h₃ w
  rw [show h v = r v from ite_eq_right hvi]
  unfold Ends.joins at hj hj'
  grind

end Path
end Gap.Ear.Sprout
