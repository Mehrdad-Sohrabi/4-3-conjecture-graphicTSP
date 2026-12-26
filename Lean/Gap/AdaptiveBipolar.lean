import Gap.AdaptiveOuter

/-! # Bipolar orders on the complementary kernel -/
noncomputable section
namespace Gap.Adaptive.Cut
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {W : Finset ℕ} {r : ℕ → ℕ} {z c u : ℕ}

lemma num_id (h : ∀ i ∈ W, Together J (W.erase i)) (hz : z ∈ W) (hc : c ∈ W)
    (hne : z ≠ c) : ∃ r, Numbered J W id z c r := by
  refine Peripheral.number (π:=id) ?_ hz hc hne
  intro i hi
  have eq : (W.filter fun v => id v ≠ i) = W.erase i := by
    ext v; simp [and_comm]
  rw [eq]
  exact h i (by simpa using hi)

def opposite (W : Finset ℕ) (r : ℕ → ℕ) (v : ℕ) := (∑ i ∈ W, r i) - r v

lemma bound (r : ℕ → ℕ) (hu : u ∈ W) : r u ≤ ∑ i ∈ W, r i :=
  single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hu

lemma invert (h : Numbered J W id z c r) (hz : z ∈ W) (hc : c ∈ W) :
    Numbered J W id c z (opposite W r) := by
  have lo (i) (hi : i ∈ W) (j) (hj : j ∈ W) (hle : r i < r j) :
      opposite W r j < opposite W r i := by
    have := bound r hj
    unfold opposite
    omega
  refine ⟨?_,fun i hi hn => lo c hc i hi (h.low _ hi hn),
    fun i hi hn => lo i hi z hz (h.high _ hi hn),?_⟩
  · intro i hi j hj
    rw [← h.eq i hi j hj]
    have := bound r hi
    have := bound r hj
    unfold opposite
    omega
  intro v hv hv₁ hv₂ hv₃
  obtain ⟨⟨i,hi,f,hf,hle⟩,⟨j,hj,g,hg,hgt⟩⟩ := h.middle v hv hv₂ hv₁ hv₃
  exact ⟨⟨j,hj,g,hg,lo _ hv _ hj hgt⟩,⟨i,hi,f,hf,lo _ hi _ hv hle⟩⟩

def make (h : Cubic3 J) (R : Numbered J J.verts.toFinset id z c r) :
    Placement J z c where
  rank := r
  down f := by
    have hne : r (J.ends f).1 ≠ r (J.ends f).2 :=
      mt (R.eq _ (List.mem_toFinset.mpr (h.wf.fst_mem f))
        _ (List.mem_toFinset.mpr (h.wf.snd_mem f))).mp (h.wf.fst_ne_snd f)
    unfold front rear
    split <;> omega
  high f := by
    rw [incident r f]
    have hn : front r f ≠ z := by
      intro he
      obtain ⟨hu,_,hne⟩ := vertices h.wf (ends_oriented r f)
      have hh : r (rear r f) < r (front r f) := he.symm ▸
        R.high _ (List.mem_toFinset.mpr hu) (show rear r f ≠ z from he ▸ hne)
      unfold front rear at hh
      split at hh <;> omega
    grind
  low f := by
    intro he
    obtain ⟨_,hv,hne⟩ := vertices h.wf (ends_oriented r f)
    have hh : r (rear r f) < r (front r f) := he.symm ▸
      R.low _ (List.mem_toFinset.mpr hv) (show front r f ≠ c from he ▸ hne.symm)
    unfold front rear at hh
    split at hh <;> omega
  interior v hv hz hc := by
    obtain ⟨⟨i,_,f,hf,hl⟩,⟨j,_,g,hg,hh⟩⟩ := R.middle v (List.mem_toFinset.mpr hv)
      hz hc (fun _ _ he => he)
    have lo : 0 < (outgoing J r v).card := card_pos.mpr ⟨f,mem_out.mpr (rear_eq hf hl)⟩
    have hg' : g ∈ star J v := mem_star.mpr ((incident_ends hg _).mpr (.inl rfl))
    have hn : rear r g ≠ v := by
      rw [rear_eq (show Joins g j v from Or.symm hg) hh]
      exact (vertices h.wf hg).2.2.symm
    have sub : outgoing J r v ⊆ (star J v).erase g := fun e he =>
      mem_erase.mpr ⟨fun heq => hn (heq ▸ mem_out.mp he),out_le he⟩
    have le := card_le_card sub
    rw [card_erase_of_mem hg',show (star J v).card = 3 from h.cubic _ hv] at le
    omega

lemma flip_count (h : Cubic3 J) (hu : u ∈ J.verts)
    (R : Numbered J W id z c r) (hu' : u ∈ W)
    (hd : ∀ v, ∀ f : J.Edge, Joins f u v → v ∈ W) :
    (outgoing J r u).card + (outgoing J (opposite W r) u).card = 3 := by
  have eq : outgoing J (opposite W r) u = star J u \ outgoing J r u := by
    ext f
    by_cases hf : J.Incident f u
    · obtain ⟨v,he⟩ := other_vertex hf
      have hv := hd v f he
      have hn := (vertices h.wf he).2.2
      have hn' : r u ≠ r v := mt (R.eq _ hu' _ hv).mp hn
      have := bound r hv
      have := bound r hu'
      rw [mem_sdiff,mem_star,mem_out,mem_out]
      unfold rear opposite
      rcases he with he|he <;> rw [he] <;> dsimp <;> split_ifs <;> grind
    have miss (q : ℕ → ℕ) : f ∉ outgoing J q u := fun hh => hf (mem_star.mp (out_le hh))
    simp [miss,mem_star,hf]
  have hs : outgoing J r u ⊆ star J u := fun _ hf => out_le hf
  rw [eq,add_comm,card_sdiff_add_card_eq_card hs]
  exact h.cubic u hu

theorem select_order (h : Cubic3 J) (hz : z ∈ J.verts) (hc : c ∈ J.verts)
    (hne : z ≠ c) (hu : u ∈ J.verts) (hun : u ≠ z) :
    (∃ R : Placement J z c, u = c ∨ (outgoing J R.rank u).card = 1) ∨
    (u ≠ c ∧ ∃ R : Placement J c z, (outgoing J R.rank u).card = 1) := by
  obtain ⟨r,hr⟩ := num_id (fun i _ => h.three.delete h.wf i) (List.mem_toFinset.mpr hz)
    (List.mem_toFinset.mpr hc) hne
  by_cases huc : u = c
  · exact Or.inl ⟨make h hr,Or.inl huc⟩
  rcases (make h hr).interior u hu hun huc with he|he
  · exact Or.inl ⟨make h hr,Or.inr he⟩
  refine Or.inr ⟨huc,make h (invert hr (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr hc)),?_⟩
  have hsum := flip_count h hu hr (List.mem_toFinset.mpr hu)
    (fun _ _ hh => List.mem_toFinset.mpr (vertices h.wf hh).2.1)
  change (outgoing J r u).card = 2 at he
  change (outgoing J (opposite _ r) u).card = 1
  omega

end Gap.Adaptive.Cut
