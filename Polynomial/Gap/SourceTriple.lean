import Gap.SourceAccount
import Gap.TerminalThree

/-! Three effective physical sites suffice to interface the source
construction to a common parity law, regardless of internal deletions.
A cubic exterior yields three states, one for each missing incidence. -/
noncomputable section
namespace Gap.Source.Triple
open Finset Labelled Slots Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V}
    {T : Fin 3 → V} {H : Finset V}

def link (T : Fin 3 → V) : Exterior Bool V (Fin 3) where
  a := fun _ => true
  b := fun _ => false
  z := true
  site := T
  loopless := fun _ => by decide
  safe := by
    intro A e h₁ h₂
    obtain ⟨d,hd⟩ := exists_ne e
    exact ⟨d,hd,iff_of_true h₁ h₂⟩

omit [Fintype V] [DecidableEq V] in
theorem at_site (k : Fin 3) : Exit (link T) (T k) k :=
  ⟨mem_filter.mpr ⟨mem_univ _,.inl rfl⟩,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem effective (ht : Function.Injective T) (k : Fin 3) : (link T).Effective (T k) := by
  obtain ⟨j,hj⟩ := exists_ne k
  exact ⟨k,j,false,false,rfl,ht.ne hj,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,fun _ _ => Iff.rfl⟩

omit [Fintype V] in
theorem load_site (ht : Function.Injective T) (C : Fin 3 → Bool) (k : Fin 3) :
    (link T).load C (T k) = (C k).toNat := by
  simp only [Exterior.load,inc,link,card_filter,true_or,filter_true,
    ht.eq_iff]
  rw [sum_eq_single_of_mem k (mem_univ k)]
  · cases h : C k <;> simp
  intros i _ hi
  simp [hi]

omit [Fintype V] in
theorem load_else (C : Fin 3 → Bool) {v : V} (hv : ∀ k, T k ≠ v) : (link T).load C v = 0 := by
  simp [Exterior.load,link,hv]

def bit (k j : Fin 3) := decide (j ≠ k)

omit [Fintype V] [DecidableEq V] in
theorem identify (C : Fin 3 → Bool) (hc : (univ.filter (fun j => C j)).card = 2)
    (k : Fin 3) (hk : C k = false) : C = bit k := by
  have hs : univ.filter (fun j => C j) ⊆ univ.erase k := by
    intro j hj
    have hh := (mem_filter.mp hj).2
    exact mem_erase.mpr ⟨fun e => by rw [e,hk] at hh;contradiction,mem_univ _⟩
  have he := eq_of_subset_of_card_le hs (by simp [hc])
  funext j
  apply Bool.eq_iff_iff.mpr
  simpa [bit] using (Finset.ext_iff.mp he j)

theorem states (hr : Realizable K (link T) (T 0) (T 1) 1 0) :
    ∃ (r s : Bool) (M : Fin 3 → V → V → ℕ),
      (r = false → (neigh K (T 0)).card = 3) ∧ (r = true ∨ s = true) ∧
      (∀ k, Draw K (link T) (T 0) (T 1) 1 0 r s (bit k) (M k)) ∧
      (∑ k, (length (M k) + (charge r (bit k 0) : ℝ) + charge s (bit k 1))) ≤
        4 * (Fintype.card V : ℝ) := by
  obtain ⟨r,s,I,inst,w,C,m,h₃,hres,hw,h₁,hm,hD,hcost⟩ := hr.draw
  have hs (i) : (univ.filter (fun j => C i j)).card = 2 := by
    have := (hD i).saturation false (by simp [link]) (by simp [inc,link])
    simpa [chosen,inc,link] using this
  let L := fun i => length (m i) + charge r (C i 0) + charge s (C i 1)
  obtain ⟨f,hf,hprice⟩ := Terminal.Hub.best_three w C L hw h₁ hm
    (fun i => by simpa only [card_filter,Fin.sum_univ_three] using hs i)
  have eq (k) := identify _ (hs (f k)) k (hf k)
  refine ⟨r,s,fun k => m (f k),h₃,hres,fun k => by rw [← eq];exact hD _,?_⟩
  have hh : ∑ i, w i * (3 * L i) = 3 * ∑ i, w i * L i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  change ∑ i, w i * L i ≤ _ at hcost
  unfold L at hprice
  simp_rw [eq] at hprice
  apply hprice.trans
  change ∑ i, w i * (3 * L i) ≤ _
  rw [hh]
  linarith

theorem obtain_states (hg : K.Connected) (hb : Bridgeless K) (hd : Subcubic K)
    (ht : Function.Injective T)
    (hpair : ∀ i, (neigh K i).card = 3 →
      ∃ j ∈ H, ∃ k ∈ H, j ≠ k ∧ K.Adj i j ∧ K.Adj i k)
    (hactive : ∀ i ∈ H, (neigh K i).card = 2 → ∃ j, T j = i)
    (htri : Triangles K H)
    (haway : ∀ S : Finset V, T 0 ∉ S → T 1 ∉ S →
      ∀ i ∈ S, (neigh K i).card = 3 → Shore.d K S ≠ 2) :
    Realizable K (link T) (T 0) (T 1) 1 0 := by
  apply section_eleven_full hg hb hd hpair _ htri haway (ht.ne (by decide))
    ⟨0,1,false,false,rfl,rfl,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,fun _ _ => Iff.rfl⟩
    (at_site 1) (at_site 0) ⟨T 2,⟨ht.ne (by decide),ht.ne (by decide)⟩,effective ht _⟩
  intro i hi hh
  obtain ⟨j,rfl⟩ := hactive i hi hh
  exact effective ht _

end Gap.Source.Triple
