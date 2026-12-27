import Poly.SlimSolveForkTour

/-! # Connectivity of the split graph -/
namespace Poly.Slim.Fork
open GraphicTSP GraphicTSP.MGraph Poly.Cut Finset Poly.Slim.Near
variable {G : MGraph} {v : ℕ} {S : Ids}

def Intact (G : MGraph) (v : ℕ) : Prop :=
  ∀ A : Finset ℕ, (∀ i : G.Edge, ¬ G.Incident i v → i ∉ delta G A) →
    ∀ a ∈ G.verts, a ≠ v → ∀ b ∈ G.verts, b ≠ v → (a ∈ A ↔ b ∈ A)

namespace Valid
variable (h : Valid G v)
include h

theorem aligned {A : Finset ℕ} (hb : Strong G 2) (ha : Proper (splitGraph G v S) A)
    (he : v ∈ A ↔ G.card ∈ A) :
    2 ≤ (delta (splitGraph G v S) A).card := by
  let H := splitGraph G v S
  have hold (i : ℕ) (hi : i ∈ H.verts) : back G v i ∈ G.verts ∧ (back G v i ∈ A ↔ i ∈ A) := by
    rcases List.mem_cons.mp hi with rfl|hi
    · simpa only [back,ite_true] using And.intro h.mem he
    simp [back,h.new hi,hi]
  obtain ⟨hs,⟨a,ha⟩,b,hb',hb''⟩ := ha
  obtain ⟨hu,hu'⟩ := hold a (List.mem_toFinset.mp (hs ha))
  obtain ⟨hw,hw'⟩ := hold b hb'
  have hh := hb (G.verts.toFinset ∩ A)
    ⟨inter_subset_left,⟨_,mem_inter.mpr ⟨List.mem_toFinset.mpr hu,hu'.mpr ha⟩⟩,_,hw,
      fun h => hb'' (hw'.mp (mem_inter.mp h).2)⟩
  rw [Suppress.restrict_delta h.simple.1] at hh
  refine hh.trans (card_le_card_of_injOn (fun i => pos G v S (some i)) ?_ ?_)
  · intro i hi
    have hm (x : ℕ) : move G v S i.val x ∈ A ↔ x ∈ A := by
      unfold move
      split
      · rename_i h'
        have hx : x = v := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h').2
        rw [hx,he]
      exact Iff.rfl
    apply (boundary _).mpr
    rw [shifted]
    simp only [hm]
    exact (boundary i).mp hi
  intro i _ j _ hij
  exact Option.some.inj ((pos_bij G v S).1 hij)

theorem pin {A : Finset ℕ} {i : G.Edge} (hi : G.Incident i v)
    (he : pos G v S (some i) ∉ delta (splitGraph G v S) A) :
    ∃ j ∈ G.verts, j ≠ v ∧ (move G v S i.val v ∈ A ↔ j ∈ A) := by
  have ht := not_not.mp (mt (boundary _).mpr he)
  rw [shifted] at ht
  have hx := h.simple.1.fst_ne_snd i
  rcases hi with hl|hr
  · have hn : (G.ends i).2 ≠ v := by grind
    refine ⟨_,h.simple.1.snd_mem i,hn,?_⟩
    simpa [hl,move,hn] using ht
  have hn : (G.ends i).1 ≠ v := by grind
  refine ⟨_,h.simple.1.fst_mem i,hn,?_⟩
  simpa [hr,move,hn] using ht.symm

theorem strong (hb : Strong G 2) (h4 : G.deg v = 4) (hc : Intact G v) :
    Strong (splitGraph G v (half G v)) 2 := by
  intro A ha
  by_cases he : v ∈ A ↔ G.card ∈ A
  · exact h.aligned hb ha he
  let S := half G v
  let H := splitGraph G v S
  have hs : pos G v S none ∈ delta H A := (boundary _).mpr he
  by_contra! hl
  have he' : delta H A = {pos G v S none} :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hs) (by rw [card_singleton]; unfold H S; omega) |>.symm
  have hoff (i : G.Edge) : pos G v S (some i) ∉ delta H A := by
    rw [he',mem_singleton]
    intro hh
    have heq := (pos_bij G v S).1 hh
    contradiction
  have hg (i : G.Edge) (hi : ¬ G.Incident i v) : i ∉ delta G A := by
    have hu := hoff i
    have hx : (G.ends i).1 ≠ v := fun h => hi (Or.inl h)
    have hy : (G.ends i).2 ≠ v := fun h => hi (Or.inr h)
    simpa [H,move,hx,hy] using hu
  have hz : (univ.filter fun i : G.Edge => i.val ∈ S).card = 2 := half_size h.simple.1 h4
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter fun i : G.Edge => i.val ∈ S).card by omega)
  have hi' := (mem_filter.mp hi).2
  have ht : ∃ j : G.Edge, G.Incident j v ∧ j.val ∉ S := by
    by_contra! ht
    have hsub : (univ.filter fun i : G.Edge => G.Incident i v) ⊆
        (univ.filter fun i : G.Edge => i.val ∈ S) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,ht _ (mem_filter.mp hj).2⟩
    have hs' : G.deg v ≤ 2 := (card_le_card hsub).trans_eq hz
    omega
  obtain ⟨j,hj,hj'⟩ := ht
  obtain ⟨u,hu,hu',hu''⟩ := h.pin (half_inc i hi') (hoff i)
  obtain ⟨w,hw,hw',hw''⟩ := h.pin hj (hoff j)
  simp [move,hi'] at hu''
  simp [move,hj'] at hw''
  exact he (hw''.trans ((hc A hg w hw hw' u hu hu').trans hu''.symm))

theorem split_bound (hb : Strong G 2) (h4 : G.deg v = 4)
    (hd : ∀ u ∈ G.verts, u ≠ v → G.deg u = 3) (hc : Intact G v) (hn : 4 ≤ G.card) :
    G.IsTour (G.mult (trial G v)) ∧ 3 * (trial G v).sum ≤ 4 * G.card := by
  let H := splitGraph G v (half G v)
  have hs : H.IsSimple := h.split_simple _
  have hn' : H.card = G.card + 1 := rfl
  have hk : Kernel H := ⟨hs.1,h.cubic h4 hd,h.strong hb h4 hc,by omega⟩
  have hb' := hk.bridgeless
  have ht := (pick_spec hs.1 hb'.1 (Suppress.menu H)).1
  refine ⟨h.projected ht,?_⟩
  have hh := Suppress.above_mean hs.1 hb'.1 (show Kernel (Suppress.core H []) from
    Suppress.cubic_core hs.1 hb' (fun u hu => (hk.cubic u hu).le) (by
      have hm : G.card ∈ H.verts := List.mem_cons_self
      exact ⟨_,hm,hk.cubic _ hm⟩))
  have hx : ∃ i ∈ H.verts, H.deg i = 3 :=
    ⟨G.card,List.mem_cons_self,hk.cubic _ List.mem_cons_self⟩
  have hd' : LowDegree H := fun u hu => (hk.cubic u hu).le
  have h₁ := Suppress.cubic_core hs.1 hb' hd' hx
  have ha : Almost H := ⟨0,fun i hi => .inl (hk.cubic _ hi)⟩
  obtain ⟨X,hX⟩ := almost_block hs (by omega) hb' ha
  have hp := strict_credit h₁ hX
  have hlen : 3 * (Suppress.best H).sum + 4 ≤ 4 * H.card :=
    by exact_mod_cast (show 3 * ((Suppress.best H).sum : ℚ) + 4 ≤ 4 * H.card by linarith)
  have htail : (trial G v).sum ≤ (Suppress.best H).sum := by
    change (Suppress.best H).tail.sum ≤ _
    cases Suppress.best H <;> simp
  omega

end Valid
end Poly.Slim.Fork
