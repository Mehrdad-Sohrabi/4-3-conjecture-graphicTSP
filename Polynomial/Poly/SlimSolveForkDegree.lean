import Poly.SlimSolveFork

/-! # Degree and projection calculations for the split -/
namespace Poly.Slim.Fork
open GraphicTSP GraphicTSP.MGraph Poly.Cut Finset
variable {G : MGraph} {v : ℕ} {S : Ids}

theorem half_size (w : G.WF) (h4 : G.deg v = 4) :
    (univ.filter fun i : G.Edge => i.val ∈ half G v).card = 2 := by
  let l := half G v
  have he : (univ.filter fun i : G.Edge => i.val ∈ l).image Fin.val = l.toFinset := by
    ext i
    simp only [mem_image,mem_filter,mem_univ,true_and,List.mem_toFinset]
    refine ⟨fun ⟨j,hj,e⟩ => e ▸ hj,fun hi => ?_⟩
    have ht := List.mem_filter.mp (List.mem_of_mem_take hi)
    exact ⟨⟨i,List.mem_range.mp ht.1⟩,hi,rfl⟩
  have hn : l.Nodup := (List.nodup_range.filter (cross G [v])).take
  have hc : l.length = 2 := by
    simp [l,half,cuts_size,delta_singleton w,h4]
  rw [← card_image_of_injective _ Fin.val_injective,he,List.toFinset_card_of_nodup hn,hc]

theorem half_inc (i : G.Edge) (hi : i.val ∈ half G v) : G.Incident i v := by
  have ht := (cuts_iff [v] i).mp (List.mem_of_mem_take hi)
  simp only [boundary,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at ht
  rw [incident_iff]
  tauto

namespace Valid
variable (h : Valid G v)
include h

theorem far (S : Ids) (i : G.Edge) {u} (hu : u ∈ G.verts) (hne : u ≠ v) :
    (splitGraph G v S).Incident (pos G v S (some i)) u ↔ G.Incident i u := by
  have hn := h.new hu
  simp only [MGraph.Incident,shifted,move,Bool.and_eq_true,beq_iff_eq]
  split_ifs <;> grind

theorem fresh_at (i : G.Edge) :
    (splitGraph G v (half G v)).Incident (pos G v (half G v) (some i)) G.card ↔
      i.val ∈ half G v := by
  have ha := h.new (h.simple.1.fst_mem i)
  have hb := h.new (h.simple.1.snd_mem i)
  have hp := half_inc (v:=v) i
  simp only [MGraph.Incident,shifted,move,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at *
  split_ifs <;> grind

theorem original_at (i : G.Edge) :
    (splitGraph G v (half G v)).Incident (pos G v (half G v) (some i)) v ↔
      G.Incident i v ∧ i.val ∉ half G v := by
  have ha := h.new h.mem
  simp only [MGraph.Incident,shifted,move,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]
  split_ifs <;> grind

theorem cubic (h4 : G.deg v = 4) (hd : ∀ u ∈ G.verts, u ≠ v → G.deg u = 3) :
    (splitGraph G v (half G v)).IsCubic := by
  intro u hu
  rw [deg_eq_degOf_one,degOf,sum_pos]
  simp only [Pi.one_apply]
  have hs := half_size h.simple.1 h4
  rw [card_filter] at hs
  rcases List.mem_cons.mp hu with rfl|hu
  · simp only [h.fresh_at,show (splitGraph G v (half G v)).Incident
      (pos G v (half G v) none) G.card from Or.inr rfl,ite_true,hs]
  by_cases he : u = v
  · subst u
    simp only [h.original_at,show (splitGraph G v (half G v)).Incident
      (pos G v (half G v) none) v from Or.inl rfl,ite_true]
    have heq : G.deg v =
        (∑ i : G.Edge, if i.val ∈ half G v then 1 else 0) +
        ∑ i : G.Edge, if G.Incident i v ∧ i.val ∉ half G v then 1 else 0 := by
      rw [deg,card_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have := half_inc (v:=v) i
      split_ifs <;> grind
    omega
  have ha : ¬ (splitGraph G v (half G v)).Incident (pos G v (half G v) none) u := by
    rw [Incident,start]
    exact fun hor => hor.elim (Ne.symm he) (h.new hu).symm
  simp only [fun i => h.far (half G v) i hu he,ha,ite_false,zero_add]
  simpa only [deg,card_filter] using hd u hu he

theorem sum_deg (S : Ids) (l : List ℕ) {u} (hu : u ∈ G.verts) (he : u ≠ v) :
    (splitGraph G v S).degOf ((splitGraph G v S).mult l) u = G.degOf (G.mult l.tail) u := by
  rw [degOf,sum_pos,degOf]
  have ha : ¬ (splitGraph G v S).Incident (pos G v S none) u := by
    rw [Incident,start]
    exact fun hor => hor.elim he.symm (h.new hu).symm
  simp only [fun i => h.far S i hu he,ha,ite_false,zero_add]
  apply sum_congr rfl
  intro i _
  simp [MGraph.mult,pos,List.getD_eq_getElem?_getD]

theorem even (S : Ids) {l : List ℕ}
    (ht : (splitGraph G v S).IsTour ((splitGraph G v S).mult l)) :
    ∀ u ∈ G.verts, Even (G.degOf (G.mult l.tail) u) := by
  have oth (u : ℕ) (hu : u ∈ G.verts) (he : u ≠ v) :
      Even (G.degOf (G.mult l.tail) u) := by
    rw [← h.sum_deg S l hu he]
    exact ht.1 _ (List.mem_cons_of_mem _ hu)
  intro u hu
  by_cases he : u = v
  · subst u
    let m := G.mult l.tail
    have hh : Even (∑ i ∈ G.verts.toFinset.erase v, G.degOf m i) := by
      apply Finset.even_sum
      intro i hi
      exact oth i (List.mem_toFinset.mp (mem_erase.mp hi).2) (mem_erase.mp hi).1
    have ht' := MGraph.sum_degOf h.simple.1 m
    rw [← add_sum_erase _ _ (List.mem_toFinset.mpr h.mem)] at ht'
    change Even (G.degOf m v)
    rw [Nat.even_iff] at hh ⊢
    omega
  exact oth u hu he

end Valid
end Poly.Slim.Fork
