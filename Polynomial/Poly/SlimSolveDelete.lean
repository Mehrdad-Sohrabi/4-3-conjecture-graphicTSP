import Poly.SlimSolveOne

/-! # Removing a bounded number of edges

One especially useful case has a single degree-four vertex and all
other vertices cubic. After deleting an incident edge only one vertex
has degree two, so the strict credit is preserved.
-/
namespace Poly.Slim.Near
open GraphicTSP GraphicTSP.MGraph Poly.Cut Finset
variable {G : MGraph} {s r : List ℕ} {k : ℕ} {L : ℝ}

theorem full_hamming (hs : s.Sublist (List.range G.edges.length)) :
    Enum.hamming (flags G (List.range G.edges.length)) (flags G s) + s.length =
    G.edges.length := by
  let l := List.range G.edges.length
  have he : Enum.diffIdx (flags G l) (flags G s) =
      l.filter (fun i => !s.contains i) := by
    simp only [Enum.diffIdx,flags,List.length_map,List.length_range]
    apply List.filter_congr
    intro i hi
    have hl := List.mem_range.mp hi
    simp [l,List.getD_eq_getElem?_getD,hl]
  have ha := List.length_eq_countP_add_countP (l:=l) (fun i => s.contains i)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,
    Enum.filter_mem_eq_of_sublist hs List.nodup_range] at ha
  rw [Enum.hamming,he,add_comm]
  simpa [l] using ha.symm

theorem found_deleting (hs : s.Sublist (List.range G.edges.length))
    (hd : G.edges.length ≤ s.length + k) (hj : Suitable (G.sub G.verts s) L) :
    Found k G r L := by
  have h := full_hamming hs
  exact ⟨s,hs,.inr (by omega),hj⟩

def omitEdge (i : G.Edge) := G.sub G.verts ((ids G).erase i.val)

theorem omit_simple (w : G.IsSimple) (i : G.Edge) : (omitEdge i).IsSimple :=
  Block.Family.sub_simple w List.erase_sublist

theorem omit_account (i : G.Edge) (A : Finset ℕ) :
    (delta G A).card = fee A (G.ends i) + (delta (omitEdge i) A).card := by
  have hp := (List.perm_cons_erase (l:=ids G) (a:=i.val) (List.mem_range.mpr i.isLt)).map G.endsN
  rw [ids_ends,List.map_cons,G.endsN_eq i.isLt] at hp
  rw [delta_cost,delta_cost,cost,cost,(hp.map (fee A)).sum_eq,List.map_cons,List.sum_cons]
  rfl

theorem omit_strong (hs : Strong G 3) (i : G.Edge) : Strong (omitEdge i) 2 := by
  intro A ha
  have he := hs A ha
  rw [omit_account i,fee] at he
  split at he <;> omega

theorem omit_deg (w : G.IsSimple) (i : G.Edge) (v : ℕ) :
    G.deg v = (if G.Incident i v then 1 else 0) + (omitEdge i).deg v := by
  rw [← delta_singleton w.1,← delta_singleton (omit_simple w i).1,omit_account i,fee]
  have h := w.1.fst_ne_snd i
  simp only [mem_singleton,incident_iff]
  split_ifs <;> grind

/-- Deleting a single suitable edge requires no condition on the LP value. -/
theorem found_one (w : G.IsSimple) (hn : 4 ≤ G.card)
    (i : G.Edge) (hb : Strong (omitEdge i) 2) (ha : Almost (omitEdge i)) :
    Found 1 G r L := by
  have hj := omit_simple w i
  have hs : (omitEdge i).IsBridgeless :=
    ⟨hb.connected hj.1 (B:=∅) (by simp) (by simp),
      fun e => hb.connected hj.1 (B:={e}) (by simp) (by simp)⟩
  refine found_deleting (s:=(ids G).erase i.val) List.erase_sublist ?_
    (almost_suitable hj hn hs ha L)
  have hh := (List.perm_cons_erase (l:=ids G) (a:=i.val) (List.mem_range.mpr i.isLt)).length_eq
  rw [List.length_cons] at hh
  exact ((List.length_range (n:=G.edges.length)).symm.trans hh).le

theorem found_incident (w : G.IsSimple) (hn : 4 ≤ G.card)
    (i : G.Edge) (hb : Strong (omitEdge i) 2)
    {v : ℕ} (hi : G.Incident i v) (hv : G.deg v = 4)
    (hc : ∀ u ∈ G.verts, u ≠ v → G.deg u = 3 ∨ (G.Incident i u ∧ G.deg u = 4)) :
    Found 1 G r L := by
  obtain ⟨u,hu⟩ : ∃ u, ∀ j, G.Incident i j → j ≠ v → j = u := by
    rw [incident_iff] at hi
    rcases hi with h|h
    · exact ⟨(G.ends i).2,fun j hj hne => by rw [incident_iff] at hj; grind⟩
    exact ⟨(G.ends i).1,fun j hj hne => by rw [incident_iff] at hj; grind⟩
  refine found_one w hn i hb ⟨u,?_⟩
  intro j hj
  have he := omit_deg w i j
  by_cases hv' : j = v
  · subst j
    rw [ite_eq_left hi] at he
    left; omega
  by_cases ha : G.Incident i j
  · rw [ite_eq_left ha] at he
    rcases hc j hj hv' with ht|⟨_,ht⟩
    · exact .inr ⟨hu j ha hv',by omega⟩
    exact .inl (by omega)
  rw [ite_eq_right ha] at he
  have hx := (hc j hj hv').resolve_right (fun h => ha h.1)
  left; omega

theorem one_high (w : G.IsSimple) (hn : 4 ≤ G.card)
    (hs : Strong G 3) {v : ℕ} (hv : G.deg v = 4)
    (hc : ∀ u ∈ G.verts, u ≠ v → G.deg u = 3) :
    Found 1 G r L := by
  have hp : 0 < (delta G {v}).card := by rw [delta_singleton w.1,hv]; decide
  obtain ⟨i,hi⟩ := card_pos.mp hp
  have hi' : G.Incident i v := by simp only [boundary,mem_singleton] at hi; rw [incident_iff];tauto
  exact found_incident w hn i (omit_strong hs i) hi' hv (fun u hu hu' => .inl (hc u hu hu'))

end Poly.Slim.Near
