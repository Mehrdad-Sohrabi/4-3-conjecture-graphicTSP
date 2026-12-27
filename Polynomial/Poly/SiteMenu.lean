import Poly.SiteMove

/-! # Choosing a connected-interior case without a pricing oracle
The same incoming bridge determines at most one branch. The machine
can enumerate neighbors of the source and search on the far side of
the deleted edge. The final induced problem is strictly smaller. -/
namespace Gap.Source
open Finset Slots Lines Shore Blocks
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y r : V} {C Y Z : Finset V}
    {L : Exterior X V D} {d e : D} {eff : V → Prop}

theorem Branch.unique_side (h : Interior G p a)
    (u : Branch G p a c x Y) (v : Branch G p a c x Z) : Y = Z := by
  have both (i j : V) (hi : Inner p a i) (hj : Inner p a j) (he : G.Adj i j) :
      (i ∈ Y ↔ i ∈ Z) → (j ∈ Y ↔ j ∈ Z) := by
    have h₁ : i ∉ Y → j ∈ Y → i = c ∧ j = x := fun h k => u.only i hi h j k he
    have h₂ : i ∉ Z → j ∈ Z → i = c ∧ j = x := fun h k => v.only i hi h j k he
    have h₃ : j ∉ Y → i ∈ Y → j = c ∧ i = x := fun h k => u.only j hj h i k he.symm
    have h₄ : j ∉ Z → i ∈ Z → j = c ∧ i = x := fun h k => v.only j hj h i k he.symm
    have := u.incoming
    have := v.incoming
    have := u.outgoing
    have := v.outgoing
    grind
  ext i
  by_cases hi : Inner p a i
  · exact (h (fun j => j ∈ Y ↔ j ∈ Z) (fun j k hj hk he =>
      ⟨both j k hj hk he,both k j hk hj he.symm⟩) c i u.start hi).mp
        (iff_of_false u.incoming v.incoming)
  exact iff_of_false (mt (u.inside i) hi) (mt (v.inside i) hi)

def Forked (G : SimpleGraph V) (p a c : V) :=
  ∃ x Y, Branch G p a c x Y ∧ (neigh G p ∩ Y).Nonempty ∧ (neigh G a ∩ Y).Nonempty

def Smaller (G : SimpleGraph V) (p a c : V) (C : Finset V) (eff : V → Prop) :=
  ∃ x r Y, Residual G p a c x r Y C eff ∧
    ∃ b : Leaf G r c x Y, (insert r Y).card + 2 ≤ Fintype.card V ∧
      ((¬ ∃ i, (neigh (part G (insert r Y)) i).card = 3) ∨
        KernelPiece (part G (insert r Y)) (Leaf.port r Y) b.tip)

theorem Components.dispatch (h : Components G p a C L.Effective) (ht : Triangles G C)
    (hi : Interior G p a) (hc : Inner p a c) (he : L.Effective c) :
    Move G p a L.Effective ∨ Forked G p a c ∨ Smaller G p a c C L.Effective := by
  by_cases m : Move G p a L.Effective
  · exact .inl m
  have hg := h.joined hi ⟨_,hc,he⟩
  obtain ⟨x,hx,Y,hb,hy⟩ := hg.branch_test m hc he
  have hs := hg.inactive_test m hb
  obtain ⟨_,hpa,h₃,_⟩ := hg.remaining_test m hc he
  rw [contacts h.ne] at hy
  by_cases ha : (neigh G p ∩ Y).Nonempty ∧ (neigh G a ∩ Y).Nonempty
  · exact .inr (.inl ⟨_,_,hb,ha⟩)
  have hm : ∃ r, (r = p ∨ r = a) ∧ (neigh G r ∩ Y).card = 2 := by
    simp only [← card_pos] at ha
    by_cases hm : (neigh G p ∩ Y).card = 2
    · exact ⟨p,.inl rfl,hm⟩
    exact ⟨a,.inr rfl,by omega⟩
  obtain ⟨r,hr,h₂⟩ := hm
  obtain ⟨hd,ho,hj⟩ := hb.terminal h hr h₂ hs
  have hr' : Residual G p a c x r Y C L.Effective :=
    ⟨hi,hpa,h₃,hx,hb,hs,hr,hd,h₂,ho,hj,hb.odd h⟩
  have b := hr'.leaf_test h he m
  refine .inr (.inr ⟨_,_,_,hr',b,?_,?_⟩)
  · have hco : c ∉ insert r Y := by simp [b.before,b.distinct.symm]
    have hex : ∃ j, j ∉ insert c (insert r Y) := by
      have hp' : p ∉ Y := fun hy => (hr'.branch.inside _ hy).1 rfl
      have ha' : a ∉ Y := fun hy => (hr'.branch.inside _ hy).2 rfl
      rcases hr'.terminal with rfl|rfl
      · exact ⟨a,by simp [ha',h.ne.symm,hc.2.symm]⟩
      exact ⟨p,by simp [hp',h.ne,hc.1.symm]⟩
    obtain ⟨j,hj⟩ := hex
    have := card_lt_univ_of_notMem hj
    rw [card_insert_of_notMem hco] at this
    omega
  by_cases hk : ∃ i, (neigh (part G (insert r Y)) i).card = 3
  · exact .inr ⟨hr'.piece h b,hk,hr'.pair h b,hr'.first h b,hr'.last h b,
      fun _ _ _ hij hjk hki => hr'.core h b _ (ht _ _ _ hij hjk hki)⟩
  exact .inl hk

end Gap.Source
