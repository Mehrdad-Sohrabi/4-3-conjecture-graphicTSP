import Poly.CoupleHits

/-! # The exact crossing labels yield displays of both children -/
namespace Poly.Coupling.Source
open GraphicTSP Stack Stack.Bits Finset Cut

variable {G : MGraph} {x y : List Bool} {S : Ids} {b : Bool} {i j : ℕ}

def terminalSite (hw : G.WF) (b : Bool) (hi : i ∈ cuts G S) : Site G S b :=
  ⟨pin G S b i,pins_ok hw (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩

def combined (G : MGraph) (S : Ids) := Sum.elim
  (fun v : Site G S true => v.val) (fun v : Site G S false => v.val)

def withHub (G : MGraph) (S : Ids) (b : Bool) (v : Option (Site G S b)) :=
  v.elim (Cut.hub G S b) Subtype.val

theorem show_pair {E : Type} [Fintype E] {M : Multi (Site G S b) E}
    (hp : pair G S) (hh : ∀ f : Cost, marks (child G S b) x f = total M Subtype.val f) :
    Display (child G S b) x M Subtype.val := by
  refine ⟨Subtype.val_injective,fun v => child_mem.mpr (.inl v.property),?_,fun f _ => hh f⟩
  intro i hi
  have hi' := (child_mem.mp hi).resolve_right (by simp [hp])
  exact ⟨⟨i,hi'⟩,rfl⟩

theorem show_hub {E : Type} [Fintype E] {M : Multi (Option (Site G S b)) E}
    (hs : Split G S) (hp : ¬ pair G S)
    (hh : ∀ f : Cost, marks (child G S b) x f = total M (withHub G S b) f) :
    Display (child G S b) x M (withHub G S b) := by
  refine ⟨?_,?_,?_,fun f _ => hh f⟩
  · rintro (_|v) (_|w) h
    · rfl
    · exact (ne_of_mem_of_not_mem w.property (hub_out hs b) h.symm).elim
    · exact (ne_of_mem_of_not_mem v.property (hub_out hs b) h).elim
    exact congrArg some (Subtype.ext h)
  · rintro (_|v)
    · exact child_mem.mpr (.inr ⟨hp,rfl⟩)
    exact child_mem.mpr (.inl v.property)
  intro i hi
  rcases child_mem.mp hi with h|⟨_,rfl⟩
  · exact ⟨some ⟨i,h⟩,rfl⟩
  exact ⟨none,rfl⟩

theorem show_both {E : Type} [Fintype E] {M : Multi (Site G S true ⊕ Site G S false) E}
    (hh : ∀ f : Cost, (∀ i j, f i j = f j i) → marks G x f = total M (combined G S) f) :
    Display G x M (combined G S) := by
  refine ⟨?_,?_,?_,hh⟩
  · have hne (v : Site G S true) (w : Site G S false) : v.val ≠ w.val := by
      have hu := (in_U.mp v.property).2
      have hv := (in_U.mp w.property).2
      intro he
      rw [he,hv] at hu
      contradiction
    rintro (u|u) (v|v) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hne u v h).elim
    · exact (hne v u h.symm).elim
    exact congrArg Sum.inr (Subtype.ext h)
  · rintro (v|v) <;> exact (in_U.mp v.property).1
  intro i hi
  cases he : S.contains i
  · exact ⟨.inr ⟨i,in_U.mpr ⟨hi,he⟩⟩,rfl⟩
  exact ⟨.inl ⟨i,in_U.mpr ⟨hi,he⟩⟩,rfl⟩

theorem show_off (hw : G.WF) (hp : pair G S) (hx : bit 0 x = false) (b : Bool) :
    Display (child G S b) x (shore hw S b x) Subtype.val := by
  apply show_pair hp
  intro f
  rw [marks_child,total_shore]
  simp [amount,virtuals,hp,List.range_succ,hx]

theorem show_on (hw : G.WF) (hp : pair G S) (hx : bit 0 x = true) (b : Bool)
    (hi : i ∈ cuts G S) (hj : j ∈ cuts G S) (hc : cuts G S = [i,j]) :
    Display (child G S b) x
      ((shore hw S b x).add (terminalSite hw b hi) (terminalSite hw b hj)) Subtype.val := by
  apply show_pair hp
  intro f
  rw [marks_child,← total_shore hw]
  simp [amount,virtuals,hp,hc,List.range_succ,hx,total,Multi.add,Fintype.sum_option,terminalSite]

theorem show_two (hw : G.WF) (hs : Split G S) (hp : ¬ pair G S) (b : Bool)
    (hi : i ∈ cuts G S) (hj : j ∈ cuts G S) (hc : hits G S x = [i,j]) :
    Display (child G S b) x
      ((shore hw S b x).hub (terminalSite hw b hi) (terminalSite hw b hj)) (withHub G S b) := by
  apply show_hub hs hp
  intro f
  rw [marks_child,← total_shore hw,hub_marks hp,hc]
  simp [total,Multi.hub,Multi.add,Fintype.sum_option,terminalSite,withHub,add_assoc]

end Poly.Coupling.Source
