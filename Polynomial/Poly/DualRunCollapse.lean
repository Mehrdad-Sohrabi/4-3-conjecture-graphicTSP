import Poly.DualRun

/-! # Reading the contraction of the two nominated outlet sites -/
namespace Poly.Layout.Mandate.Two
open Trim Gap GraphicTSP Finset Gap.Source
open Poly.Weave
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {I : V → ℕ}
    {H : SimpleGraph V} {p a c : V} {G : MGraph} {s : List ℕ}

def code (I : V → ℕ) (p a : V) : Collapsed p a → ℕ
  | none => I p
  | some x => I x.val

omit [Fintype V] [DecidableEq V] in
theorem code_q (hi : Function.Injective I) (p a x : V) :
    code I p a (q p a x) = redirect (I p) (I a) (I x) := by
  by_cases h : x = p
  · subst x; simp [q,code,redirect,Source.Inner]
  by_cases h' : x = a
  · subst x; simp [q,code,redirect,Source.Inner]
  simp [q,code,redirect,Source.Inner,h,h',hi.eq_iff]

omit [Fintype V] [DecidableEq V] in
theorem code_inj (hi : Function.Injective I) (p a : V) : Function.Injective (code I p a) := by
  rintro (_|⟨x,hx⟩) (_|⟨y,hy⟩) he
  · rfl
  · exact (hy.1 (hi he.symm)).elim
  · exact (hx.1 (hi he)).elim
  exact congrArg some (Subtype.ext (hi he))

theorem splice_read (D : Read I s (adjacency G) H) (hlt : ∀ x, I x < G.verts.length)
    (p a : V) :
    Read (code I p a) (s.map (redirect (I p) (I a)))
      (splice G.verts.length (adjacency G) s (I p) (I a)) (contracted H p a) := by
  have hi := code_inj D.inj p a
  refine ⟨hi,?_,?_⟩
  · intro i
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨v,rfl⟩ := (D.names _).mp hx
      exact ⟨q p a v,code_q D.inj p a v⟩
    rintro ⟨u,rfl⟩
    obtain ⟨x,rfl⟩ := onto p a u
    exact ⟨_,D.named x,(code_q D.inj p a x).symm⟩
  intro x y
  have hx : code I p a x < G.verts.length := by cases x <;> apply hlt
  let z : Fin G.verts.length := ⟨_,hx⟩
  rw [splice,row_range _ z,List.mem_flatMap]
  constructor
  · rintro ⟨u,hu,hv⟩
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hv
    obtain ⟨v',hv⟩ := List.mem_filter.mp hv
    obtain ⟨i,rfl⟩ := (D.names _).mp hu
    obtain ⟨j,rfl⟩ := (D.names _).mp v'
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.contains_iff_mem,
      ←code_q D.inj,D.adj] at hv he
    refine ⟨?_,i,j,hv.2,hi hv.1.1,hi he⟩
    intro h
    exact hv.1.2 (he.trans (congrArg (code I p a) h.symm))
  rintro ⟨hne,i,j,hij,rfl,rfl⟩
  refine ⟨_,D.named i,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨D.named j,?_⟩,
    (code_q D.inj p a j).symm⟩⟩
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.contains_iff_mem,←code_q D.inj,D.adj]
  exact ⟨⟨rfl,hi.ne hne.symm⟩,hij⟩

theorem connected (h : Region H p a) : (contracted H p a).Connected := by
  refine ⟨?_⟩
  intro i j
  obtain ⟨x,rfl⟩ := onto p a i
  obtain ⟨y,rfl⟩ := onto p a j
  let P := fun z => (contracted H p a).Reachable (q p a x) (q p a z)
  apply (h.constant P _ x y).mp (.refl _)
  intro u v _ he
  by_cases hh : q p a u = q p a v
  · unfold P; rw [hh]
  have hn : (contracted H p a).Adj (q p a u) (q p a v) := ⟨hh,u,v,he,rfl,rfl⟩
  exact ⟨fun hh => hh.trans hn.reachable,fun hh => hh.trans hn.symm.reachable⟩

end Poly.Layout.Mandate.Two
