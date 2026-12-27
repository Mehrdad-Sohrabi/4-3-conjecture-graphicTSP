import Gap.SourceLeafWitness

/-!
# Section 11 on the original graph

Only the strict two-terminal inequality is needed, on smaller induced
pieces. The orientation and all exterior labels, including those at
inactive sites of a compressed branch, are constructed in this reduction.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Blocks
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p a c x r : V} {Y C : Finset V}
    {L : Exterior X V D} {d e : D}

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype D] in
theorem Exterior.Linked.rev (h : L.Linked p a) : L.Linked a p := by
  obtain ⟨e,d,i,j,he,hd,hi,hj,ho⟩ := h
  exact ⟨d,e,j,i,hd,he,hj,hi,fun S hs => (ho S hs).symm⟩

theorem Residual.close (h : Residual G p a c x r Y C L.Effective)
    (hg : Components G p a C L.Effective) (hl : L.Linked p a)
    (_ha : Exit L a d) (_hp : Exit L p e) (b : Leaf G r c x Y)
    (hs : Strict (part G (insert r Y)) (Leaf.port r Y) b.tip) :
    Realizable G L p a d e := by
  have ht := Shore.nonseparable hg.base hg.cubic
  rcases h.terminal with rfl|rfl
  · exact .inr (.inl ⟨h.cubic,b.law ht hg.cubic (fun hh => (h.branch.inside _ hh).2 rfl)
      hg.ne hl h.inactive hs _ _⟩)
  exact .inl (b.law ht hg.cubic (fun hh => (h.branch.inside _ hh).1 rfl)
    hg.ne.symm hl.rev h.inactive hs _ _)

/-- A failed two-site conclusion gives an actual smaller induced graph,
with two named degree-two terminals, violating the strict inequality. -/
theorem Components.smaller (h : Components G p a C L.Effective)
    (ht : Triangles G C) (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (hc : Inner p a c) (he : L.Effective c) (hn : ¬ Realizable G L p a d e) :
    ∃ A : Finset V, A.card + 2 ≤ Fintype.card V ∧
      ∃ u v : ↥A, KernelPiece (part G A) u v ∧ ¬ Strict (part G A) u v := by
  obtain ⟨x,r,Y,hr⟩ := h.residual hl ha hp hc he hn
  have b := hr.leaf h hl ha hp he hn
  have hh : ¬ Strict (part G (insert r Y)) (Leaf.port r Y) b.tip :=
    fun hs => hn (hr.close h hl ha hp b hs)
  refine ⟨insert r Y,?_,_,_,hr.kernel h b ht hh,hh⟩
  have hco : c ∉ insert r Y := by simp [b.before,b.distinct.symm]
  have hj : ∃ j, j ∉ insert c (insert r Y) := by
    have hp' : p ∉ Y := fun hy => (hr.branch.inside _ hy).1 rfl
    have ha' : a ∉ Y := fun hy => (hr.branch.inside _ hy).2 rfl
    rcases hr.terminal with rfl|rfl
    · exact ⟨a,by simp [ha',h.ne.symm,hc.2.symm]⟩
    exact ⟨p,by simp [hp',h.ne,hc.1.symm]⟩
  obtain ⟨j,hj⟩ := hj
  have := card_lt_univ_of_notMem hj
  rw [card_insert_of_notMem hco] at this
  omega

/-- The two-site step follows from equation (3) only on induced
subgraphs at least two vertices smaller. -/
theorem Components.two_sites (h : Components G p a C L.Effective)
    (ht : Triangles G C) (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (hc : Inner p a c) (he : L.Effective c)
    (hs : ∀ A : Finset V, A.card + 2 ≤ Fintype.card V →
      ∀ u v : ↥A, KernelPiece (part G A) u v → Strict (part G A) u v) :
    Realizable G L p a d e := by
  by_contra hn
  obtain ⟨A,hA,u,v,hk,hno⟩ := h.smaller ht hl ha hp hc he hn
  exact hno (hs _ hA _ _ hk)

/-- Section 11 with a as the ordinary exit. The reversed choice
requires that p be cubic, and so excludes a protected pair at p. -/
theorem section_eleven (hg : G.Connected) (hb : Bridgeless G) (hd : Subcubic G)
    (hpair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hactive : ∀ i ∈ C, (neigh G i).card = 2 → L.Effective i)
    (htri : Triangles G C)
    (haway : ∀ S : Finset V, p ∉ S → a ∉ S →
      ∀ i ∈ S, (neigh G i).card = 3 → Shore.d G S ≠ 2)
    (hne : p ≠ a) (hl : L.Linked p a) (ha : Exit L a d) (hp : Exit L p e)
    (he : ∃ i, Inner p a i ∧ L.Effective i)
    (hs : ∀ A : Finset V, A.card + 2 ≤ Fintype.card V →
      ∀ u v : ↥A, KernelPiece (part G A) u v → Strict (part G A) u v) :
    Realizable G L p a d e := by
  have hc := base hg hb
  have hi : Components G p a C L.Effective := by
    refine ⟨hne,hc,hd,hpair,hactive,?_⟩
    intro S hp ha i hi h₃
    exact Nat.lt_of_le_of_ne (hc _ i (mem_univ _) hi p (mem_univ _) hp)
      (haway S hp ha i hi h₃).symm
  obtain ⟨i,hi',he'⟩ := he
  exact hi.two_sites htri hl ha hp hi' he' hs

end Gap.Source
