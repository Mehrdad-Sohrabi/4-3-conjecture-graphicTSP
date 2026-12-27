import Poly.CutRows

/-! # Strict credit on a simple bridgeless cubic graph

A smallest shore of a two-edge cut cannot be split by another two-edge
cut, by submodularity. Simplicity excludes a shore of order two. This
produces a block of at least three vertices without constructing paths
or a subdivision.
-/

namespace Poly.Cut
open GraphicTSP GraphicTSP.Matching Finset Poly.Coupling Poly.Coupling.Source
variable {G : MGraph} {A X T : Finset ℕ}

theorem unique_simple (hs : G.IsSimple) :
    Function.Injective (fun e : G.Edge => s((G.ends e).1,(G.ends e).2)) := by
  let l := G.edges.map (fun p => s(p.1,p.2))
  let i (e : G.Edge) : Fin l.length := ⟨e.val, by simp [l]⟩
  have eq (e : G.Edge) : l.get (i e) = s((G.ends e).1,(G.ends e).2) := by
    simp [l,MGraph.ends,i]
  intro e f h
  have he : i e = i f := List.nodup_iff_injective_get.mp hs.2
    ((eq e).trans (h.trans (eq f).symm))
  have hp := congrArg Fin.val he
  exact Fin.ext hp

theorem two_internal (hs : G.IsSimple) (ha : A.card = 2) :
    (univ.filter fun e : G.Edge => True ∧ (G.ends e).1 ∈ A ∧ (G.ends e).2 ∈ A).card ≤ 1 := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp ha
  have eq (e : G.Edge) (he : True ∧ (G.ends e).1 ∈ ({x,y} : Finset ℕ) ∧
      (G.ends e).2 ∈ ({x,y} : Finset ℕ)) :
      s((G.ends e).1,(G.ends e).2) = s(x,y) := by
    have h := hs.1.fst_ne_snd e
    simp only [mem_insert,mem_singleton] at he
    rw [Sym2.eq_iff]
    grind
  exact card_le_one.mpr fun e he f hf =>
    unique_simple hs ((eq e (mem_filter.mp he).2).trans (eq f (mem_filter.mp hf).2).symm)

theorem simple_shore (h : Kernel G) (hs : G.IsSimple) (ha : Proper G A)
    (he : (delta G A).card = 2) : 3 ≤ A.card := by
  have hl := pair_large h ha he
  by_contra! hh
  have hi := two_internal hs (show A.card = 2 by omega)
  have hd := sum_degIn h.wf.fst_ne_snd (fun _ => True) A
  rw [sum_congr rfl (fun v hv => (degIn_true v).trans
    (h.cubic v (List.mem_toFinset.mp (ha.1 hv)))),sum_const,smul_eq_mul] at hd
  have hδ : (univ.filter fun e : G.Edge => True ∧ ((G.ends e).1 ∈ A ↔ (G.ends e).2 ∉ A)) =
      delta G A := by
    ext e
    simp only [mem_filter,boundary,mem_univ]
    tauto
  have hp : A.card * 3 = 2 * (univ.filter fun e : G.Edge =>
      True ∧ (G.ends e).1 ∈ A ∧ (G.ends e).2 ∈ A).card + (delta G A).card := by
    rw [← hδ]
    rw [hd]
    apply congrArg₂ (· + ·)
    · apply congrArg (2 * ·)
      apply congrArg Finset.card
      ext e
      simp only [mem_filter]
    apply congrArg Finset.card
    ext e
    simp only [mem_filter]
  omega

theorem submod (G : MGraph) (A T : Finset ℕ) :
    (delta G (A ∩ T)).card + (delta G (A ∪ T)).card ≤
      (delta G A).card + (delta G T).card := by
  have key (e : ℕ × ℕ) : fee (A ∩ T) e + fee (A ∪ T) e ≤ fee A e + fee T e := by
    by_cases h₁ : e.1 ∈ A <;> by_cases h₂ : e.2 ∈ A <;>
      by_cases h₃ : e.1 ∈ T <;> by_cases h₄ : e.2 ∈ T <;> simp [fee,h₁,h₂,h₃,h₄]
  simp only [delta_cost,cost]
  induction G.edges with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons]
    have := key e
    omega


/-- If A is minimal among the shores of two-edge cuts and has at least
three vertices, then any cut separating two vertices of A has size ≥ 3. -/
theorem minimal_block (h : Kernel G) (ha : Proper G A) (he : (delta G A).card = 2)
    (hl : 3 ≤ A.card)
    (hm : ∀ T ⊂ A, Proper G T → (delta G T).card ≠ 2) : Block G A := by
  obtain ⟨hsub,_,u,hu,hua⟩ := ha
  have key (S : Finset ℕ) (hs : S ⊆ G.verts.toFinset) (hu' : u ∉ S)
      {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hi : x ∈ S) (hj : y ∉ S) :
      3 ≤ (delta G S).card := by
    have hh : Proper G (A ∩ S) := ⟨inter_subset_left.trans hsub,
      ⟨x,mem_inter.mpr ⟨hx,hi⟩⟩,u,hu,fun hz => hua (mem_inter.mp hz).1⟩
    have ht : Proper G (A ∪ S) := ⟨union_subset hsub hs,⟨x,mem_union_left _ hx⟩,
      u,hu,fun hz => (mem_union.mp hz).elim hua hu'⟩
    have hn := hm (A ∩ S) ((ssubset_iff_of_subset inter_subset_left).mpr
      ⟨y,hy,fun hz => hj (mem_inter.mp hz).2⟩) hh
    have hi' := h.strong _ hh
    have hj' := h.strong _ ht
    have hc := submod G A S
    omega
  refine ⟨hl,hsub,?_⟩
  intro T x hx y hy hi hj
  by_cases ht : u ∈ T
  · rw [← complement h.wf T]
    exact key _ sdiff_subset (fun hz => (mem_sdiff.mp hz).2 ht)
      hy hx (mem_sdiff.mpr ⟨hsub hy,hj⟩) (fun hz => (mem_sdiff.mp hz).2 hi)
  rw [← complement h.wf T,← complement h.wf (G.verts.toFinset \ T)]
  exact key _ sdiff_subset (fun hz => (mem_sdiff.mp hz).2
    (mem_sdiff.mpr ⟨List.mem_toFinset.mpr hu,ht⟩)) hx hy
    (mem_sdiff.mpr ⟨hsub hx,fun hz => (mem_sdiff.mp hz).2 hi⟩)
    (fun hz => (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨hsub hy,hj⟩))

theorem block_inside (h : Kernel G) (ha : Proper G A) (he : (delta G A).card = 2)
    (hl : ∀ T ⊆ A, Proper G T → (delta G T).card = 2 → 3 ≤ T.card) :
    ∃ X ⊆ A, Block G X := by
  classical
  let F := A.powerset.filter fun X => Proper G X ∧ (delta G X).card = 2
  have hF : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ha,he⟩
  obtain ⟨X,hX,hmin⟩ := exists_min_image F Finset.card ⟨A,hF⟩
  obtain ⟨hs,hx,hx'⟩ := mem_filter.mp hX
  have hs' : X ⊆ A := mem_powerset.mp hs
  refine ⟨X,hs',minimal_block h hx hx' (hl _ hs' hx hx') ?_⟩
  intro T ht ht' he'
  exact Nat.not_lt_of_ge (hmin T (mem_filter.mpr
    ⟨mem_powerset.mpr (ht.1.trans hs'),ht',he'⟩)) (card_lt_card ht)

theorem simple_block (h : Kernel G) (hs : G.IsSimple) (hn : 4 ≤ G.card) :
    ∃ X, Block G X := by
  by_cases hc : Strong G 3
  · exact ⟨_,strong_block h (by omega) hc⟩
  unfold Strong at hc
  push Not at hc
  obtain ⟨A,ha,hh⟩ := hc
  have := h.strong _ ha
  obtain ⟨X,_,hx⟩ := block_inside h ha (by omega) (fun _ _ => simple_shore h hs)
  exact ⟨X,hx⟩

theorem simple_credit (h : Kernel G) (hs : G.IsSimple) (hn : 4 ≤ G.card) :
    2 ≤ potential G.card (Source.evaluate G) (Source.cycles G) := by
  obtain ⟨X,hx⟩ := simple_block h hs hn
  exact strict_credit h hx

end Poly.Cut
