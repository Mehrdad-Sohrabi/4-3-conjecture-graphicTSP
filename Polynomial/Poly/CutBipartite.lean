import Poly.CutSimple
import Gap.AdaptiveColour

/-! # Two-colouring a cubic kernel without a large block

For a binary split, a block of a child is also a block of the parent.
Submodularity restricts a separating cut to the chosen shore, and replacing
the two crossing edges by the virtual edge cannot increase this cost.
Consequently one can colour the two children recursively, then flip one
colouring, if necessary, to make both original crossing edges bichromatic.
-/
namespace Poly.Cut
open GraphicTSP Finset
open Gap.Adaptive.Policy (Coloured)

variable {G : MGraph} {S : Ids} {A X : Finset ℕ} {b : Bool}

theorem pair_delta_le (hp : pair G S) (ha : A ⊆ Uset G S b) :
    (delta (child G S b) A).card ≤ (delta G A).card := by
  obtain ⟨u,v,hpin,hvirt⟩ := pair_shape hp b
  rw [child_delta,account ha,hpin,hvirt]
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [cost,fee,count,hu,hv]

theorem pair_boundary (h : Kernel G) (hp : pair G S) (b : Bool) :
    (delta G (Uset G S b)).card = 2 := by
  have he : delta G (Uset G S b) = delta G S.toFinset := by
    ext e
    simp only [boundary,in_U,h.wf.fst_mem,h.wf.snd_mem,true_and,List.mem_toFinset]
    cases b <;> simp; tauto
  rw [he,← cuts_size]
  exact beq_iff_eq.mp hp

theorem Block.lift_pair (hx : Block (child G S b) X) (h : Kernel G)
    (hs : Split G S) (hp : pair G S) : Block G X := by
  have sub : X ⊆ Uset G S b := by
    intro i hi
    exact (child_mem.mp (List.mem_toFinset.mp (hx.sub hi))).resolve_right (by simp [hp])
  have sub' := subset_U sub
  let v := hub G S b
  have hv : v ∈ G.verts := (in_U.mp (hub_in hs b)).1
  have hv' : v ∉ Uset G S b := hub_out hs b
  have key (T : Finset ℕ) (ht : T ⊆ G.verts.toFinset) (ht' : v ∉ T)
      (x : ℕ) (h₁ : x ∈ X) (y : ℕ) (h₂ : y ∈ X) (hi : x ∈ T) (hj : y ∉ T) :
      3 ≤ (delta G T).card := by
    have hh := hx.bound (T ∩ Uset G S b) x h₁ y h₂ (mem_inter.mpr ⟨hi,sub h₁⟩)
      (fun ha => hj (mem_inter.mp ha).1)
    have hu := h.strong (T ∪ Uset G S b) ⟨union_subset ht (subset_U Subset.rfl),
      ⟨x,mem_union_left _ hi⟩,v,hv,fun hv => (mem_union.mp hv).elim ht' hv'⟩
    have hl := pair_delta_le hp (show T ∩ Uset G S b ⊆ Uset G S b from inter_subset_right)
    have hd := submod G T (Uset G S b)
    rw [pair_boundary h hp] at hd
    omega
  refine ⟨hx.large,sub',?_⟩
  intro A x h₁ y h₂ hi hj
  by_cases hmem : v ∈ A
  · rw [← complement h.wf A]
    exact key _ sdiff_subset (fun hz => (mem_sdiff.mp hz).2 hmem) y h₂ x h₁
      (mem_sdiff.mpr ⟨sub' h₂,hj⟩) (fun hz => (mem_sdiff.mp hz).2 hi)
  rw [← complement h.wf A,← complement h.wf (G.verts.toFinset \ A)]
  exact key _ sdiff_subset
    (fun hz => (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv,hmem⟩))
    x h₁ y h₂ (mem_sdiff.mpr ⟨sub' h₁,fun hz => (mem_sdiff.mp hz).2 hi⟩)
    (fun hz => (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨sub' h₂,hj⟩))

private theorem on_edge {f : ℕ → Bool} (hf : Coloured G f) {e : ℕ × ℕ}
    (he : e ∈ G.edges) : f e.1 ≠ f e.2 := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
  exact hf i

private theorem colour_pin {i j : ℕ} (hp : pair G S) (he : cuts G S = [i,j])
    {f : ℕ → Bool} (hf : Coloured (child G S b) f) :
    f (pin G S b i) ≠ f (pin G S b j) := by
  exact on_edge hf (e:=(pin G S b i,pin G S b j)) (by simp [child,virtuals,hp,he])

private theorem colour_inner {i : ℕ} (hi : i ∈ ids G)
    (hl : S.contains (G.endsN i).1 = b) (hr : S.contains (G.endsN i).2 = b)
    {f : ℕ → Bool} (hf : Coloured (child G S b) f) :
    f (G.endsN i).1 ≠ f (G.endsN i).2 := by
  apply on_edge hf
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_filter.mpr
    ⟨hi, by rw [hl,hr];simp⟩,rfl⟩))

private theorem align {x y z t : Bool} (h : x ≠ y) (h' : z ≠ t) (hn : x ≠ z) :
    y ≠ t := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all

theorem colour_pair_splice (hp : pair G S) {f g : ℕ → Bool}
    (hl : Coloured (child G S true) f) (hr : Coloured (child G S false) g) :
    ∃ F, Coloured G F := by
  have he : (cuts G S).length = 2 := beq_iff_eq.mp hp
  have key (l : List ℕ) (h : l.length = 2) : ∃ i j, l = [i,j] := by
    rcases l with _|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩ <;> simp_all
  obtain ⟨i,j,hh⟩ := key _ he
  obtain ⟨g',hg',hneq⟩ : ∃ g' : ℕ → Bool, Coloured (child G S false) g' ∧
      f (pin G S true i) ≠ g' (pin G S false i) := by
    by_cases h : f (pin G S true i) = g (pin G S false i)
    · refine ⟨fun u => !(g u),fun e => ?_,?_⟩
      · simpa using hr e
      · simp [h]
    exact ⟨g,hr,h⟩
  have links (e) (he : e ∈ cuts G S) : f (pin G S true e) ≠ g' (pin G S false e) := by
    rw [hh,List.mem_cons,List.mem_singleton] at he
    rcases he with rfl|rfl
    · exact hneq
    exact align (colour_pin hp hh hl) (colour_pin hp hh hg') hneq
  refine ⟨fun v => if S.contains v then f v else g' v,fun e => ?_⟩
  have hm := G.ends_mem e
  rw [← ids_ends] at hm
  obtain ⟨k,hk,heq⟩ := List.mem_map.mp hm
  rw [← heq]
  dsimp only
  cases ha : S.contains (G.endsN k).1 <;> cases hb : S.contains (G.endsN k).2
  · exact colour_inner hk ha hb hg'
  · have h₁ := links k (List.mem_filter.mpr ⟨hk,by rw [cross,ha,hb];decide⟩)
    simp only [pin,ha] at h₁ ⊢; simpa using h₁.symm
  · have h₁ := links k (List.mem_filter.mpr ⟨hk,by rw [cross,ha,hb];decide⟩)
    simp only [pin,ha] at h₁ ⊢; simpa using h₁
  · exact colour_inner hk ha hb hl

theorem bipartite (h : Kernel G) (hn : ¬ ∃ X, Block G X) :
    ∃ f, Gap.Adaptive.Policy.Coloured G f := by
  generalize hsize : G.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hp : candidates G 2 = []
    · have ht : G.card ≤ 2 := by
        by_contra! hh
        exact hn ⟨_,strong_block h hh (no_pair h hp)⟩
      by_cases he : Nonempty G.Edge
      · exact Gap.Adaptive.Policy.colour_pair h.wf
          (by rw [List.toFinset_card_of_nodup h.wf.nodup];exact ht) he.some
      exact ⟨fun _ => false,fun e => (he ⟨e⟩).elim⟩
    obtain ⟨S,hs⟩ := List.exists_mem_of_ne_nil _ hp
    have hg := (List.mem_filter.mp hs).2
    have hsplit : Split G S := Or.inl hg
    have hpair : pair G S := beq_iff_eq.mpr (of_decide_eq_true hg).1
    have aux (b : Bool) : ∃ f, Coloured (child G S b) f := by
      refine ih _ (lt_of_lt_of_eq (hsplit.shrink b) hsize) (child_kernel h hsplit b) ?_ rfl
      rintro ⟨X,hx⟩
      exact hn ⟨X,hx.lift_pair h hsplit hpair⟩
    obtain ⟨f,hf⟩ := aux true
    obtain ⟨g,hg⟩ := aux false
    exact colour_pair_splice hpair hf hg

end Poly.Cut
