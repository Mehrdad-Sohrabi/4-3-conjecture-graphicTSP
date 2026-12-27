import Gap.SeparationCycle
import Gap.TerminalOrder
import Gap.Forest

/-! # Consequences of vertex connectivity in the labelled model

Bridgeless subcubic blocks have no cut vertex. A bipolar order is available
for arbitrary terminals. After splitting a root, a first ear can be chosen
to contain a specified label or to make an allowed turn.
-/

namespace Gap.Separation
open Finset Links Labelled

variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E}

/-- Each nonempty color class after deleting r has at least two labels
back to r, provided no remaining edge joins different colors. -/
private theorem large_side (hg : (graph L).Connected) (hb : noBridge L.a L.b)
    (r : V) (c : V → Prop) (hc : ∀ e, L.a e ≠ r → L.b e ≠ r → (c (L.a e) ↔ c (L.b e)))
    {i : V} (hir : i ≠ r) (hi : c i) :
    ∃ A : Finset E, A.card = 2 ∧ ∀ e ∈ A, ∃ v, L.joins e r v ∧ c v := by
  classical
  let S := univ.filter (fun v => v ≠ r ∧ c v)
  have hS : i ∈ S := by simp [S,hir,hi]
  have hn : S ≠ univ := by
    intro he
    have : r ∈ S := by simp [he]
    simp [S] at this
  have cross (e : E) (he : L.a e ∈ S ↔ L.b e ∉ S) :
      ∃ v, L.joins e r v ∧ c v := by
    specialize hc e
    simp only [S,mem_filter,mem_univ,true_and] at he
    by_cases h : L.a e = r
    · exact ⟨L.b e,Or.inl ⟨h,rfl⟩,by grind⟩
    · exact ⟨L.a e,Or.inr ⟨rfl,by grind⟩,by grind⟩
  obtain ⟨u,hu,v,hv,_,e,he⟩ := Forest.crossing hg hS hn
  have h₁ : L.a e ∈ S ↔ L.b e ∉ S := by unfold Ends.joins at he; grind
  have h₂ : ∃ d, d ≠ e ∧ (L.a d ∈ S ↔ L.b d ∉ S) := by
    by_cases ha : L.a e ∈ S
    · exact hb S e ha (h₁.mp ha)
    · obtain ⟨d,hd,h⟩ := hb Sᶜ e (by simpa) (by simp; tauto)
      simp only [mem_compl] at h
      exact ⟨d,hd,by tauto⟩
  obtain ⟨d,hd,h⟩ := h₂
  refine ⟨{d,e}, card_pair hd, ?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl|he'
  · exact cross _ h
  · rw [mem_singleton.mp he']
    exact cross _ h₁

/-- A connected bridgeless subcubic labelled multigraph is nonseparable. -/
theorem of_subcubic [Fintype E] (hl : ∀ e, L.a e ≠ L.b e) (hg : (graph L).Connected)
    (hb : noBridge L.a L.b) (hd : ∀ v, (inc L.a L.b v).card ≤ 3) :
    Nonseparable L := by
  classical
  refine ⟨hl,hg,two_iff.mpr ?_⟩
  intro r c hc
  suffices step : ∀ i j, i ≠ r → j ≠ r → c i → c j from
    fun i j hi hj => ⟨step i j hi hj,step j i hj hi⟩
  intro i j hir hjr hi
  by_contra hj
  obtain ⟨A,hA,h₁⟩ := large_side hg hb r c hc hir hi
  obtain ⟨B,hB,h₂⟩ := large_side hg hb r (fun v => ¬c v)
    (fun e ha hb => not_congr (hc e ha hb)) hjr hj
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨v,hv,hcv⟩ := h₁ e he
    obtain ⟨w,hw,hcw⟩ := h₂ e he'
    unfold Ends.joins at hv hw
    grind
  have hsub : A ∪ B ⊆ inc L.a L.b r := by
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp he with ha|hb
    · obtain ⟨v,hv,_⟩ := h₁ e ha
      unfold Ends.joins at hv; tauto
    · obtain ⟨v,hv,_⟩ := h₂ e hb
      unfold Ends.joins at hv; tauto
  have h := (card_le_card hsub).trans (hd r)
  rw [card_union_of_disjoint hdis,hA,hB] at h
  omega

/-- A bipolar order on the original labelled edges for arbitrary terminals.
The two-vertex case and parallel labels need no special treatment. -/
theorem bipolar (h : Nonseparable L) {s t : V} (hst : s ≠ t) :
    ∃ f : V → ℕ, Function.Injective f ∧
      (∀ i, i ≠ t → ∃ j, (∃ e, L.joins e i j) ∧ f j < f i) ∧
      (∀ i, i ≠ s → ∃ j, (∃ e, L.joins e i j) ∧ f i < f j) := by
  have neigh (u v : V) (huv : u ≠ v) : (Slots.neigh (graph L) u).Nonempty := by
    have hne : ({u} : Finset V) ≠ univ := by
      intro he
      have : v ∈ ({u} : Finset V) := by simp [he]
      exact huv (mem_singleton.mp this).symm
    obtain ⟨w,hw,z,_,hwz⟩ := Forest.crossing h.connected (mem_singleton_self u) hne
    exact ⟨z,Slots.mem_neigh.mpr (mem_singleton.mp hw ▸ hwz)⟩
  obtain ⟨f,hf,hd,hu⟩ := Terminal.st h.noCut hst (neigh _ _ hst)
  refine ⟨f,hf,?_,?_⟩
  · intro i hi
    obtain ⟨j,hij,hlt⟩ := hd i hi
    exact ⟨j,hij.2,hlt⟩
  intro i hi
  by_cases hit : i = t
  · subst i
    obtain ⟨j,hj⟩ := neigh _ _ hst.symm
    have htj := Slots.mem_neigh.mp hj
    obtain ⟨u,_,hu⟩ := exists_min_image univ f ⟨t,mem_univ t⟩
    have he : u = t := by
      by_contra hut
      obtain ⟨v,_,hv⟩ := hd u hut
      exact hv.not_ge (hu v (mem_univ _))
    subst u
    exact ⟨j,htj.2,lt_of_le_of_ne (hu _ (mem_univ _)) (hf.ne htj.ne)⟩
  obtain ⟨j,hij,hlt⟩ := hu i hi hit
  exact ⟨j,hij.2,hlt⟩

variable [Fintype E] {z q : V} {side : E → Bool}

/-- A root bipartition and any single prescribed label. -/
theorem first_ear (h : Nonseparable L) (hp : Proper L z side) (d : E) :
    ∃ A, none ∉ A ∧ some d ∈ A ∧ Path (split L z side) A (some z) none := by
  have hs := (split_preserves h hp).1
  obtain ⟨f,hf,hd,hu⟩ := exists_st_of_adj hs.noCut (adj hs.loopless none)
  exact path_through hs.loopless (Option.some_ne_none d) f hf hd hu

omit [Fintype V] [Fintype E] in
private theorem unchanged (hq : q ≠ z) (d : E) :
    ((split L z side).a (some d) = some q ∨ (split L z side).b (some d) = some q) ↔
      (L.a d = q ∨ L.b d = q) := by
  simp only [split,move]
  split_ifs <;> grind

/-- A prescribed bipartition at the root together with a connected graph
of allowed turns at any other vertex. -/
theorem first_ear_turn (h : Nonseparable L) (hp : Proper L z side) (hq : q ≠ z)
    {allow : E → E → Prop} (hc : Allowed L q allow) :
    ∃ A, none ∉ A ∧ Path (split L z side) A (some z) none ∧
      ∃ d k, some d ∈ A ∧ some k ∈ A ∧ d ≠ k ∧
        (L.a d = q ∨ L.b d = q) ∧ (L.a k = q ∨ L.b k = q) ∧ allow d k := by
  let allow' (x y : Option E) := ∃ d k, x = some d ∧ y = some k ∧ allow d k
  have hc' : Allowed (split L z side) (some q) allow' := by
    intro c hs
    have old : Proper L q (fun e => c (some e)) := by
      intro b
      obtain ⟨_|d,he,hi⟩ := hs b
      · simp [split,hq.symm] at hi
      exact ⟨d,he,(unchanged hq d).mp hi⟩
    obtain ⟨d,k,hd,hk,hi,hj,ha⟩ := hc _ old
    exact ⟨some d,some k,hd,hk,(unchanged hq d).mpr hi,(unchanged hq k).mpr hj,
      d,k,rfl,rfl,ha⟩
  obtain ⟨A,hA,p,x,hx,y,hy,hne,hi,hj,d,k,rfl,rfl,ha⟩ :=
    allowed_turn (split_preserves h hp).1 (e := none) (by simp [split,hq])
      (by simp [split]) hc'
  exact ⟨A,hA,p,d,k,hx,hy,by grind,(unchanged hq d).mp hi,(unchanged hq k).mp hj,ha⟩

end Gap.Separation
