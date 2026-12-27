import Gap.EarBlock

/-!
# Two disjoint paths with a connected constraint on the starts

This is the two-target form of the routing argument in Lemma 7.1.
The sides of the bipolar order route to opposite targets. All paths
are simple, and each stops at its first contact with either target.
-/
noncomputable section
namespace Gap.Ear
open Finset Numbering
open scoped Classical
variable {V I : Type} {G : SimpleGraph V} {s t x y : V} {u : I → V}
  {S : Finset (Option V)} {g : Option V → ℕ}

/-- Two simple vertex-disjoint paths. The first leads to s and the
second to t. A route may have length zero if its start is a target. -/
def Pair (G : SimpleGraph V) (s t x y : V) :=
  ∃ l m, Route G x s l ∧ Route G y t m ∧ l.Nodup ∧ m.Nodup ∧ List.Disjoint l m

/-- The cut condition on allowable pairs concerns the labels. Several
labels may have the same underlying vertex. -/
def Connected (allow : I → I → Prop) :=
  ∀ p : I → Prop, (∃ i, p i) → (∃ j, ¬p j) → ∃ i j, p i ∧ ¬p j ∧ allow i j

lemma escape (G : SimpleGraph V) (side : V → Prop) (rank : V → ℕ) (t : V)
    (step : ∀ i, side i → i ≠ t → ∃ j, G.Adj i j ∧ side j ∧ rank j < rank i)
    (x) (hx : side x) :
    ∃ l, Route G x t l ∧ l.Nodup ∧ ∀ j ∈ l, side j ∧ rank j ≤ rank x := by
  induction x using WellFounded.induction (measure rank).wf with
  | h x ih =>
    by_cases he : x = t
    · subst x
      exact ⟨[t],.one _,by simp,by simp [hx]⟩
    obtain ⟨y,hxy,hy,hlt⟩ := step x hx he
    obtain ⟨l,p,hn,hl⟩ := ih y hlt hy
    have hne : x ∉ l := fun h => hlt.not_ge (hl x h).2
    refine ⟨x :: l,.step hxy p,List.nodup_cons.mpr ⟨hne,hn⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact ⟨hx,le_rfl⟩
    exact ⟨(hl j h).1,(hl j h).2.trans hlt.le⟩

lemma bounds (h : Partial (aux G u s t) (some s) (some t) (some s) S g) :
    ∀ i ∈ S, g (some t) ≤ g i ∧ g i ≤ g (some s) := by
  obtain ⟨a,ha,hmin⟩ := exists_min_image S g ⟨_,h.lo⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image S g ⟨_,h.hi⟩
  have hlo : a = some t := by
    by_contra hn
    obtain ⟨j,hj,_,hlt⟩ := h.down _ ha hn
    exact hlt.not_ge (hmin _ hj)
  have hhi : b = some s := by
    by_contra hn
    obtain ⟨j,hj,_,hlt⟩ := h.up _ hb hn hn
    exact hlt.not_ge (hmax _ hj)
  subst a b
  exact fun _ hi => ⟨hmin _ hi,hmax _ hi⟩

lemma route_pair (h : Partial (aux G u s t) (some s) (some t) (some s) S g)
    (h0 : none ∈ S) (hx : some x ∈ S) (hy : some y ∈ S)
    (hu : g none < g (some x)) (hd : g (some y) < g none) :
    Pair G s t x y := by
  let up (i) := some i ∈ S ∧ g none < g (some i)
  let down (i) := some i ∈ S ∧ g (some i) < g none
  have hb := bounds h _ h0
  have step₁ (i) (hi : up i) (his : i ≠ s) :
      ∃ j, G.Adj i j ∧ up j ∧ g (some s) - g (some j) < g (some s) - g (some i) := by
    obtain ⟨_|j,hj,he,hlt⟩ := h.up _ hi.1 (mt Option.some.inj his) (mt Option.some.inj his)
    · exact (hi.2.not_ge hlt.le).elim
    have hit : i ≠ t := by intro e; subst i; exact hi.2.not_ge hb.1
    have hle := (bounds h _ hj).2
    refine ⟨j,?_,⟨hj,hi.2.trans hlt⟩,by omega⟩
    exact Or.resolve_right he (fun h => h.2.elim (fun a => his a.1) (fun b => hit b.1))
  have step₂ (i) (hi : down i) (hit : i ≠ t) :
      ∃ j, G.Adj i j ∧ down j ∧ g (some j) < g (some i) := by
    obtain ⟨_|j,hj,he,hlt⟩ := h.down _ hi.1 (mt Option.some.inj hit)
    · exact (hi.2.not_ge hlt.le).elim
    have his : i ≠ s := by intro e; subst i; exact hi.2.not_ge hb.2
    refine ⟨j,?_,⟨hj,hlt.trans hi.2⟩,hlt⟩
    exact Or.resolve_right he (fun h => h.2.elim (fun a => his a.1) (fun b => hit b.1))
  obtain ⟨l,hl,hn,hl'⟩ := escape G up (fun v => g (some s) - g (some v)) s step₁ x ⟨hx,hu⟩
  obtain ⟨m,hm,hk,hm'⟩ := escape G down (fun v => g (some v)) t step₂ y ⟨hy,hd⟩
  exact ⟨l,m,hl,hm,hn,hk,fun {a} ha hb => (hl' a ha).1.2.not_ge (hm' a hb).1.2.le⟩

variable [Fintype V]

/-- There is a single nontrivial cut of the labels such that *every*
crossing pair can be routed to the two targets in the indicated order. -/
theorem routable_cut (hst : s ≠ t) (hs : ∀ i, ToEither G s t (u i))
    (hb : Unblocked G u s t) :
    ∃ p : I → Prop, (∃ i, p i) ∧ (∃ j, ¬p j) ∧
      ∀ i j, p i → ¬p j → Pair G s t (u i) (u j) := by
  have hd : (aux G u s t).Adj (some s) (some t) :=
    Or.inr ⟨hst,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨A,f,h⟩ := maximal hd
  have h0 := aux_block h hs hb
  have hn (i) := aux_starts h h0 i (hs i)
  let p (i) := f none < f (some (u i))
  refine ⟨p,?_,?_,?_⟩
  · obtain ⟨_|a,_,he,hlt⟩ := h.order.up _ h0 (by simp) (by simp)
    · exact (lt_irrefl _ hlt).elim
    obtain ⟨i,rfl⟩ := he
    exact ⟨i,hlt⟩
  · obtain ⟨_|a,_,he,hlt⟩ := h.order.down _ h0 (by simp)
    · exact (lt_irrefl _ hlt).elim
    obtain ⟨i,rfl⟩ := he
    exact ⟨i,hlt.not_gt⟩
  · intro i j hi hj
    have hne : f (some (u j)) ≠ f none :=
      fun e => Option.some_ne_none _ (h.order.inj _ (hn j) _ h0 e)
    exact route_pair h.order h0 (hn i) (hn j) hi (lt_of_le_of_ne (le_of_not_gt hj) hne)

theorem allowed_pair {allow : I → I → Prop}
    (hst : s ≠ t) (hs : ∀ i, ToEither G s t (u i))
    (hb : Unblocked G u s t) (ha : Connected allow) :
    ∃ i j, allow i j ∧ Pair G s t (u i) (u j) := by
  obtain ⟨p,hi,hj,h⟩ := routable_cut hst hs hb
  obtain ⟨i,j,h1,h2,h3⟩ := ha p hi hj
  exact ⟨i,j,h3,h i j h1 h2⟩

end Gap.Ear
