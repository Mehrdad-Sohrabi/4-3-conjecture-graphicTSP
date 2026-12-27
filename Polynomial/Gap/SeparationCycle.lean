import Gap.Separation

/-! # A common cycle through any two labels

Order from one end of the first edge to the other. Start with the
second edge and extend the path at its highest or lowest vertex, always
adding a vertex outside the current interval. Maximality forces both
ends to be the required terminals. The certificate uses a nonempty,
connected set of labels of degree two at every incident vertex.
-/

namespace Gap.Separation
open Finset Links Labelled

variable {V E : Type} [DecidableEq V] {L : Ends V E} {u v w : V} {A : Finset E} {e : E}

/-- Degree counting only the specified labels. -/
def degree (L : Ends V E) (A : Finset E) (i : V) : ℕ :=
  (A.filter (fun d => L.a d = i ∨ L.b d = i)).card

/-- Every coloring constant along the edges is constant on their support. -/
def Linked (L : Ends V E) (A : Finset E) : Prop :=
  ∀ c : V → Prop, (∀ d ∈ A, c (L.a d) ↔ c (L.b d)) →
    ∀ i j, degree L A i ≠ 0 → degree L A j ≠ 0 → (c i ↔ c j)

structure Cycle (L : Ends V E) (A : Finset E) : Prop where
  nonempty : A.Nonempty
  two : ∀ i, degree L A i = 0 ∨ degree L A i = 2
  connected : Linked L A

structure Path (L : Ends V E) (A : Finset E) (u v : V) : Prop where
  ne : u ≠ v
  first : degree L A u = 1
  last : degree L A v = 1
  two : ∀ i, i ≠ u → i ≠ v → degree L A i = 0 ∨ degree L A i = 2
  connected : Linked L A

theorem degree_pos (he : e ∈ A) (hj : L.joins e u v) : degree L A u ≠ 0 := by
  apply Nat.ne_of_gt
  apply card_pos.mpr
  exact ⟨e,mem_filter.mpr ⟨he,by unfold Ends.joins at hj; tauto⟩⟩

theorem Path.symm (p : Path L A u v) : Path L A v u :=
  ⟨p.ne.symm,p.last,p.first,fun i hi hj => p.two i hj hi,p.connected⟩

theorem Path.single (huv : u ≠ v) (hj : L.joins e u v) : Path L {e} u v := by
  have d (i : V) : degree L {e} i = if i = u ∨ i = v then 1 else 0 := by
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [degree,filter_singleton] <;> grind
  refine ⟨huv,by simp [d],by simp [d],fun i hi hj => Or.inl (by simp [d,hi,hj]),?_⟩
  intro c hc i j hi hj'
  specialize hc e (mem_singleton_self e)
  rw [d] at hi hj'
  unfold Ends.joins at hj
  grind

section
variable [DecidableEq E]

theorem degree_insert (he : e ∉ A) (hj : L.joins e u v) (i : V) :
    degree L (insert e A) i = degree L A i + if i = u ∨ i = v then 1 else 0 := by
  simp only [degree,filter_insert]
  split_ifs with h k
  · exact card_insert_of_notMem (fun h => he (mem_filter.mp h).1)
  · unfold Ends.joins at hj; grind
  · unfold Ends.joins at hj; grind
  · rfl

theorem Linked.add (h : Linked L A) (he : e ∉ A) (hj : L.joins e u v)
    (hu : degree L A u ≠ 0) : Linked L (insert e A) := by
  intro c hc i j hi hj'
  have hold : ∀ d ∈ A, c (L.a d) ↔ c (L.b d) :=
    fun d hd => hc d (mem_insert_of_mem hd)
  have agree (w : V) (hw : degree L (insert e A) w ≠ 0) : c w ↔ c u := by
    by_cases hw' : degree L A w = 0
    · have ha := hc e (mem_insert_self _ _)
      rw [degree_insert he hj] at hw
      unfold Ends.joins at hj
      grind
    · exact h c hold w u hw' hu
  exact (agree i hi).trans (agree j hj').symm

theorem Path.cons (p : Path L A u v) (hw : degree L A w = 0) (hj : L.joins e w u) :
    e ∉ A ∧ Path L (insert e A) w v := by
  have he : e ∉ A := fun h => degree_pos h hj hw
  have hwu : w ≠ u := by intro h; rw [h,p.first] at hw; contradiction
  have hwv : w ≠ v := by intro h; rw [h,p.last] at hw; contradiction
  have hju : L.joins e u w := Or.symm hj
  refine ⟨he,hwv,by simp [degree_insert he hj,hw],
    by simp [degree_insert he hj,hwv.symm,p.ne.symm,p.last],?_,
    p.connected.add he hju (by simp [p.first])⟩
  intro i hi hiv
  by_cases hiu : i = u
  · subst i; simp [degree_insert he hj,p.first]
  · simpa [degree_insert he hj,hi,hiu] using p.two i hiu hiv

theorem Path.close (p : Path L A u v) (he : e ∉ A) (hj : L.joins e u v) :
    Cycle L (insert e A) := by
  refine ⟨insert_nonempty _ _,?_,p.connected.add he hj (by simp [p.first])⟩
  intro i
  by_cases hi : i = u
  · subst i; simp [degree_insert he hj,p.first]
  by_cases hj' : i = v
  · subst i; simp [degree_insert he hj,p.last]
  simpa [degree_insert he hj,hi,hj'] using p.two i hi hj'

end

/-- A path to be extended at its two extremal vertices in the order f. -/
private structure Interval (L : Ends V E) (f : V → ℕ) (A : Finset E) (u v : V) : Prop where
  path : Path L A u v
  lt : f v < f u
  bounds : ∀ i, degree L A i ≠ 0 → f v ≤ f i ∧ f i ≤ f u

private theorem start {f : V → ℕ} (hj : L.joins e u v) (hlt : f v < f u) :
    Interval L f {e} u v := by
  refine ⟨Path.single (by grind) hj,hlt,?_⟩
  intro i hi
  by_cases h : i = u ∨ i = v
  · rcases h with rfl | rfl <;> omega
  · exfalso
    apply hi
    have h' : ¬ (L.a e = i ∨ L.b e = i) := by unfold Ends.joins at hj; grind
    simp [degree, not_or.mp h']

section
variable [DecidableEq E] {f : V → ℕ}
private theorem Interval.higher (p : Interval L f A u v)
    (hj : L.joins e w u) (hlt : f u < f w) :
    e ∉ A ∧ Interval L f (insert e A) w v := by
  have hw : degree L A w = 0 := by
    by_contra h
    exact hlt.not_ge (p.bounds w h).2
  obtain ⟨he,q⟩ := p.path.cons hw hj
  refine ⟨he,q,p.lt.trans hlt,?_⟩
  intro i hi
  by_cases h : i = w
  · subst i; exact ⟨(p.lt.trans hlt).le,le_rfl⟩
  have hi' : degree L A i ≠ 0 := by
    by_cases hu : i = u
    · simp [hu,p.path.first]
    simpa [degree_insert he hj,h,hu] using hi
  obtain ⟨h₁,h₂⟩ := p.bounds i hi'
  exact ⟨h₁,h₂.trans hlt.le⟩

private theorem Interval.lower (p : Interval L f A u v)
    (hj : L.joins e w v) (hlt : f w < f v) :
    e ∉ A ∧ Interval L f (insert e A) u w := by
  have hw : degree L A w = 0 := by
    by_contra h
    exact hlt.not_ge (p.bounds w h).1
  obtain ⟨he,q⟩ := p.path.symm.cons hw hj
  refine ⟨he,q.symm,hlt.trans p.lt,?_⟩
  intro i hi
  by_cases h : i = w
  · subst i; exact ⟨le_rfl,(hlt.trans p.lt).le⟩
  have hi' : degree L A i ≠ 0 := by
    by_cases hv : i = v
    · simp [hv,p.path.last]
    simpa [degree_insert he hj,h,hv] using hi
  obtain ⟨h₁,h₂⟩ := p.bounds i hi'
  exact ⟨hlt.le.trans h₁,h₂⟩

end

variable [Fintype V] [Fintype E] {d : E}

/-- Extend a seed path whose endpoints are extremal in the order. -/
private theorem extend_interval {S : Finset E} {f : V → ℕ}
    (hes : e ∉ S) (hint : ∃ i j, Interval L f S i j)
    (down : ∀ i, i ≠ L.b e → ∃ j, (graph L).Adj i j ∧ f j < f i)
    (up : ∀ i, i ≠ L.a e → ∃ j, (graph L).Adj i j ∧ f i < f j) :
    ∃ A, e ∉ A ∧ S ⊆ A ∧ Path L A (L.a e) (L.b e) := by
  classical
  have big (i : V) : f i ≤ f (L.a e) := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ f ⟨i,mem_univ i⟩
    by_cases h : j = L.a e
    · subst j; exact hj i (mem_univ i)
    obtain ⟨k,_,hk⟩ := up j h
    exact (hk.not_ge (hj k (mem_univ _))).elim
  have small (i : V) : f (L.b e) ≤ f i := by
    obtain ⟨j,_,hj⟩ := exists_min_image univ f ⟨i,mem_univ i⟩
    by_cases h : j = L.b e
    · subst j; exact hj i (mem_univ i)
    obtain ⟨k,_,hk⟩ := down j h
    exact (hk.not_ge (hj k (mem_univ _))).elim
  let good (B : Finset E) := e ∉ B ∧ S ⊆ B ∧ ∃ i j, Interval L f B i j
  have hs : good S := ⟨hes,Subset.rfl,hint⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image (univ.filter good) Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨he,hd,u,v,p⟩ := (mem_filter.mp hA).2
  have stop {k i j} (hk : k ∉ A) (q : Interval L f (insert k A) i j) : k = e := by
    by_contra hke
    have hg : good (insert k A) := ⟨by simp [Ne.symm hke,he],Subset.trans hd (subset_insert _ _),i,j,q⟩
    have hc := hmax _ (mem_filter.mpr ⟨mem_univ _,hg⟩)
    rw [card_insert_of_notMem hk] at hc
    omega
  have hu : u = L.a e := by
    by_contra h
    obtain ⟨w,⟨_,k,hk⟩,hlt⟩ := up u h
    obtain ⟨hk',q⟩ := p.higher (Or.symm hk) hlt
    obtain rfl := stop hk' q
    have ht : u ≠ L.b k := fun heq => (lt_of_le_of_lt (small v) p.lt).ne (congrArg f heq.symm)
    unfold Ends.joins at hk
    grind
  have hv : v = L.b e := by
    by_contra h
    obtain ⟨w,⟨_,k,hk⟩,hlt⟩ := down v h
    obtain ⟨hk',q⟩ := p.lower (Or.symm hk) hlt
    obtain rfl := stop hk' q
    have ht : v ≠ L.a k := by
      intro heq
      exact (lt_of_lt_of_le p.lt (big u)).ne (congrArg f heq)
    unfold Ends.joins at hk
    grind
  exact ⟨A,he,hd,hu ▸ hv ▸ p.path⟩

/-- The path can be chosen for any bipolar order with the prescribed
terminal edge e. Its labels omit e and include d, even when d is parallel. -/
theorem path_through (hl : ∀ e, L.a e ≠ L.b e) (hne : d ≠ e)
    (f : V → ℕ) (hf : Function.Injective f)
    (down : ∀ i, i ≠ L.b e → ∃ j, (graph L).Adj i j ∧ f j < f i)
    (up : ∀ i, i ≠ L.a e → ∃ j, (graph L).Adj i j ∧ f i < f j) :
    ∃ A, e ∉ A ∧ d ∈ A ∧ Path L A (L.a e) (L.b e) := by
  classical
  have hs : ∃ i j, Interval L f {d} i j := by
    rcases lt_or_gt_of_ne (hf.ne (hl d)) with h|h
    · exact ⟨_,_,start (Or.inr ⟨rfl,rfl⟩) h⟩
    · exact ⟨_,_,start (Or.inl ⟨rfl,rfl⟩) h⟩
  obtain ⟨A,he,hd,hp⟩ := extend_interval (by simpa using hne.symm) hs down up
  exact ⟨A,he,hd (mem_singleton_self _),hp⟩

/-- For distinct labels the common cycle uses only looplessness and
the no-cut-vertex condition. -/
theorem cycle_distinct (h : Nonseparable L) (hne : d ≠ e) :
    ∃ A, Cycle L A ∧ e ∈ A ∧ d ∈ A := by
  classical
  obtain ⟨f,hf,hd,hu⟩ := exists_st_of_adj h.noCut (adj h.loopless e)
  obtain ⟨A,he,hd',hp⟩ := path_through h.loopless hne f hf hd hu
  exact ⟨insert e A,hp.close he (Or.inl ⟨rfl,rfl⟩),mem_insert_self _ _,mem_insert_of_mem hd'⟩

/-- Lemma 5.2, common cycle. Bridgelessness also gives the result
when the same label is prescribed twice. -/
theorem common_cycle (h : Nonseparable L) (hb : noBridge L.a L.b) (e d : E) :
    ∃ A, Cycle L A ∧ e ∈ A ∧ d ∈ A := by
  by_cases hd : d = e
  · subst d
    obtain ⟨k,hk,_⟩ := hb {L.a e} e (mem_singleton_self _) (by simpa using (h.loopless e).symm)
    obtain ⟨A,hA,he,_⟩ := cycle_distinct h hk
    exact ⟨A,hA,he,he⟩
  exact cycle_distinct h hd


/-- The graph of allowed incidence pairs is connected, expressed as a cut test. -/
def Allowed (L : Ends V E) (q : V) (allow : E → E → Prop) : Prop :=
  ∀ side : E → Bool, Proper L q side →
    ∃ d k, side d = true ∧ side k = false ∧
      (L.a d = q ∨ L.b d = q) ∧ (L.a k = q ∨ L.b k = q) ∧ allow d k

private def opposite (L : Ends V E) (q : V) (d : E) : V :=
  if L.a d = q then L.b d else L.a d

omit [Fintype V] [Fintype E] in
private theorem other_end {q : V} (hd : L.a d = q ∨ L.b d = q) :
    L.joins d q (opposite L q d) := by
  unfold Ends.joins opposite
  split_ifs <;> grind

/-- Section 7, prescribing a turn of the first ear. Partition the incident
labels at q by the rank of their other endpoint. An allowed pair crossing
this cut is a two-edge monotone path, so it extends to a complete ear. -/
theorem allowed_turn (h : Nonseparable L) {q : V} (ha : q ≠ L.a e) (hb : q ≠ L.b e)
    {allow : E → E → Prop} (hc : Allowed L q allow) :
    ∃ A, e ∉ A ∧ Path L A (L.a e) (L.b e) ∧
      ∃ d ∈ A, ∃ k ∈ A, d ≠ k ∧ (L.a d = q ∨ L.b d = q) ∧
        (L.a k = q ∨ L.b k = q) ∧ allow d k := by
  classical
  obtain ⟨f,hf,down,up⟩ := exists_st_of_adj h.noCut (adj h.loopless e)
  let side (d : E) := decide (f q < f (opposite L q d))
  have hp : Proper L q side := by
    rintro (_|_)
    · obtain ⟨v,⟨_,d,hd⟩,hv⟩ := down q hb
      have he : opposite L q d = v := by
        unfold Ends.joins at hd; unfold opposite; split_ifs <;> grind
      exact ⟨d,by simp [side,he,hv.not_gt],by unfold Ends.joins at hd; tauto⟩
    · obtain ⟨v,⟨_,d,hd⟩,hv⟩ := up q ha
      have he : opposite L q d = v := by
        unfold Ends.joins at hd; unfold opposite; split_ifs <;> grind
      exact ⟨d,by simp [side,he,hv],by unfold Ends.joins at hd; tauto⟩
  obtain ⟨d,k,hd,hk,hdq,hkq,hdka⟩ := hc side hp
  have hdk : d ≠ k := by grind
  have hd' := other_end hdq
  have hk' := other_end hkq
  have hi : f q < f (opposite L q d) := of_decide_eq_true hd
  have lo : f (opposite L q k) < f q := by
    have hne : opposite L q k ≠ q := by
      have hl := h.loopless k
      unfold Ends.joins at hk'
      grind
    exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false hk)) (hf.ne hne)
  obtain ⟨_,hseed⟩ := (start hk' lo).higher (Or.symm hd') hi
  have he : e ∉ insert d ({k} : Finset E) := by simp only [mem_insert,mem_singleton]; grind
  obtain ⟨A,hA,hs,hp'⟩ := extend_interval he ⟨_,_,hseed⟩ down up
  exact ⟨A,hA,hp',d,hs (mem_insert_self _ _),k,hs (by simp),hdk,hdq,hkq,hdka⟩

/-- In particular the ear can use any specified nontrivial bipartition
of the incidences at an internal vertex. -/
theorem bipartition_turn (h : Nonseparable L) {q : V} (ha : q ≠ L.a e) (hb : q ≠ L.b e)
    {side : E → Bool} (hs : Proper L q side) :
    ∃ A, e ∉ A ∧ Path L A (L.a e) (L.b e) ∧
      ∃ d ∈ A, ∃ k ∈ A, d ≠ k ∧ (L.a d = q ∨ L.b d = q) ∧
        (L.a k = q ∨ L.b k = q) ∧ side d ≠ side k := by
  apply allowed_turn h ha hb
  intro c hc
  obtain ⟨d,hd,hdq⟩ := hc true
  obtain ⟨k,hk,hkq⟩ := hc false
  by_cases hdk : side d = side k
  · obtain ⟨j,hj,hjq⟩ := hs (!side d)
    cases he : c j
    · exact ⟨d,j,hd,he,hdq,hjq,by grind⟩
    · exact ⟨j,k,he,hk,hjq,hkq,by grind⟩
  exact ⟨d,k,hd,hk,hdq,hkq,hdk⟩

end Gap.Separation
