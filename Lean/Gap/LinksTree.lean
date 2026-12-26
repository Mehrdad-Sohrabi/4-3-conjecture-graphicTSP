import Gap.Links

/-!
# The three rooted requirements of Section 13

The tree is specified by a parent map fixing the root and a decreasing
depth. The lower shores are subtrees, proper descendants, or unions of
child subtrees with a common site at the parent. We verify nesting and
the no-entry rule directly from the parent iterates.
-/

namespace Gap.Links

open Function Finset
open scoped Classical
noncomputable section

variable {V E R K : Type}

structure Tree (V : Type) where
  parent : V → V
  root : V
  depth : V → ℕ
  fixed : parent root = root
  down : ∀ i, i ≠ root → depth (parent i) < depth i

namespace Tree

variable {B : Tree V} {u v w a b : V}

def Below (B : Tree V) (u v : V) : Prop := ∃ n : ℕ, B.parent^[n] v = u

lemma refl (B : Tree V) (i : V) : B.Below i i := ⟨0,rfl⟩

lemma parent_step (B : Tree V) (i : V) : B.Below (B.parent i) i := ⟨1,rfl⟩

lemma Below.trans (h : B.Below u v) (g : B.Below v w) : B.Below u w := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨n+m, by rw [iterate_add_apply,hm,hn]⟩

lemma Below.chain (h : B.Below u w) (g : B.Below v w) : B.Below u v ∨ B.Below v u := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  rcases le_total m n with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [iterate_add_apply,hm] at hn
    exact .inl ⟨k,hn⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [iterate_add_apply,hn] at hm
    exact .inr ⟨k,hm⟩

lemma Below.parent (h : B.Below u v) (hne : v ≠ u) : B.Below u (B.parent v) := by
  obtain ⟨n,hn⟩ := h
  cases n with
  | zero => exact (hne hn).elim
  | succ n => exact ⟨n,hn⟩

lemma depth_le (B : Tree V) (i : V) : B.depth (B.parent i) ≤ B.depth i := by
  by_cases h : i = B.root
  · rw [h,B.fixed]
  · exact (B.down i h).le

lemma Below.depth (h : B.Below u v) : B.depth u ≤ B.depth v := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (B.depth_le _).trans ih

lemma Below.at_root (h : B.Below u B.root) : u = B.root := by
  obtain ⟨n,hn⟩ := h
  exact hn.symm.trans (iterate_fixed B.fixed n)

lemma Below.strict (h : B.Below u v) (hne : v ≠ u) : B.depth u < B.depth v := by
  have hv : v ≠ B.root := by
    intro e
    subst v
    exact hne h.at_root.symm
  exact (h.parent hne).depth.trans_lt (B.down v hv)

lemma Below.antisymm (h : B.Below u v) (g : B.Below v u) : u = v := by
  by_contra he
  exact (g.strict he).not_ge h.depth

lemma Below.branch (h : B.Below u v) (hne : v ≠ u) :
    ∃ w, w ≠ u ∧ B.parent w = u ∧ B.Below w v := by
  let P := fun n : ℕ => B.parent^[n] v = u
  have hp : ∃ n, P n := h
  generalize he : Nat.find hp = m
  have hm : B.parent^[m] v = u := he ▸ Nat.find_spec hp
  cases m with
  | zero => exact (hne hm).elim
  | succ n =>
    rw [iterate_succ_apply'] at hm
    exact ⟨_,Nat.find_min hp (by omega : n < Nat.find hp),hm,n,rfl⟩

lemma child_between (h : B.Below u v) (hne : v ≠ u) (hw : B.parent w = u)
    (hvw : B.Below v w) : v = w := by
  by_contra hd
  have h' := hvw.parent (Ne.symm hd)
  rw [hw] at h'
  exact hne (h'.antisymm h)

lemma same_child (ha : a ≠ u) (ha' : B.parent a = u)
    (hb : b ≠ u) (hb' : B.parent b = u)
    (h : B.Below a w) (g : B.Below b w) : a = b := by
  rcases h.chain g with h' | h'
  · exact child_between (ha' ▸ B.parent_step a) ha hb' h'
  · exact (child_between (hb' ▸ B.parent_step b) hb ha' h').symm

lemma below_root (B : Tree V) (i : V) : B.Below B.root i := by
  induction i using WellFounded.induction (measure B.depth).wf with
  | h i ih =>
    by_cases hi : i = B.root
    · exact hi ▸ B.refl i
    · exact (ih (B.parent i) (B.down i hi)).trans (B.parent_step i)

end Tree

inductive Kind (K : Type) where
  | leaf
  | internal
  | site (label : K)

namespace Tree
variable {B : Tree V} {u v w a b : V} {k l : Kind K} {site : V → K} {atEnd : E → V → K}

/-- `site a` labels the incidence at the parent of a child a. -/
def shore (B : Tree V) (site : V → K) (u : V) : Kind K → Set V
  | .leaf => {v | B.Below u v}
  | .internal => {v | B.Below u v ∧ v ≠ u}
  | .site c => {v | ∃ a, a ≠ u ∧ B.parent a = u ∧ site a = c ∧ B.Below a v}

def allowed (atEnd : E → V → K) (u : V) (k : Kind K) (e : E) (v : V) : Prop :=
  match k with
  | .leaf => True
  | .internal => v ≠ u
  | .site c => v = u → atEnd e v ≠ c

def away (B : Tree V) (site : V → K) (atEnd : E → V → K)
    (u : V) (k : Kind K) (e : E) (v : V) :=
  v ∉ B.shore site u k ∧ allowed atEnd u k e v

lemma in_subtree (h : v ∈ B.shore site u k) : B.Below u v := by
  cases k with
  | leaf => exact h
  | internal => exact h.1
  | site c =>
    obtain ⟨a,_,ha',_,ha⟩ := h
    exact (ha' ▸ B.parent_step a : B.Below u a).trans ha

lemma closed (h : v ∈ B.shore site u k) (g : B.Below v w) : w ∈ B.shore site u k := by
  cases k with
  | leaf => exact (in_subtree h).trans g
  | internal =>
    refine ⟨(in_subtree h).trans g, ?_⟩
    intro e
    subst w
    exact h.2 (g.antisymm h.1)
  | site c =>
    obtain ⟨a,ha,ha',hc,hv⟩ := h
    exact ⟨a,ha,ha',hc,hv.trans g⟩

lemma between (h : w ∈ B.shore site u k) (g : B.Below u v)
    (hne : v ≠ u) (hw : B.Below v w) : v ∈ B.shore site u k := by
  cases k with
  | leaf => exact g
  | internal => exact ⟨g,hne⟩
  | site c =>
    obtain ⟨a,ha,ha',hc,hv⟩ := h
    rcases hv.chain hw with h' | h'
    · exact ⟨a,ha,ha',hc,h'⟩
    · exact ⟨a,ha,ha',hc,(child_between g hne ha' h').symm ▸ B.refl a⟩

lemma allowed_away (k : Kind K) (e : E) (h : v ≠ u) : allowed atEnd u k e v := by
  cases k with
  | leaf => trivial
  | internal => exact h
  | site c => exact fun he => (h he).elim

lemma far {e : E} (h : ¬ B.Below u v) : B.away site atEnd u k e v :=
  ⟨fun h' => h (in_subtree h'), allowed_away _ _ (fun h' => h (h' ▸ B.refl v))⟩

lemma nest (h : w ∈ B.shore site u k) (g : B.Below u v)
    (hne : v ≠ u) (hw : B.Below v w) (e : E) (y : V) :
    B.away site atEnd u k e y → B.away site atEnd v l e y :=
  fun hout => far (fun h' => hout.1 (closed (between h g hne hw) h'))

lemma same_level (h : w ∈ B.shore site u k) (g : w ∈ B.shore site u l) :
    (∀ e v, B.away site atEnd u k e v → B.away site atEnd u l e v) ∨
    (∀ e v, B.away site atEnd u l e v → B.away site atEnd u k e v) := by
  have whole (m : Kind K) : ∀ e v, B.away site atEnd u .leaf e v →
      B.away site atEnd u m e v := fun _ _ h => far h.1
  have prop (m : Kind K) : ∀ e v, B.away site atEnd u .internal e v →
      B.away site atEnd u m e v := fun _ _ h => far fun hh => h.1 ⟨hh,h.2⟩
  cases k with
  | leaf => exact .inl (whole _)
  | internal => exact .inl (prop _)
  | site c =>
    cases l with
    | leaf => exact .inr (whole _)
    | internal => exact .inr (prop _)
    | site d =>
      obtain ⟨a,ha,ha',hc,hw⟩ := h
      obtain ⟨b,hb,hb',hd,hv⟩ := g
      have e := same_child ha ha' hb hb' hw hv
      have hcd : c = d := hc.symm.trans ((congrArg site e).trans hd)
      rw [← hcd]
      exact .inl fun _ _ hh => hh

/-- Any specified subfamily of the tests, including repeated tests. -/
def tests (B : Tree V) (site : V → K) (atEnd : E → V → K)
    (base : R → V) (kind : R → Kind K) : Tests V E R where
  lower r := B.shore site (base r) (kind r)
  allow r := allowed atEnd (base r) (kind r)

variable (B : Tree V) (site : V → K) (atEnd : E → V → K)
  (base : R → V) (kind : R → Kind K)

lemma prefixProperty : (B.tests site atEnd base kind).prefixProperty := by
  intro r s u hr hs
  by_cases h : base r = base s
  · change u ∈ B.shore site (base r) (kind r) at hr
    change u ∈ B.shore site (base s) (kind s) at hs
    change (∀ e v, B.away site atEnd (base r) (kind r) e v →
          B.away site atEnd (base s) (kind s) e v) ∨
      (∀ e v, B.away site atEnd (base s) (kind s) e v →
          B.away site atEnd (base r) (kind r) e v)
    rw [h] at hr ⊢
    exact same_level hr hs
  rcases (in_subtree hr).chain (in_subtree hs) with h' | h'
  · exact .inl (nest hr h' (Ne.symm h) (in_subtree hs))
  · exact .inr (nest hs h' h (in_subtree hr))

lemma entrances : (B.tests site atEnd base kind).entrances := by
  intro r s e u v hu hv _ hin
  have hne : u ≠ base r := by
    intro h
    subst u
    exact hv.1 (closed hu (in_subtree hin))
  exact allowed_away _ _ hne

/-- For any rooted tree, any subset of the three families of tests,
and any available labelled links, orient a minimum covering subfamily. -/
theorem orient_tests [Fintype E] [Fintype V] {L : Ends V E}
    (hall : ∀ r, ∃ e, (B.tests site atEnd base kind).covers L r e) :
    ∃ (C : Choice (B.tests site atEnd base kind) L) (f : V → ℕ),
      Function.Injective C.tail ∧ (∀ v, v ≠ B.root → f (B.parent v) < f v) ∧
      (∀ e, f (C.head e) < f (C.tail e)) := by
  obtain ⟨C⟩ := select hall
  exact ⟨C,C.rank B.depth,C.unique_tail (B.prefixProperty site atEnd base kind),
    fun v hv => C.parent_decreases B.depth (B.down v hv)
      (fun _ h => closed h (B.parent_step v)),
    C.link_decreases (B.entrances site atEnd base kind) B.depth⟩

end Tree
end
end Gap.Links
