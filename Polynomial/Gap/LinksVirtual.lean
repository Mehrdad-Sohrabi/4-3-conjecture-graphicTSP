import Gap.LinksSpanning

/-!
# Finding covering links through off-tree components

A pruned tree occupies only some vertices of the two-connected host.
The remaining vertices come in connected components. For each such
component a deepest neighboring tree vertex serves as the center of a
virtual star. Its own attachment can be fixed. The other ends retain the
site of every available attachment. Here we verify coverage for all three
requirements, including a site at the root with every child at that site.
-/

namespace Gap.Links

open Finset
open scoped Classical
noncomputable section

variable {V W E I K R : Type} {B : Tree V} {G : SimpleGraph W}

/-- A label at the noncentral end keeps the physical incidence of its
attachment. At the central end the coverage proof imposes no condition.
The sets `off i` may be connected components or unions of components. -/
structure Network (B : Tree V) (G : SimpleGraph W) (E I K : Type) where
  pos : V → W
  inj : Function.Injective pos
  off : I → Set W
  part : ∀ w, (∃ v, pos v = w) ∨ ∃ i, w ∈ off i
  apart : ∀ i v, pos v ∉ off i
  closed : ∀ i w, w ∈ off i → ∀ y, G.Adj w y → y ∈ off i ∨ ∃ v, pos v = y
  port : W → W → K
  hub : I → V
  deepest : ∀ i v w, w ∈ off i → G.Adj (pos v) w → B.depth v ≤ B.depth (hub i)
  links : Ends V E
  atEnd : E → V → K
  direct : ∀ a b, G.Adj (pos a) (pos b) → B.parent a ≠ b → B.parent b ≠ a →
    ∃ e, links.joins e a b ∧ atEnd e a = port (pos a) (pos b)
  virtual : ∀ i a w, w ∈ off i → G.Adj (pos a) w → a ≠ hub i →
    ∃ e, links.joins e a (hub i) ∧ atEnd e a = port (pos a) w

namespace Network
variable (N : Network B G E I K)

def site (v : V) := N.port (N.pos (B.parent v)) (N.pos v)

def touch (i : I) (v : V) := ∃ w ∈ N.off i, G.Adj (N.pos v) w

/-- Permitted requests in a block. An active site bears a child edge
and there is an incidence elsewhere at that member. -/
def valid (u : V) : Kind K → Prop
  | .leaf => u ≠ B.root ∧ ¬B.hasChild u
  | .internal => u ≠ B.root ∧ B.hasChild u
  | .site c =>
    (∃ a, a ≠ u ∧ B.parent a = u ∧ N.site a = c) ∧
    ∃ y, G.Adj (N.pos u) y ∧ N.port (N.pos u) y ≠ c

def crosses (u : V) (k : Kind K) := ∃ e a b,
  N.links.joins e a b ∧ a ∈ B.shore N.site u k ∧ B.away N.site N.atEnd u k e b

variable {i : I} {u v a b : V} {y w : W} {k : Kind K}

lemma virtual_edge (ht : N.touch i a) (ha : a ≠ N.hub i) :
    ∃ e, N.links.joins e a (N.hub i) := by
  obtain ⟨w,hw,he⟩ := ht
  obtain ⟨e,h,_⟩ := N.virtual i a w hw he ha
  exact ⟨e,h⟩

lemma virtual_crosses (hi : N.touch i a) (hj : N.touch i b)
    (ha : a ∈ B.shore N.site u k) (hb : b ∉ B.shore N.site u k)
    (hbu : b ≠ u) (hhu : N.hub i ≠ u) : N.crosses u k := by
  by_cases h : N.hub i ∈ B.shore N.site u k
  · obtain ⟨e,he⟩ := N.virtual_edge hj (fun he => hb (he.symm ▸ h))
    exact ⟨e,_,_,he.symm,h,hb,Tree.allowed_away _ _ hbu⟩
  · obtain ⟨e,he⟩ := N.virtual_edge hi (fun he => h (he ▸ ha))
    exact ⟨e,_,_,he,ha,h,Tree.allowed_away _ _ hhu⟩

lemma direct_crosses (ha : a ∈ B.shore N.site u k) (hau : a ≠ u)
    (hb : b ∉ B.shore N.site u k) (hbu : b ≠ u)
    (he : G.Adj (N.pos a) (N.pos b)) : N.crosses u k := by
  have hpa : B.parent a ≠ b := by
    intro h
    subst b
    exact hb (Tree.between ha ((Tree.in_subtree ha).parent hau) hbu (B.parent_step a))
  have hpb : B.parent b ≠ a := by
    intro h
    subst a
    exact hb (Tree.closed ha (B.parent_step b))
  obtain ⟨e,hj,_⟩ := N.direct a b he hpa hpb
  exact ⟨e,a,b,hj,ha,hb,Tree.allowed_away _ _ hbu⟩

variable [Fintype W]

/-- Supply another tree neighbor of a nonempty off-tree component
by applying the host cut condition with one tree vertex deleted. -/
lemma second (hg : TwoConnected G) (hw : w ∈ N.off i) (ha : a ≠ u) :
    ∃ v, v ≠ u ∧ N.touch i v := by
  let S := univ.filter fun y => y ∈ N.off i
  have hm (y) : y ∈ S ↔ y ∈ N.off i := by simp [S]
  obtain ⟨z,hz,y,hy,hyu,hzy⟩ := hg (N.pos u) S (mt (hm _).mp (N.apart i u))
    ⟨w,(hm _).mpr hw⟩ ⟨N.pos a,mt (hm _).mp (N.apart i a),N.inj.ne ha⟩
  obtain ⟨v,rfl⟩ := (N.closed i z ((hm z).mp hz) y hzy).resolve_left (mt (hm _).mpr hy)
  exact ⟨v,fun h => hyu (congrArg N.pos h),z,(hm _).mp hz,hzy.symm⟩

lemma leaf (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W) (hv : N.valid u .leaf) :
    N.crosses u .leaf := by
  have hp : B.parent u ≠ u := fun h => by
    have := B.down u hv.1
    rw [h] at this
    exact lt_irrefl _ this
  have hpu := N.inj.ne hp
  obtain ⟨w,hw,hwp⟩ := third_vertex hn hpu.symm
  obtain ⟨z,hz,y,hy,hyp,hzy⟩ := hg (N.pos (B.parent u)) {N.pos u}
    (by simp [hpu]) (singleton_nonempty _) ⟨w,by simp [hw],hwp⟩
  rw [mem_singleton] at hz
  subst z
  have hsingle (v : V) (h : v ≠ u) : ¬ B.Below u v := by
    intro g
    obtain ⟨a,ha,hpa,_⟩ := g.branch h
    exact hv.2 ⟨a,ha,hpa⟩
  rcases N.part y with ⟨v,rfl⟩ | ⟨i,hi⟩
  · have hne : v ≠ u := fun he => hy (he ▸ mem_singleton_self _)
    have hpv : B.parent v ≠ u := fun h => hv.2 ⟨v,hne,h⟩
    obtain ⟨e,he,_⟩ := N.direct u v hzy (fun h => hyp (congrArg N.pos h.symm)) hpv
    exact ⟨e,_,_,he,B.refl _,hsingle v hne,trivial⟩
  · by_cases hh : N.hub i = u
    · obtain ⟨v,hv',ht⟩ := N.second hg hi hp
      obtain ⟨e,he⟩ := N.virtual_edge ht (fun h => hv' (h.trans hh))
      rw [hh] at he
      exact ⟨e,_,_,he.symm,B.refl _,hsingle v hv',trivial⟩
    · obtain ⟨e,he,_⟩ := N.virtual i u y hi hzy (Ne.symm hh)
      exact ⟨e,_,_,he,B.refl _,hsingle _ hh,trivial⟩

/-- Extend a lower shore by every off-tree component touching it. A
crossing after deleting u yields either a real link or a virtual link. -/
lemma partial_shore (hg : TwoConnected G) (hlo : u ∉ B.shore N.site u k)
    (ha : a ∈ B.shore N.site u k) (hb : b ∉ B.shore N.site u k) (hbu : b ≠ u) :
    N.crosses u k := by
  let D := B.shore N.site u k
  let S := univ.filter fun w =>
    (∃ v ∈ D, N.pos v = w) ∨ (∃ i, w ∈ N.off i ∧ ∃ v ∈ D, N.touch i v)
  have hmem (v) : N.pos v ∈ S ↔ v ∈ D := by
    constructor
    · intro h
      rcases (mem_filter.mp h).2 with ⟨w,hw,he⟩ | ⟨i,hi,_⟩
      · exact N.inj he ▸ hw
      · exact (N.apart i v hi).elim
    · exact fun h => mem_filter.mpr ⟨mem_univ _,.inl ⟨v,h,rfl⟩⟩
  obtain ⟨z,hz,y,hy,hyu,hzy⟩ := hg (N.pos u) S (mt (hmem u).mp hlo)
    ⟨_,(hmem a).mpr ha⟩ ⟨_,mt (hmem b).mp hb,N.inj.ne hbu⟩
  rcases (mem_filter.mp hz).2 with ⟨v,hv,rfl⟩ | ⟨i,hi,v,hv,ht⟩
  · rcases N.part y with ⟨w,rfl⟩ | ⟨i,hi⟩
    · exact N.direct_crosses hv (ne_of_mem_of_not_mem hv (show u ∉ D from hlo)) (mt (hmem w).mpr hy)
        (fun h => hyu (congrArg N.pos h)) hzy
    · exact (hy (mem_filter.mpr ⟨mem_univ _, .inr ⟨i,hi,v,hv,y,hi,hzy⟩⟩)).elim
  · have hy' : y ∉ N.off i := fun h => hy (mem_filter.mpr
      ⟨mem_univ _,.inr ⟨i,h,v,hv,ht⟩⟩)
    obtain ⟨w,rfl⟩ := (N.closed i z hi y hzy).resolve_left hy'
    have hhu : N.hub i ≠ u := by
      obtain ⟨p,hp,hvp⟩ := ht
      have hlt := (Tree.in_subtree hv).strict (ne_of_mem_of_not_mem hv (show u ∉ D from hlo))
      intro hh
      have hdup := N.deepest i v p hp hvp
      rw [hh] at hdup
      exact hlt.not_ge hdup
    exact N.virtual_crosses ht ⟨z,hi,hzy.symm⟩ hv (mt (hmem w).mpr hy)
      (fun h => hyu (congrArg N.pos h)) hhu

/-- A site test containing all other tree vertices can only exit via u.
The other-site incidence is either direct or at a noncentral end of
one of the virtual stars, so its site is retained. -/
lemma full_shore (hg : TwoConnected G) {c : K} (hv : N.valid u (.site c))
    (hall : ∀ v, v ≠ u → v ∈ B.shore N.site u (.site c)) :
    N.crosses u (.site c) := by
  obtain ⟨⟨a,ha,_,_⟩,y,hy,hc⟩ := hv
  have hroot : u = B.root := by
    by_contra h
    exact h (Tree.in_subtree (hall B.root (Ne.symm h))).at_root
  have hpu : B.parent u = u := by rw [hroot,B.fixed]
  have hnot : u ∉ B.shore N.site u (.site c) := by
    rintro ⟨v,hv,hp,_,h⟩
    exact hv (h.antisymm (hp ▸ B.parent_step v))
  rcases N.part y with ⟨v,rfl⟩ | ⟨i,hi⟩
  · have hvu : v ≠ u := fun h => hy.ne (congrArg N.pos h.symm)
    have hpv : B.parent v ≠ u := by
      intro hp
      obtain ⟨w,hw,hw',hs,hv⟩ := hall v hvu
      have he := Tree.same_child hvu hp hw hw' (B.refl v) hv
      have hs' : N.site v = c := he.symm ▸ hs
      exact hc (by simpa [site,hp] using hs')
    obtain ⟨e,he,hport⟩ := N.direct u v hy (by rw [hpu]; exact hvu.symm) hpv
    exact ⟨e,v,u,he.symm,hall _ hvu,hnot,fun _ => by rw [hport]; exact hc⟩
  · obtain ⟨v,hv,w,hw,hvw⟩ := N.second hg hi ha
    have hh : N.hub i ≠ u := by
      have hlt := (Tree.in_subtree (hall v hv)).strict hv
      have hle := N.deepest i v w hw hvw
      intro h
      rw [h] at hle
      exact hlt.not_ge hle
    obtain ⟨e,he,hport⟩ := N.virtual i u y hi hy (Ne.symm hh)
    exact ⟨e,_,_,he.symm,hall _ hh,hnot,fun _ => by rw [hport]; exact hc⟩

/-- Every request is met before minimizing the link family. -/
theorem can_cover (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W) (hv : N.valid u k) :
    N.crosses u k := by
  cases k with
  | leaf => exact N.leaf hg hn hv
  | internal =>
    obtain ⟨hu,a,ha,hp⟩ := hv
    exact N.partial_shore hg (by simp [Tree.shore]) (a := a) (b := B.root)
      ⟨hp ▸ B.parent_step a,ha⟩ (fun h => hu (Tree.in_subtree h).at_root) hu.symm
  | site c =>
    by_cases hall : ∀ v, v ≠ u → v ∈ B.shore N.site u (.site c)
    · exact N.full_shore hg hv hall
    push Not at hall
    obtain ⟨b,hb,hb'⟩ := hall
    obtain ⟨a,ha,hp,hs⟩ := hv.1
    refine N.partial_shore hg ?_ (a := a) ⟨a,ha,hp,hs,B.refl _⟩ hb' hb
    rintro ⟨v,hv,hp,_,h⟩
    exact hv (h.antisymm (hp ▸ B.parent_step v))

theorem orient [Fintype V] [Fintype E] (hg : TwoConnected G) (hn : 3 ≤ Fintype.card W)
    (base : R → V) (kind : R → Kind K) (hv : ∀ r, N.valid (base r) (kind r)) :
    ∃ (C : Choice (B.tests N.site N.atEnd base kind) N.links) (f : V → ℕ),
      Function.Injective C.tail ∧ (∀ v, v ≠ B.root → f (B.parent v) < f v) ∧
      (∀ e, f (C.head e) < f (C.tail e)) :=
  B.orient_tests _ _ _ _ (fun r => N.can_cover hg hn (hv r))

end Network
end
end Gap.Links
