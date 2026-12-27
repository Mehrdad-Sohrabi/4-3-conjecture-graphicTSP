import Gap.LinksTree
import Gap.Connectivity

/-!
# Spanning-tree specialization of the link theorem

For any spanning tree of a two-connected graph, a link crossing every
nonroot subtree can be selected and oriented with at most one extra
outgoing arc per vertex. At a nonleaf the link starts or ends at a
proper descendant, so the crossing is available even after deleting
the subtree root. Tree arcs and link arcs have a common descending rank.
-/

namespace Gap.Links

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace Tree

def hasChild (B : Tree V) (v : V) := ∃ w, w ≠ v ∧ B.parent w = v

def plainKind (B : Tree V) (v : V) : Kind Unit :=
  if B.hasChild v then .internal else .leaf

def plain (B : Tree V) (E : Type) : Tests V E {v : V // v ≠ B.root} :=
  B.tests (fun _ => ()) (fun _ _ => ()) Subtype.val (fun v => B.plainKind v.val)

def available (B : Tree V) (G : SimpleGraph V) (a b : V) :=
  G.Adj a b ∧ B.parent a ≠ b ∧ B.parent b ≠ a

def edgeType (B : Tree V) (G : SimpleGraph V) :=
  {e : V × V // B.available G e.1 e.2}

def links (B : Tree V) (G : SimpleGraph V) : Ends V (B.edgeType G) :=
  ⟨fun e => e.val.1,fun e => e.val.2⟩

variable {B : Tree V} {E : Type}

omit [Fintype V] [DecidableEq V] in
lemma plain_lower {v : {v : V // v ≠ B.root}} {a : V} :
    a ∈ (B.plain E).lower v ↔ B.Below v.val a ∧ (B.hasChild v.val → a ≠ v.val) := by
  change a ∈ B.shore (fun _ => ()) v.val (B.plainKind v.val) ↔ _
  unfold plainKind
  split
  · rename_i h
    simp [shore,h]
  · rename_i h
    simp [shore,h]

omit [Fintype V] [DecidableEq V] in
lemma plain_out {v : {v : V // v ≠ B.root}} {e : E} {b : V} :
    (B.plain E).out v e b ↔ ¬ B.Below v.val b := by
  constructor
  · intro h hh
    apply h.1
    refine plain_lower.mpr ⟨hh,?_⟩
    intro hv
    have ha := h.2
    change allowed (fun _ _ => ()) v.val (B.plainKind v.val) e b at ha
    simp only [plainKind,hv,↓reduceIte,allowed] at ha
    exact ha
  · exact fun h => far (site := fun _ => ()) (atEnd := fun _ _ => ()) (k := B.plainKind v.val) (e := e) h

omit [Fintype V] [DecidableEq V] in
lemma plain_witness (v : {v : V // v ≠ B.root}) {a b : V} (ha : B.Below v.val a)
    (ha' : B.hasChild v.val → a ≠ v.val) (hb : ¬ B.Below v.val b) (hadj : G.Adj a b)
    (hnt : B.parent a ≠ b) : ∃ e, (B.plain _).covers (B.links G) v e := by
  have hnt' : B.parent b ≠ a := by
    intro h
    exact hb (ha.trans (h ▸ B.parent_step b))
  let e : B.edgeType G := ⟨(a,b),hadj,hnt,hnt'⟩
  exact ⟨e,a,b,.inl ⟨rfl,rfl⟩,plain_lower.mpr ⟨ha,ha'⟩,plain_out.mpr hb⟩

lemma plain_cover (B : Tree V) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (ha : ∀ i, i ≠ B.root → G.Adj i (B.parent i))
    (v : {v : V // v ≠ B.root}) : ∃ e, (B.plain _).covers (B.links G) v e := by
  by_cases hc : B.hasChild v.val
  · let S := univ.filter (fun i => B.Below v.val i ∧ i ≠ v.val)
    have hmem (i) : i ∈ S ↔ B.Below v.val i ∧ i ≠ v.val := by simp [S]
    have hne : S.Nonempty := by
      obtain ⟨w,hw,hw'⟩ := hc
      exact ⟨w, (hmem w).mpr ⟨hw' ▸ B.parent_step w,hw⟩⟩
    have hout : B.root ∉ S := fun h => v.property ((hmem _).mp h).1.at_root
    obtain ⟨a,ha,b,hb,hbv,hadj⟩ := hg v.val S (by simp [S]) hne
      ⟨B.root,hout,Ne.symm v.property⟩
    have ha' := (hmem a).mp ha
    have hb' : ¬ B.Below v.val b := fun h => hb ((hmem b).mpr ⟨h,hbv⟩)
    exact plain_witness v ha'.1 (fun _ => ha'.2) hb' hadj
      (fun h => hb' (h ▸ ha'.1.parent ha'.2))
  · have hp : B.parent v.val ≠ v.val := (ha _ v.property).ne.symm
    obtain ⟨w,hwv,hwp⟩ := third_vertex hn hp.symm
    obtain ⟨a,ha,b,hb,hbp,hadj⟩ := hg (B.parent v.val) {v.val}
      (by simp [hp]) (singleton_nonempty _) ⟨w,by simp [hwv],hwp⟩
    have hav := mem_singleton.mp ha
    subst a
    have hbv : b ≠ v.val := by simpa using hb
    refine plain_witness v (B.refl _) (fun h => (hc h).elim) ?_ hadj hbp.symm
    intro hb'
    obtain ⟨w,hw,hw',_⟩ := hb'.branch hbv
    exact hc ⟨w,hw,hw'⟩

end Tree

/-- Direct specialization to all-plain tree vertices. The endpoint inside
a nonleaf subtree need not be the tail of the selected link. -/
theorem spanning (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (parent : V → V) (r : V) (depth : V → ℕ) (hr : parent r = r)
    (hd : ∀ v, v ≠ r → depth (parent v) < depth v) (ha : ∀ v, v ≠ r → G.Adj v (parent v)) :
    ∃ (S : Finset (V × V)) (f : V → ℕ),
      (∀ e ∈ S, G.Adj e.1 e.2 ∧ parent e.1 ≠ e.2 ∧ parent e.2 ≠ e.1) ∧
      (∀ e ∈ S, ∀ d ∈ S, e.1 = d.1 → e = d) ∧
      (∀ v, v ≠ r → f (parent v) < f v) ∧ (∀ e ∈ S, f e.2 < f e.1) ∧
      ∀ v, v ≠ r → ∃ a b, ((a,b) ∈ S ∨ (b,a) ∈ S) ∧
        (∃ n : ℕ, parent^[n] a = v) ∧ (¬ ∃ n : ℕ, parent^[n] b = v) ∧
        ((∃ w, w ≠ v ∧ parent w = v) → a ≠ v) := by
  let B : Tree V := ⟨parent,r,depth,hr,hd⟩
  let : Fintype (B.edgeType G) := by unfold Tree.edgeType; infer_instance
  obtain ⟨C,f,huniq,hdown,hlinks⟩ := B.orient_tests
    (fun _ => ()) (fun _ _ => ()) Subtype.val (fun v => B.plainKind v.val)
    (B.plain_cover hg hn ha)
  let S := univ.image fun e : ↥C.chosen => (C.tail e,C.head e)
  refine ⟨S,f,?_,?_,hdown,?_,?_⟩
  · intro p hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    have h : B.available G (B.links G |>.a e.val) (B.links G |>.b e.val) := e.val.property
    rcases C.joins e with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1,h2] at h
      exact h
    · rw [h1,h2] at h
      exact ⟨h.1.symm,h.2.2,h.2.1⟩
  · intro p hp q hq he
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    obtain ⟨d,_,rfl⟩ := mem_image.mp hq
    rw [huniq he]
  · intro p hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    exact hlinks e
  · intro v hv
    obtain ⟨e,he⟩ := C.covers_test ⟨v,hv⟩
    have hm : (C.tail e,C.head e) ∈ S := mem_image.mpr ⟨e,mem_univ _,rfl⟩
    rcases he with ⟨hi,ho⟩ | ⟨hi,ho⟩
    · exact ⟨_,_,.inl hm,(Tree.plain_lower.mp hi).1,Tree.plain_out.mp ho,
        (Tree.plain_lower.mp hi).2⟩
    · exact ⟨_,_,.inr hm,(Tree.plain_lower.mp hi).1,Tree.plain_out.mp ho,
        (Tree.plain_lower.mp hi).2⟩

end
end Gap.Links
