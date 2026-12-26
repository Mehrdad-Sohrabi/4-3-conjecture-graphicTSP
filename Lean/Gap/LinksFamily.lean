import Gap.LinksVirtual

/-!
# Building the labelled family of real and virtual links

Start with a tree embedded in a host, a partition of the remaining
vertices into off-tree pieces, and a site for each physical incidence.
Construct an actual finite label type. There is one virtual label for
every permitted attachment at a noncentral vertex. The center has a
single fixed attachment for its entire star.
-/

namespace Gap.Links
open Finset
open scoped Classical
noncomputable section
variable {V W I K R : Type} {G : SimpleGraph W}

structure Pieces (G : SimpleGraph W) (V I K : Type) where
  pos : V → W
  inj : Function.Injective pos
  off : I → Set W
  inhabited : ∀ i, (off i).Nonempty
  part : ∀ w, (∃ v, pos v = w) ∨ ∃ i, w ∈ off i
  apart : ∀ i v, pos v ∉ off i
  closed : ∀ i w, w ∈ off i → ∀ y, G.Adj w y → y ∈ off i ∨ ∃ v, pos v = y
  port : W → W → K

namespace Pieces

variable (D : Pieces G V I K) (B : Tree V)

def touches (i : I) (v : V) := ∃ w ∈ D.off i, G.Adj (D.pos v) w

lemma touches_somewhere [Fintype W] [Nontrivial V] (hg : TwoConnected G) (i : I) :
    ∃ v, D.touches i v := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne V
  obtain ⟨w,hw⟩ := D.inhabited i
  let S := univ.filter fun y => y ∈ D.off i
  have hm (y) : y ∈ S ↔ y ∈ D.off i := by simp [S]
  obtain ⟨z,hz,y,hy,_,hzy⟩ := hg (D.pos a) S (mt (hm _).mp (D.apart i a))
    ⟨w,(hm _).mpr hw⟩ ⟨D.pos b,mt (hm _).mp (D.apart i b),D.inj.ne hab.symm⟩
  obtain ⟨v,rfl⟩ := (D.closed i z ((hm z).mp hz) y hzy).resolve_left (mt (hm _).mpr hy)
  exact ⟨v,z,(hm _).mp hz,hzy.symm⟩

structure Centers (D : Pieces G V I K) (B : Tree V) where
  hub : I → V
  anchor : I → W
  inside : ∀ i, anchor i ∈ D.off i
  attached : ∀ i, G.Adj (D.pos (hub i)) (anchor i)
  deepest : ∀ i v, D.touches i v → B.depth v ≤ B.depth (hub i)

theorem centers [Fintype W] [Fintype V] [Nontrivial V] (hg : TwoConnected G) :
    Nonempty (D.Centers B) := by
  have hone (i : I) : ∃ v w, w ∈ D.off i ∧ G.Adj (D.pos v) w ∧
      ∀ u, D.touches i u → B.depth u ≤ B.depth v := by
    obtain ⟨a,ha⟩ := D.touches_somewhere hg i
    obtain ⟨v,hv,hmax⟩ := exists_max_image (univ.filter (D.touches i)) B.depth
      ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    obtain ⟨w,hw,hvw⟩ := (mem_filter.mp hv).2
    exact ⟨v,w,hw,hvw,fun u h => hmax u (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  choose h a hi he hm using hone
  exact ⟨⟨h,a,hi,he,hm⟩⟩

abbrev Direct := {p : V × V // G.Adj (D.pos p.1) (D.pos p.2) ∧
  B.parent p.1 ≠ p.2 ∧ B.parent p.2 ≠ p.1}

variable {D B} (H : D.Centers B)

abbrev Centers.Virtual := {p : I × V × W // p.2.2 ∈ D.off p.1 ∧
  G.Adj (D.pos p.2.1) p.2.2 ∧ p.2.1 ≠ H.hub p.1}

abbrev Centers.Label := D.Direct B ⊕ H.Virtual

def Centers.ends : Ends V H.Label where
  a := Sum.elim (fun e => e.val.1) (fun e => e.val.2.1)
  b := Sum.elim (fun e => e.val.2) (fun e => H.hub e.val.1)

def Centers.atEnd : H.Label → V → K
  | .inl p, v =>
    if v = p.val.1 then D.port (D.pos v) (D.pos p.val.2)
    else D.port (D.pos v) (D.pos p.val.1)
  | .inr p, v =>
    if v = p.val.2.1 then D.port (D.pos v) p.val.2.2
    else D.port (D.pos v) (H.anchor p.val.1)

lemma Centers.fixed_hub (p : H.Virtual) : H.atEnd (.inr p) (H.hub p.val.1) =
    D.port (D.pos (H.hub p.val.1)) (H.anchor p.val.1) := by
  simp [Centers.atEnd,p.property.2.2.symm]

def Centers.network : Network B G H.Label I K where
  pos := D.pos
  inj := D.inj
  off := D.off
  part := D.part
  apart := D.apart
  closed := D.closed
  port := D.port
  hub := H.hub
  deepest := fun i v w hw hadj => H.deepest i v ⟨w,hw,hadj⟩
  links := H.ends
  atEnd := H.atEnd
  direct := by
    intro a b hadj h1 h2
    let e : D.Direct B := ⟨(a,b),hadj,h1,h2⟩
    exact ⟨.inl e,.inl ⟨rfl,rfl⟩,by simp [Centers.atEnd,e]⟩
  virtual := by
    intro i a w hw hadj hne
    let e : H.Virtual := ⟨(i,a,w),hw,hadj,hne⟩
    exact ⟨.inr e,.inl ⟨rfl,rfl⟩,by simp [Centers.atEnd,e]⟩

/-- All link availability and deepest-center assumptions are discharged
for these concrete labels. -/
theorem Centers.orient [Fintype V] [Fintype W] [Fintype I] (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card W) (base : R → V) (kind : R → Kind K)
    (hv : ∀ r, H.network.valid (base r) (kind r)) :
    ∃ (C : Choice (B.tests H.network.site H.atEnd base kind) H.ends) (f : V → ℕ),
      Function.Injective C.tail ∧ (∀ v, v ≠ B.root → f (B.parent v) < f v) ∧
      (∀ e, f (C.head e) < f (C.tail e)) :=
  H.network.orient hg hn base kind hv

end Pieces
end
end Gap.Links
