import Gap.EarMultiBypass

/-! # Permitting a second physical label along a tree edge

The simple quotient can acquire cut vertices and bridges after
contraction. Keep the original off-tree stars, and allow the second
label at any parent pair with two distinct physical realizations.
-/
noncomputable section
namespace Gap.Links.Pieces
open Finset Contraction
open scoped Classical
variable {V W I K R : Type} {G : SimpleGraph W}
  (D : Pieces G V I K) (B : Tree V) (par : W → W → Prop)

structure Bundle (par : W → W → Prop) extends D.Centers B where

lemma touches_conn (v : V) (hg : G.Connected) (i : I) : ∃ u, D.touches i u := by
  obtain ⟨w,hw⟩ := D.inhabited i
  by_contra hn
  have closed (a : W) (ha : G.Reachable w a) : a ∈ D.off i := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at ha
    induction ha with
    | refl => exact hw
    | tail _ he ih =>
      rcases D.closed i _ ih _ he with h|⟨u,rfl⟩
      · exact h
      exact (hn ⟨u,_,ih,he.symm⟩).elim
  exact D.apart i v (closed _ (hg _ _))

theorem bundle [Fintype V] (hg : G.Connected) :
    Nonempty (D.Bundle B par) := by
  have hone (i : I) : ∃ v w, w ∈ D.off i ∧ G.Adj (D.pos v) w ∧
      ∀ u, D.touches i u → B.depth u ≤ B.depth v := by
    obtain ⟨a,ha⟩ := D.touches_conn B.root hg i
    obtain ⟨v,hv,hmax⟩ := exists_max_image (univ.filter (D.touches i)) B.depth
      ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    obtain ⟨w,hw,hvw⟩ := (mem_filter.mp hv).2
    exact ⟨v,w,hw,hvw,fun u h => hmax u (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  choose h a hi he hm using hone
  exact ⟨⟨⟨h,a,hi,he,hm⟩⟩⟩

abbrev Extra := {p : V × V // G.Adj (D.pos p.1) (D.pos p.2) ∧
  (B.parent p.1 = p.2 → par (D.pos p.1) (D.pos p.2)) ∧
  (B.parent p.2 = p.1 → par (D.pos p.2) (D.pos p.1))}

variable {D B par} (H : D.Bundle B par)

abbrev Bundle.Virtual := {p : I × V × W // p.2.2 ∈ D.off p.1 ∧
  G.Adj (D.pos p.2.1) p.2.2 ∧ p.2.1 ≠ H.hub p.1}

abbrev Bundle.Label := D.Extra B par ⊕ H.Virtual

def Bundle.ends : Ends V H.Label where
  a := Sum.elim (fun e => e.val.1) (fun e => e.val.2.1)
  b := Sum.elim (fun e => e.val.2) (fun e => H.hub e.val.1)

def Bundle.atEnd : H.Label → V → K
  | .inl p, v =>
    if v = p.val.1 then D.port (D.pos v) (D.pos p.val.2)
    else D.port (D.pos v) (D.pos p.val.1)
  | .inr p, v =>
    if v = p.val.2.1 then D.port (D.pos v) p.val.2.2
    else D.port (D.pos v) (H.anchor p.val.1)

lemma Bundle.fixed_hub (p : H.Virtual) : H.atEnd (.inr p) (H.hub p.val.1) =
    D.port (D.pos (H.hub p.val.1)) (H.anchor p.val.1) := by
  simp [Bundle.atEnd,p.property.2.2.symm]

def Bundle.network : Network B G H.Label I K where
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
    let e : D.Extra B par := ⟨(a,b),hadj,fun h => (h1 h).elim,fun h => (h2 h).elim⟩
    exact ⟨.inl e,.inl ⟨rfl,rfl⟩,by simp [Bundle.atEnd,e]⟩
  virtual := by
    intro i a w hw hadj hne
    let e : H.Virtual := ⟨(i,a,w),hw,hadj,hne⟩
    exact ⟨.inr e,.inl ⟨rfl,rfl⟩,by simp [Bundle.atEnd,e]⟩


lemma Bundle.parallel (u : V) (hu : u ≠ B.root)
    (ha : G.Adj (D.pos u) (D.pos (B.parent u))) (hp : par (D.pos u) (D.pos (B.parent u))) :
    ∃ e, H.ends.joins e u (B.parent u) := by
  have hn : B.parent (B.parent u) ≠ u := by
    intro h
    have hd := (B.parent_step (B.parent u)).depth
    rw [h] at hd
    exact (B.down _ hu).not_ge hd
  exact ⟨.inl ⟨(u,B.parent u),ha,fun _ => hp,fun h => (hn h).elim⟩,.inl ⟨rfl,rfl⟩⟩

end Gap.Links.Pieces
