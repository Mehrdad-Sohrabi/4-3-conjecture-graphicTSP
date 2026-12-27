import Gap.ReplacementOrder
import Gap.LineCover

/-!
# Suppress the inner shore of a two-edge cut

Contract it onto the first external endpoint. Each nonloop edge keeps
its old physical identity. Thus any cut lifts with exactly the same
labelled crossing edges, including in the case of parallel edges after
contraction.
-/
noncomputable section
namespace Gap.Replacement
open Finset Sum Labelled Slots Links Separation
open scoped Classical

namespace Contract
variable {X V : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    {K : SimpleGraph X} {r : X → V}

def Label (K : SimpleGraph X) (r : X → V) :=
  {e : X × X // K.Adj e.1 e.2 ∧ Fintype.equivFin V (r e.1) < Fintype.equivFin V (r e.2)}

instance (K : SimpleGraph X) (r : X → V) : Fintype (Label K r) := by
  unfold Label
  exact inferInstance

def old (K : SimpleGraph X) (r : X → V) : Ends X (Label K r) :=
  ⟨fun e => e.val.1, fun e => e.val.2⟩

def contracted (K : SimpleGraph X) (r : X → V) : Ends V (Label K r) :=
  ⟨r ∘ (old K r).a, r ∘ (old K r).b⟩

omit [Fintype X] [DecidableEq X] [DecidableEq V] in
theorem loopless (e : Label K r) : (contracted K r).a e ≠ (contracted K r).b e :=
  fun h => e.property.2.ne (congrArg (Fintype.equivFin V) h)

omit [Fintype X] [DecidableEq X] [DecidableEq V] in
theorem lift {x y : X} (he : K.Adj x y) (h : r x ≠ r y) :
    ∃ e, (old K r).joins e x y := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne h) with h|h
  · exact ⟨⟨(x,y),he,h⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(y,x),he.symm,h⟩,Or.inr ⟨rfl,rfl⟩⟩

omit [Fintype X] [DecidableEq X] [DecidableEq V] in
theorem unique {x y : X} {e d : Label K r} (he : (old K r).joins e x y)
    (hd : (old K r).joins d x y) : e = d := by
  have ha : Fintype.equivFin V (r ((old K r).a e)) <
      Fintype.equivFin V (r ((old K r).b e)) := e.property.2
  have hb : Fintype.equivFin V (r ((old K r).a d)) <
      Fintype.equivFin V (r ((old K r).b d)) := d.property.2
  suffices h : (old K r).a e = (old K r).a d ∧ (old K r).b e = (old K r).b d from
    Subtype.ext (Prod.ext h.1 h.2)
  unfold Ends.joins at he hd
  grind

omit [Fintype X] [DecidableEq X] [DecidableEq V] in
theorem projects {x y : X} {e : Label K r} (h : (old K r).joins e x y) :
    (contracted K r).joins e (r x) (r y) := by
  simp only [contracted,Function.comp_apply,Ends.joins]
  unfold Ends.joins at h
  grind

omit [Fintype X] [DecidableEq X] [DecidableEq V] in
theorem connected (hk : K.Connected) (hr : Function.Surjective r) :
    (graph (contracted K r)).Connected := by
  obtain ⟨x⟩ := hk.nonempty
  have : Nonempty V := ⟨r x⟩
  constructor
  intro i j
  obtain ⟨a,rfl⟩ := hr i
  obtain ⟨b,rfl⟩ := hr j
  have ha := hk a b
  rw [SimpleGraph.reachable_iff_reflTransGen] at ha
  induction ha with
  | refl => exact .rfl
  | @tail x y _ he ih =>
    by_cases h : r x = r y
    · rwa [← h]
    obtain ⟨e,he⟩ := lift he h
    exact ih.trans (SimpleGraph.Adj.reachable ⟨h,e,projects he⟩)

omit [DecidableEq X] [DecidableEq V] in
theorem bridgeless (hk : Bridgeless K) (r : X → V) :
    noBridge (contracted K r).a (contracted K r).b := by
  intro S e ha hb
  let A := univ.filter fun i => r i ∈ S
  have ha' : (old K r).a e ∈ A := mem_filter.mpr ⟨mem_univ _,ha⟩
  have hb' : (old K r).b e ∉ A := fun h => hb (mem_filter.mp h).2
  obtain ⟨x,hx,y,hy,he,hne⟩ := hk A _ _ ha' hb' e.property.1
  have hx' := (mem_filter.mp hx).2
  have hy' : r y ∉ S := fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨d,hd⟩ := lift he (ne_of_mem_of_not_mem hx' hy')
  refine ⟨d,?_,?_⟩
  · rintro rfl
    unfold Ends.joins at hd
    grind
  · have := projects hd
    unfold Ends.joins at this
    grind
end Contract

open Contract
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {a b s t : V} {u v : W} {K : SimpleGraph (V ⊕ W)}

/-- Exactly two edges between the shores. -/
structure Cut (K : SimpleGraph (V ⊕ W)) (a b : V) (u v : W) : Prop where
  left : K.Adj (inl a) (inr u)
  right : K.Adj (inl b) (inr v)
  only : ∀ i j, K.Adj (inl i) (inr j) → (i = a ∧ j = u) ∨ (i = b ∧ j = v)
  distinct : u ≠ v

def squash (a : V) : V ⊕ W → V
  | inl i => i
  | inr _ => a

variable {d : Label K (squash a)}

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem Cut.sites (h : Cut K a b u v) :
    Sites (K.comap inl) (K.comap inr) K a b u v :=
  ⟨fun _ _ he => he,fun _ _ he => he,h.left,h.right,h.distinct⟩

omit [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem physical_label (h : Cut K a b u v)
    (hd : (old K (squash a)).joins d (inl b) (inr v))
    (e : Label K (squash a)) (hne : e ≠ d) :
    (old K (squash a)).a e = inl ((contracted K (squash a)).a e) ∧
    (old K (squash a)).b e = inl ((contracted K (squash a)).b e) := by
  let L := old K (squash a)
  have hloop : squash a (L.a e) ≠ squash a (L.b e) := loopless e
  have he : K.Adj (L.a e) (L.b e) := e.property.1
  change L.a e = inl (squash a (L.a e)) ∧ L.b e = inl (squash a (L.b e))
  have hx : ¬ L.joins e (inl b) (inr v) := fun hj => hne (Contract.unique hj hd)
  unfold Ends.joins at hx
  cases h₁ : L.a e with
  | inl i =>
    cases h₂ : L.b e with
    | inl j => exact ⟨rfl,rfl⟩
    | inr j =>
      rw [h₁,h₂] at he hloop
      simp only [squash] at hloop
      have := h.only i j he
      grind
  | inr j =>
    cases h₂ : L.b e with
    | inl i =>
      rw [h₁,h₂] at he hloop
      simp only [squash] at hloop
      have := h.only i j he.symm
      grind
    | inr i =>
      rw [h₁,h₂] at hloop
      exact (hloop rfl).elim

omit [DecidableEq W] in
private theorem small (h : Cut K a b u v)
    (hd : (old K (squash a)).joins d (inl b) (inr v)) (i : V) :
    let L := contracted K (squash a)
    (inc L.a L.b i).card ≤ (neigh K (inl i)).card := by
  intro L
  let X := old K (squash a)
  let other (e : Label K (squash a)) := if L.a e = i then L.b e else L.a e
  let f (e : Label K (squash a)) : V ⊕ W :=
    if e = d then inr (if i = a then u else v) else inl (other e)
  have pair (e : Label K (squash a)) (he : e ∈ inc L.a L.b i) :
      L.joins e i (other e) := by
    have := (mem_filter.mp he).2
    unfold Ends.joins other
    split <;> grind
  have oldpair (e : Label K (squash a)) (he : e ∈ inc L.a L.b i) (hne : e ≠ d) :
      X.joins e (inl i) (f e) := by
    have hp := pair e he
    have ha : X.a e = inl (L.a e) ∧ X.b e = inl (L.b e) := physical_label h hd e hne
    unfold f
    rw [ite_eq_right hne]
    unfold Ends.joins at hp ⊢
    grind
  apply card_le_card_of_injOn f
  · intro e he
    apply mem_neigh.mpr
    by_cases hn : e = d
    · subst e
      have hp := pair d he
      have hx : L.joins d b a := projects hd
      unfold Ends.joins at hp hx
      have hi : i = a ∨ i = b := by grind
      simp only [f,ite_true]
      split
      · rename_i he; exact he.symm ▸ h.left
      · rename_i he; rw [hi.resolve_left he]; exact h.right
    have ht : K.Adj (X.a e) (X.b e) := e.property.1
    rcases oldpair e he hn with hp|hp
    · rwa [hp.1,hp.2] at ht
    · rw [hp.1,hp.2] at ht
      exact ht.symm
  · intro e he j hj heq
    by_cases h₁ : e = d
    · by_cases h₂ : j = d
      · exact h₁.trans h₂.symm
      simp [f,h₁,h₂] at heq
    by_cases h₂ : j = d
    · simp [f,h₁,h₂] at heq
    have hp := oldpair e he h₁
    rw [heq] at hp
    exact Contract.unique hp (oldpair j hj h₂)

/-- A two-edge shore disjoint from the distinguished sites can be
suppressed, solved via the basic order, and expanded at the strict price.
No degree restriction on the inserted piece is needed once its strict
two-terminal estimate is available. -/
theorem two_edge_cut (h : Cut K a b u v) (hk : TwoConnected K) (hst : s ≠ t)
    (hd : ∀ i, (neigh K (inl i)).card ≤ 3) (hs : (neigh K (inl s)).card ≤ 2)
    (hi : ∃ c o, Tour (K.comap inr) c ∧ OpenTour (K.comap inr) u v o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card W : ℝ) - 6) :
    ∃ c o, Tour K c ∧ OpenTour K (inl s) (inl t) o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card (V ⊕ W) : ℝ) - 6 := by
  have hab : b ≠ a := by
    intro he
    let S := univ.filter fun i : V ⊕ W => i.isRight
    have he' : ∃ j : V, j ≠ a := by
      by_cases ha : s = a
      · exact ⟨t,ha ▸ hst.symm⟩
      · exact ⟨s,ha⟩
    obtain ⟨j,hj⟩ := he'
    obtain ⟨i,hi,k,hk,hka,hik⟩ := hk (inl a) S (by simp [S])
      ⟨inr u,by simp [S]⟩ ⟨inl j,by simp [S], by simpa⟩
    cases i with
    | inl i => simp [S] at hi
    | inr i =>
      cases k with
      | inr k => simp [S] at hk
      | inl k =>
        have ht := h.only k i hik.symm
        grind
  have hn : 3 ≤ Fintype.card (V ⊕ W) := by
    have ha := card_le_univ ({s,t} : Finset V)
    rw [card_pair hst] at ha
    have hb : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨u⟩
    rw [Fintype.card_sum]
    omega
  let r : V ⊕ W → V := squash a
  let L := contracted K r
  have hr : Function.Surjective r := fun i => ⟨inl i,rfl⟩
  obtain ⟨d,hd'⟩ := Contract.lift (r:=r) h.right hab
  have hconn := Contract.connected (hk.connected hn) hr
  have hb := Contract.bridgeless (hk.bridgeless hn) r
  have hp (e) (he : e ≠ d) : (K.comap inl).Adj (L.a e) (L.b e) := by
    have ha : K.Adj ((old K r).a e) ((old K r).b e) := e.property.1
    obtain ⟨h₁,h₂⟩ := physical_label h hd' e he
    change K.Adj (inl (L.a e)) (inl (L.b e))
    rw [show inl (L.a e) = (old K r).a e from h₁.symm,
      show inl (L.b e) = (old K r).b e from h₂.symm]
    exact ha
  have step (u v : W) := labelled (K:=K) (H:=K.comap inr) (u:=u) (v:=v)
    L d hst loopless hconn hb (fun i => (small h hd' i).trans (hd i))
    ((small h hd' s).trans hs) hp
  have hj : L.joins d b a := projects hd'
  rcases hj with h₁|h₁
  · obtain ⟨c,o,hc,ho,hl⟩ := hi
    exact step v u (by rw [h₁.1,h₁.2]; exact h.sites.flip)
      ⟨c,o,hc,⟨ho.symm,ho.supp,fun i => (ho.odd i).trans or_comm,ho.conn⟩,hl⟩
  exact step u v (by rw [h₁.1,h₁.2]; exact h.sites) hi

/-- Concrete strict case. A long path on the inner shore alone suffices.
The order of the exterior is unrestricted. -/
theorem cut_long_path (h : Cut K a b u v) (hk : TwoConnected K) (hst : s ≠ t)
    (hd : Subcubic K) (hs : (neigh K (inl s)).card ≤ 2)
    (hi : TwoConnected (K.comap inr)) (p : (K.comap inr).Walk u v) (hp : p.IsPath)
    (hlong : 2 * Fintype.card W < 3 * p.length) :
    ∃ c o, Tour K c ∧ OpenTour K (inl s) (inl t) o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card (V ⊕ W) : ℝ) - 6 := by
  have hi' : Subcubic (K.comap inr) := by
    intro i
    apply le_trans _ (hd (inr i))
    apply card_le_card_of_injOn (inr : W → V ⊕ W)
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    exact Sum.inr_injective.injOn
  exact two_edge_cut h hk hst (fun i => hd (inl i)) hs
    (two_terminal_strict_long_path hi hi'.oneHigh h.distinct p hp hlong)

end Gap.Replacement
