import Poly.LayoutComponents

/-! # Computing the minimal block in a component of the unreached graph

A vertex is retained exactly if, after deleting any other vertex of
the component, it can still reach the exterior. This realizes the
minimal image in Gap.Ear.Block without enumerating any retractions.
-/
namespace Poly.Layout
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def avoid (vs : List ℕ) (q : ℕ) := vs.filter fun i => i != q

def leaves (A : Rows) (vs s : List ℕ) (x q : ℕ) :=
  (component A (avoid vs q) x).any fun y => !(s.contains y)

def central (A : Rows) (vs s : List ℕ) :=
  s.filter fun x => s.all fun q => x == q || leaves A vs s x q

variable {α : Type} {e : α ↪ List Bool}
    {a : α → Rows} {b c : α → List ℕ} {x q : α → ℕ}

@[fun_prop] theorem avoid_time (hb : ComputableInPolyTime b e EL)
    (hq : ComputableInPolyTime q e encUnary) :
    ComputableInPolyTime (fun t => avoid (b t) (q t)) e EL := by
  unfold avoid EL
  fun_prop

@[fun_prop] theorem leaves_time (ha : ComputableInPolyTime a e ER)
    (hb : ComputableInPolyTime b e EL) (hc : ComputableInPolyTime c e EL)
    (hx : ComputableInPolyTime x e encUnary) (hq : ComputableInPolyTime q e encUnary) :
    ComputableInPolyTime (fun t => leaves (a t) (b t) (c t) (x t) (q t)) e encBool := by
  unfold leaves
  fun_prop

@[fun_prop] theorem central_time (ha : ComputableInPolyTime a e ER)
    (hb : ComputableInPolyTime b e EL) (hc : ComputableInPolyTime c e EL) :
    ComputableInPolyTime (fun t => central (a t) (b t) (c t)) e EL := by
  unfold central EL
  fun_prop

variable {V E : Type} [Fintype V] [DecidableEq V] {L : Ends V E}
    {I : V → ℕ} {vs s : List ℕ} {A : Rows} {D : Finset V} {f : V → V}

namespace Read
variable (h : Read I vs A (Separation.graph L))
include h

theorem avoiding (i j : V) : I i ∈ avoid vs (I j) ↔ i ≠ j := by
  simp only [avoid,List.mem_filter,h.named i,true_and,bne_iff_ne,h.inj.ne_iff]

theorem exit_test (x q : V) :
    leaves A vs s (I x) (I q) ↔
      ∃ y ∉ decode I s, I y ∈ component A (avoid vs (I q)) (I x) := by
  rw [leaves,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,hh⟩
    obtain ⟨y,rfl⟩ := (h.names i).mp (List.filter_sublist.subset (component_sub hi))
    exact ⟨y,by simpa using hh,hi⟩
  rintro ⟨y,hy,hh⟩
  exact ⟨_,hh,by simpa using hy⟩

theorem blocked (hc : Ear.Collapse L (decode I s) D f)
    {x : V} (hx : x ∈ decode I s) (hd : x ∉ D) :
    ¬leaves A vs s (I x) (I (f x)) := by
  rw [h.exit_test]
  rintro ⟨y,hy,hh⟩
  have he := h.propagate (s:=avoid vs (I (f x))) List.filter_sublist.subset
    (fun v => v ∈ decode I s ∧ f v = f x ∧ v ∉ D) ⟨hx,rfl,hd⟩ (by
      rintro i _ j hj hij ⟨hi,he,hi'⟩
      have hj' : j ∈ decode I s := by_contra fun hn => hi' (hc.exterior i hi j hn hij)
      have hh : f i = f j := by_contra fun hn => hi' (hc.common i hi j hj' hij hn)
      exact ⟨hj',hh.symm.trans he,fun hd' => (h.avoiding _ _).mp (in_decode.mp hj)
        ((hc.fixes j hd').symm.trans (hh.symm.trans he))⟩) hh
  exact hy he.1

theorem unblocked (hc : Ear.Block L (decode I s) D f)
    (hs : Ear.Cohesive (Separation.graph L) (decode I s))
    (hb : ∃ u ∈ decode I s, ∃ v ∉ decode I s, (Separation.graph L).Adj u v)
    {x q : V} (hx : x ∈ D) (hq : q ∈ decode I s) (hne : x ≠ q) :
    leaves A vs s (I x) (I q) := by
  rw [h.exit_test]
  let t := component A (avoid vs (I q)) (I x)
  let T := D.filter fun i => I i ∈ t
  have hxt : x ∈ T := mem_filter.mpr ⟨hx,comp_self ((h.avoiding x q).mpr hne)⟩
  have more (i : V) (hi : i ∈ T) (j : V) (hj : j ≠ q) (ha : (Separation.graph L).Adj i j) :
      I j ∈ t := h.component_step ((h.avoiding _ _).mpr hj) ha (mem_filter.mp hi).2
  by_cases hd : q ∈ D
  · obtain ⟨i,hi,j,hj,hne',hm,ha⟩ := hc.escape q hd T (filter_subset _ _) ⟨x,hxt⟩
      (fun hq' => (h.avoiding q q).mp (component_sub (mem_filter.mp hq').2) rfl)
    have hm' := more i hi j hne' ha
    exact ⟨j,hm.resolve_left (fun h' => hj (mem_filter.mpr ⟨h',hm'⟩)),hm'⟩
  obtain ⟨u,hu,v,hv,ha⟩ := hb
  have hut : u ∈ T := by
    by_contra hun
    obtain ⟨i,_,hi,j,hj,hj',he⟩ := hc.toCollapse.cohesive hs T ⟨x,hx,hxt⟩
      ⟨u,hc.exterior _ hu _ hv ha,hun⟩
    exact hj' (mem_filter.mpr ⟨hj,more i hi j (ne_of_mem_of_not_mem hj hd) he⟩)
  exact ⟨v,hv,more u hut v (ne_of_mem_of_not_mem hq hv).symm ha⟩

theorem central_eq (hc : Ear.Block L (decode I s) D f) (hv : s ⊆ vs)
    (hs : Ear.Cohesive (Separation.graph L) (decode I s))
    (hb : ∃ u ∈ decode I s, ∃ v ∉ decode I s, (Separation.graph L).Adj u v) :
    decode I (central A vs s) = D := by
  ext x
  rw [in_decode,central,List.mem_filter,List.all_eq_true]
  constructor
  · rintro ⟨hx,ht⟩
    have hx' : x ∈ decode I s := in_decode.mpr hx
    by_contra hd
    have hn : x ≠ f x := ne_of_mem_of_not_mem (hc.onto x hx') hd |>.symm
    have he := ht _ (in_decode.mp (hc.onto x hx' |> hc.sub))
    exact h.blocked hc.toCollapse hx' hd ((Bool.or_eq_true _ _).mp he |>.resolve_left
      (fun heq => hn (h.inj (beq_iff_eq.mp heq))))
  intro hx
  refine ⟨in_decode.mp (hc.sub hx),?_⟩
  intro b hbs
  obtain ⟨q,rfl⟩ := (h.names _).mp (hv hbs)
  by_cases he : x = q
  · simp [he]
  exact (Bool.or_eq_true _ _).mpr (.inr (h.unblocked hc hs hb hx (in_decode.mpr hbs) he))

end Read
end Poly.Layout
