import Poly.Bipolar
namespace Poly.Bipolar
open Poly.Layout Poly.Trim Gap Finset
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {p : Task} {I : V → ℕ} {s t x y z : V} {l : List ℕ}


structure Fits (I : V → ℕ) (H : SimpleGraph V) (s t : V) (p : Task) : Prop where
  graph : Read I p.2 p.1.1 H
  first : I s = p.1.2.1
  last : I t = p.1.2.2
  ne : s ≠ t
  two : TwoConnected H
  conn : H.Connected

def Future (I : V → ℕ) (p : Task) (l : List ℕ) :=
  ∀ v, I v ∉ l → I v ∈ component p.1.1 (rest p l) p.1.2.2

def Border (H : SimpleGraph V) (I : V → ℕ) (l : List ℕ) (t x : V) :=
  I x ∉ l ∧ x ≠ t ∧ ∃ y, I y ∈ l ∧ H.Adj x y

theorem rest_sub (p : Task) (l : List ℕ) : rest p l ⊆ p.2 := List.filter_sublist.subset
theorem after_sub (p : Task) (l : List ℕ) (i : ℕ) : afterV p l i ⊆ p.2 :=
  fun _ hi => rest_sub p l (List.mem_filter.mp hi).1

namespace Fits
variable (f : Fits I H s t p)
include f

theorem outside (l : List ℕ) (x : V) : I x ∈ rest p l ↔ I x ∉ l := by simp [rest,f.graph.named]
theorem nextRest (l : List ℕ) (x y : V) :
    I y ∈ afterV p l (I x) ↔ I y ∉ l ∧ y ≠ x := by
  simp [afterV,f.outside,f.graph.inj.eq_iff]

theorem survives {v : V} (h : I v ∈ side p l (I x)) : I v ∉ l ∧ v ≠ x :=
  (f.nextRest l x v).mp (component_sub h)

theorem safe {x : V} (hs : l ⊆ p.2) :
    I x ∈ options p l ↔ Border H I l t x ∧
      ∀ v, I v ∉ l → v ≠ x → I v ∈ side p l (I x) := by
  simp only [options,List.mem_filter,f.outside,Bool.and_eq_true,bne_iff_ne,← f.last,
    ne_eq,f.graph.inj.eq_iff,List.any_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨hx,⟨ht,i,hi,h⟩,he⟩
    obtain ⟨u,rfl⟩ := (f.graph.names i).mp (hs hi)
    exact ⟨⟨hx,ht,u,hi,(f.graph.adj _ _).mp h⟩,fun v hv hv' =>
      he _ ((f.nextRest l x v).mpr ⟨hv,hv'⟩)⟩
  rintro ⟨⟨hx,ht,u,hu,ha⟩,he⟩
  refine ⟨hx,⟨ht,_,hu,(f.graph.adj _ _).mpr ha⟩,?_⟩
  intro j hj
  obtain ⟨v,rfl⟩ := (f.graph.names j).mp (after_sub _ _ _ hj)
  exact (f.nextRest l x v).mp hj |>.elim (he v)

/-- Removing a vertex in a lost component strictly enlarges the
component of t. This is the progress measure for the greedy test. -/
theorem prefer (h : Future I p l) (ht : I t ∉ l)
    (hx : Border H I l t x) (hy : y ≠ x) (ho : I y ∉ side p l (I x)) :
    decode I (side p l (I x)) ⊂ decode I (side p l (I y)) := by
  have hm : I t ∈ side p l (I x) := by
    unfold side
    rw [← f.last]
    exact comp_self ((f.nextRest l x t).mpr ⟨ht,hx.2.1.symm⟩)
  have tn : t ≠ y := by rintro rfl; contradiction
  have hn : I t ∈ side p l (I y) := by
    unfold side
    rw [← f.last]
    exact comp_self ((f.nextRest l y t).mpr ⟨ht,tn⟩)
  have upd {i j : V} (hi : I i ∈ side p l (I x)) (hj : I j ∉ l)
      (ha : H.Adj i j) : I j ∈ side p l (I x) ∨ j = x := by
    by_cases hne : j = x
    · exact .inr hne
    exact .inl (f.graph.component_step ((f.nextRest l x j).mpr ⟨hj,hne⟩) ha hi)
  have adv {i j : V} (hi : I i ∈ side p l (I x)) (hj : I j ∉ l)
      (ha : H.Adj i j) (hh : I i ∈ side p l (I y)) : I j ∈ side p l (I y) := by
    have hjy : j ≠ y := by
      rintro rfl
      exact ho ((upd hi hj ha).resolve_right hy)
    exact f.graph.component_step ((f.nextRest l y _).mpr ⟨hj,hjy⟩) ha hh
  have sub : decode I (side p l (I x)) ⊆ decode I (side p l (I y)) := by
    intro i hi
    rw [in_decode,side,← f.last] at hi
    apply in_decode.mpr
    have h0 := f.graph.propagate (after_sub p l (I x))
      (fun j => I j ∈ side p l (I x) ∧ I j ∈ side p l (I y)) ⟨hm,hn⟩
      (fun _ _ j hj ha hh => ⟨f.graph.component_step (in_decode.mp hj) ha hh.1,
        adv hh.1 ((f.nextRest l x j).mp (in_decode.mp hj)).1 ha hh.2⟩) hi
    exact h0.2
  have hr := h x hx.1
  rw [← f.last] at hr
  have hp := f.graph.propagate (rest_sub p l)
    (fun i => I x ∈ side p l (I y) ∨ (I i ∈ side p l (I x) ∧ I i ∈ side p l (I y)))
    (.inr ⟨hm,hn⟩) (by
      rintro i hi j hj ha (h₀|⟨u,w⟩)
      · exact .inl h₀
      have hj' := (f.outside l j).mp (in_decode.mp hj)
      have he := adv u hj' ha w
      rcases upd u hj' ha with r|rfl
      · exact .inr ⟨r,he⟩
      exact .inl he) hr
  have hm' := hp.resolve_right fun h => (f.survives h.1).2 rfl
  exact ⟨sub,fun h => (f.survives (in_decode.mp (h (in_decode.mpr hm')))).2 rfl⟩

end Fits
end Poly.Bipolar
