import Gap.Delete
import Gap.SeparationApplications

/-!
# Section 11. One outgoing site

Prefer a degree-two effective source. Otherwise all eligible corner
neighbors away from the sink are cubic, and an incident edge can be
removed without creating a bridge. The resulting bipolar order has
one or two outgoing edges at every vertex except the sink.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Labelled Links
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {p c : V} {A B : E → V} {f : V → ℕ}

structure Input (G : SimpleGraph V) (p : V) (corners : Finset V) (effective : V → Prop) :
    Prop where
  base : Shore.ConnectedOn G univ 2
  subcubic : Subcubic G
  pair : ∀ i, (neigh G i).card = 3 →
    ∃ j ∈ corners, ∃ k ∈ corners, j ≠ k ∧ G.Adj i j ∧ G.Adj i k
  active : ∀ i ∈ corners, (neigh G i).card = 2 → effective i
  away : ∀ S : Finset V, p ∉ S → ∀ i ∈ S, (neigh G i).card = 3 → Shore.d G S ≠ 2
  source : ∃ i, i ≠ p ∧ effective i

variable {C : Finset V} {effective : V → Prop}

theorem Input.prepare (h : Input G p C effective) :
    ∃ (c : V) (H : SimpleGraph V), c ≠ p ∧ effective c ∧ H ≤ G ∧
      Shore.ConnectedOn H univ 2 ∧ (neigh H c).card = 2 := by
  by_cases hex : ∃ i, i ≠ p ∧ effective i ∧ (neigh G i).card = 2
  · obtain ⟨i,hi,ht,hd⟩ := hex
    exact ⟨i,G,hi,ht,le_rfl,h.base,hd⟩
  obtain ⟨c,hc,he⟩ := h.source
  have cub (i : V) (hi : i ≠ p) (hu : (neigh G i).card = 2 → effective i) :
      (neigh G i).card = 3 := by
    have hl := h.base {i} i (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (by simpa using hi.symm)
    rw [Shore.singleton] at hl
    have hh : (neigh G i).card ≤ 3 := h.subcubic i
    have ht : (neigh G i).card ≠ 2 := fun he => hex ⟨i,hi,hu he,he⟩
    omega
  have hd := cub c hc (fun _ => he)
  obtain ⟨i,hi,j,hj,hij,hci,hcj⟩ := h.pair c hd
  have ex : ∃ k ∈ C, k ≠ p ∧ G.Adj c k := by
    by_cases hi' : i = p
    · exact ⟨j,hj,hi' ▸ hij.symm,hcj⟩
    exact ⟨i,hi,hi',hci⟩
  obtain ⟨k,hk,hkp,hadj⟩ := ex
  have hkd := cub k hkp (h.active k hk)
  have safe : Shore.Safe G c k := by
    intro S hcs hks
    have hl := h.base S c (mem_univ _) hcs k (mem_univ _) hks
    by_cases hp : p ∈ S
    · have hn := h.away Sᶜ (by simpa) k (mem_compl.mpr hks) hkd
      rw [Shore.flip] at hn
      omega
    have hn := h.away S hp c hcs hd
    omega
  exact ⟨c,Lines.breakAt G c k,hc,he,Shore.break_le _ _ _,safe.delete h.base hadj,
    by rw [← Shore.singleton,Shore.ends hadj (by rwa [Shore.singleton])]⟩

structure Plan (G : SimpleGraph V) (c p : V) (A B : E → V) (f : V → ℕ) : Prop where
  distinct : c ≠ p
  host : ∀ e, G.Adj (A e) (B e)
  safe : noBridge A B
  desc : ∀ e, f (B e) < f (A e)
  source : (inc A B c).card ≤ 2
  degrees : ∀ i, (inc A B i).card ≤ 3
  down : ∀ i, i ≠ p → ∃ e, A e = i
  up : ∀ i, i ≠ c → i ≠ p → ∃ e, B e = i

theorem Input.order (h : Input G p C effective) :
    ∃ (c : V) (E : Type) (_ : Fintype E) (A B : E → V) (f : V → ℕ),
      effective c ∧ Plan G c p A B f := by
  obtain ⟨c,H,hc,he,hh,hb,hdeg⟩ := h.prepare
  have hd := Shore.down h.subcubic hh
  obtain ⟨E,inst,A,B,f,hb,ha,hf,hbound,_,hl,hu⟩ :=
    Terminal.orient (Shore.nonseparable hb hd) hc hdeg (fun i _ => hd i)
  exact ⟨c,E,inst,A,B,f,he,hc,fun e => hh (ha e),hb,hf,(hbound c).trans hdeg.le,
    fun i => (hbound i).trans (hd i),hl,hu⟩

namespace Plan
variable (h : Plan G c p A B f)
include h

omit [Fintype V] in
theorem loopless (e : E) : A e ≠ B e := (h.host e).ne

omit [Fintype V] in
theorem connected : (Separation.graph (Ends.mk A B)).Connected := by
  have : Nonempty V := ⟨p⟩
  have hr (i : V) : (Separation.graph (Ends.mk A B)).Reachable i p := by
    induction i using WellFounded.induction (measure f).wf with
    | h i ih =>
      by_cases hip : i = p
      · subst i; exact .rfl
      obtain ⟨e,rfl⟩ := h.down i hip
      exact (Separation.adj (L:=⟨A,B⟩) h.loopless e).reachable.trans (ih _ (h.desc e))
  exact ⟨fun i j => (hr i).trans (hr j).symm⟩

theorem nonsep : Separation.Nonseparable (Ends.mk A B) :=
  Separation.of_subcubic h.loopless h.connected h.safe h.degrees

omit [Fintype V] in
theorem at_most_two (i : V) (hi : i ≠ p) : (exits A i).card ≤ 2 := by
  have hs : exits A i ⊆ inc A B i := fun e he =>
    mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp he).2⟩
  by_cases hc : i = c
  · subst i; exact (card_le_card hs).trans h.source
  have ht : (exits A i).card < (inc A B i).card := by
    refine card_lt_card ⟨hs,?_⟩
    obtain ⟨e,he⟩ := h.up i hc hi
    intro hsub
    exact h.loopless e ((mem_filter.mp (hsub (mem_filter.mpr
      ⟨mem_univ _,Or.inr he⟩))).2.trans he.symm)
  have := h.degrees i
  omega

theorem sink : exits A p = ∅ := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ f ⟨p,mem_univ _⟩
  have he : i = p := by
    by_contra hn
    obtain ⟨e,rfl⟩ := h.down i hn
    exact (h.desc e).not_ge (hi _ (mem_univ _))
  subst i
  apply eq_empty_of_forall_notMem
  intro e he
  have ht := h.desc e
  rw [(mem_filter.mp he).2] at ht
  exact ht.not_ge (hi _ (mem_univ _))

end Plan
end Gap.Source
