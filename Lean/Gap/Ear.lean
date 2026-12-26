import Gap.SeparationPorts

/-!
# The block through two distinguished ends, Section 7

A partial bipolar numbering is extended as far as possible. Each
remaining connected component meets the numbered part at most once.
The proof works even when the ambient graph has cut vertices and a
specified vertex may lie in a private component.
-/
noncomputable section
namespace Gap.Ear
open Finset Numbering
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {s t x y : V} {A : Finset V} {f : V → ℕ}

/-- A route lists its two endpoints, including a singleton for a
zero-length route. Simplicity is imposed separately. -/
inductive Route (G : SimpleGraph V) : V → V → List V → Prop where
  | one (x : V) : Route G x x [x]
  | step {x y z : V} {l : List V} : G.Adj x y → Route G y z l → Route G x z (x :: l)

variable {l : List V}

lemma Route.first (h : Route G x y l) : x ∈ l := by cases h <;> simp

lemma Route.last (h : Route G x y l) : y ∈ l := by
  induction h with
  | one => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

lemma Route.chain (h : Route G x y l) : l.IsChain G.Adj := by
  induction h with
  | one => exact .singleton _
  | step he hp ih =>
    cases hp with
    | one => exact .cons_cons he ih
    | step => exact .cons_cons he ih

lemma Route.closed {p : V → Prop} (h : Route G x y l) (hx : p x)
    (hstep : ∀ a b, p a → G.Adj a b → b ∈ l → p b) : p y := by
  induction h with
  | one => exact hx
  | step he hp ih =>
    exact ih (hstep _ _ hx he (List.mem_cons_of_mem _ hp.first))
      (fun _ _ h he hb => hstep _ _ h he (List.mem_cons_of_mem _ hb))

variable [Fintype V] [DecidableEq V]

structure Maximal (G : SimpleGraph V) (s t : V) (A : Finset V) (f : V → ℕ) : Prop where
  order : Partial G s t s A f
  bound : ∀ B g, Partial G s t s B g → B.card ≤ A.card

lemma maximal (h : G.Adj s t) : ∃ A f, Maximal G s t A f := by
  obtain ⟨A,⟨f,hf⟩,hb⟩ := maximal_set (fun B => ∃ g, Partial G s t s B g)
    ⟨_,Numbering.start h⟩
  exact ⟨A,f,hf,fun B g hg => hb B ⟨g,hg⟩⟩

/-- Every nonempty connected part outside the numbered set has at
most one neighbor inside. Here connectivity is expressed by cuts. -/
def Cohesive (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ T : Finset V, (∃ i ∈ K, i ∈ T) → (∃ j ∈ K, j ∉ T) →
    ∃ u ∈ K, u ∈ T ∧ ∃ v ∈ K, v ∉ T ∧ G.Adj u v

/-- A connected component of the graph outside A. -/
structure Private (G : SimpleGraph V) (A K : Finset V) : Prop where
  outside : ∀ x ∈ K, x ∉ A
  closed : ∀ x ∈ K, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ K
  conn : Cohesive G K

lemma component (hx : x ∉ A) (G : SimpleGraph V) :
    ∃ K, x ∈ K ∧ Private G A K := by
  let ok (K : Finset V) := x ∈ K ∧ (∀ i ∈ K, i ∉ A) ∧ Cohesive G K
  have hx' : ok {x} := by
    refine ⟨by simp,by simpa using hx,?_⟩
    rintro T ⟨i,hi,hit⟩ ⟨j,hj,hjt⟩
    rw [mem_singleton.mp hi] at hit
    rw [mem_singleton.mp hj] at hjt
    contradiction
  obtain ⟨K,⟨hK,ho,hc⟩,hb⟩ := maximal_set ok ⟨_,hx'⟩
  refine ⟨K,hK,ho,?_,hc⟩
  intro u hu v he
  by_contra! hn
  have hnew : ok (insert v K) := by
    refine ⟨mem_insert_of_mem hK,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact hn.1
      · exact ho _ h
    rintro T ⟨a,ha,hat⟩ ⟨b,hb,hbt⟩
    by_cases ht : u ∈ T
    · rcases mem_insert.mp hb with rfl|h
      · exact ⟨u,mem_insert_of_mem hu,ht,b,mem_insert_self _ _,hbt,he⟩
      obtain ⟨i,hi,hi',j,hj,hj',hij⟩ := hc T ⟨u,hu,ht⟩ ⟨b,h,hbt⟩
      exact ⟨i,mem_insert_of_mem hi,hi',j,mem_insert_of_mem hj,hj',hij⟩
    · rcases mem_insert.mp ha with rfl|h
      · exact ⟨a,mem_insert_self _ _,hat,u,mem_insert_of_mem hu,ht,he.symm⟩
      obtain ⟨i,hi,hi',j,hj,hj',hij⟩ := hc T ⟨a,h,hat⟩ ⟨u,hu,ht⟩
      exact ⟨i,mem_insert_of_mem hi,hi',j,mem_insert_of_mem hj,hj',hij⟩
  have hh := hb _ hnew
  rw [card_insert_of_notMem hn.2] at hh
  omega

variable {K : Finset V}

lemma Maximal.unique (h : Maximal G s t A f) (hk : Private G A K)
    {i j a b} (hi : i ∈ A) (hj : j ∈ A) (ha : a ∈ K) (hb : b ∈ K)
    (hia : G.Adj i a) (hjb : G.Adj j b) : i = j := by
  have impossible {i j a b} (hi : i ∈ A) (hj : j ∈ A) (ha : a ∈ K) (hb : b ∈ K)
      (hia : G.Adj i a) (hjb : G.Adj j b) (hlt : f i < f j) : False := by
    obtain ⟨R,⟨hra,hR⟩,hm⟩ := maximal_set
      (fun R => a ∈ R ∧ Frontier G s t i A f R)
      ⟨{a},by simp,frontier_first h.order hi (hk.outside a ha) hia⟩
    have hrb : b ∈ R := by
      by_contra hh
      obtain ⟨u,_,hu,v,hv,hvn,he⟩ := hk.conn R ⟨a,ha,hra⟩ ⟨b,hb,hh⟩
      have ht := hm _ ⟨mem_insert_of_mem hra,frontier_step hR hu hvn (hk.outside _ hv) he⟩
      rw [card_insert_of_notMem hvn] at ht
      omega
    obtain ⟨B,g,hsub,_,hg,hgap⟩ := hR.reach b hrb
    have hlt' : A.card < B.card := card_lt_card ⟨hsub,fun hh => hk.outside b hb (hh hg.tip)⟩
    exact hlt'.not_ge (h.bound B g (finish hg (hsub hj) hjb.symm (hgap j hj hlt)))
  rcases lt_trichotomy (f i) (f j) with hlt|he|hgt
  · exact (impossible hi hj ha hb hia hjb hlt).elim
  · exact h.order.inj _ hi _ hj he
  exact (impossible hj hi hb ha hjb hia hgt).elim

end Gap.Ear
