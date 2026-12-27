import Gap.Ear

/-!
# Reducing two paths to a bipolar order

Attach a new vertex to all eligible starting sites and add a dummy
edge joining the two targets. If the new vertex misses the numbered
block, its component has a single point of entry. This is a common
blocker for all routes, including routes starting at a target.
-/
noncomputable section
namespace Gap.Ear
open Finset Numbering
open scoped Classical

variable {V I : Type} {G : SimpleGraph V} {s t x y : V} {l : List V}
  {A K : Finset V} {f : V → ℕ}

lemma Private.contact (h : Private G A K) (hx : x ∈ K) (hy : y ∈ A)
    (p : Route G x y l) : ∃ r ∈ A, r ∈ l ∧ ∃ u ∈ K, G.Adj r u := by
  induction p with
  | one => exact (h.outside _ hx hy).elim
  | @step x y z l he p ih =>
    rcases h.closed _ hx _ he with hh|hh
    · exact ⟨y,hh,List.mem_cons_of_mem _ p.first,x,hx,he.symm⟩
    obtain ⟨r,hr,hl,hr'⟩ := ih hh hy
    exact ⟨r,hr,List.mem_cons_of_mem _ hl,hr'⟩

/-- Add one extra vertex adjacent to the possible starts, and close
the two targets by a dummy edge. -/
def aux (G : SimpleGraph V) (u : I → V) (s t : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some i => ∃ a, u a = i
    | some i, none => ∃ a, u a = i
    | some i, some j => G.Adj i j ∨ i ≠ j ∧ ((i = s ∧ j = t) ∨ (i = t ∧ j = s))
  symm := ⟨by
    rintro (_|i) (_|j) h
    · contradiction
    · exact h
    · exact h
    · rcases h with he|⟨hn,h⟩
      · exact .inl he.symm
      exact .inr ⟨hn.symm,Or.symm (h.imp And.symm And.symm)⟩⟩
  loopless := ⟨by
    rintro (_|i) h
    · contradiction
    · exact h.elim (fun he => he.ne rfl) (fun h => h.1 rfl)⟩

variable {u : I → V}
lemma Route.lift (h : Route G x y l) (u : I → V) (s t : V) :
    Route (aux G u s t) (some x) (some y) (l.map some) := by
  induction h with
  | one => exact .one _
  | @step x y z l he _ ih => exact .step (y:=some y) (Or.inl he) ih

def ToEither (G : SimpleGraph V) (s t x : V) :=
  ∃ y l, Route G x y l ∧ (y = s ∨ y = t)

def Blocks (G : SimpleGraph V) (s t r x : V) :=
  ∀ y l, Route G x y l → (y = s ∨ y = t) → r ∈ l

def Together (G : SimpleGraph V) (s t x y : V) :=
  ∃ r, Blocks G s t r x ∧ Blocks G s t r y

def Unblocked (G : SimpleGraph V) (u : I → V) (s t : V) :=
  ∀ r, ∃ i, ¬ Blocks G s t r (u i)

variable [Fintype V] {S : Finset (Option V)} {g : Option V → ℕ}

lemma aux_block (h : Maximal (aux G u s t) (some s) (some t) S g)
    (hs : ∀ i, ToEither G s t (u i)) (hb : Unblocked G u s t) : none ∈ S := by
  by_contra hn
  obtain ⟨K,hk,hK⟩ := component hn (aux G u s t)
  have contact {i y l} (p : Route G (u i) y l) (hy : y = s ∨ y = t) :
      ∃ r, some r ∈ S ∧ r ∈ l ∧ ∃ v ∈ K, (aux G u s t).Adj (some r) v := by
    have hy' : some y ∈ S := by
      rcases hy with rfl|rfl
      · exact h.order.hi
      · exact h.order.lo
    have hp := Route.step (x:=none) (show (aux G u s t).Adj none (some (u i)) from ⟨i,rfl⟩)
      (p.lift u s t)
    obtain ⟨_|r,hr,hl,hv⟩ := hK.contact hk hy' hp
    · contradiction
    exact ⟨r,hr,by simpa using hl,hv⟩
  obtain ⟨i,_⟩ := hb s
  obtain ⟨y,l,p,hy⟩ := hs i
  obtain ⟨r,hr,_,v,hv,he⟩ := contact p hy
  obtain ⟨j,hj⟩ := hb r
  apply hj
  intro z m q hz
  obtain ⟨a,ha,hm,w,hw,hf⟩ := contact q hz
  rwa [Option.some.inj (h.unique hK hr ha hv hw he hf)]

lemma aux_starts (h : Maximal (aux G u s t) (some s) (some t) S g)
    (hq : none ∈ S) (i : I) (hs : ToEither G s t (u i)) : some (u i) ∈ S := by
  by_contra hn
  obtain ⟨K,hk,hK⟩ := component hn (aux G u s t)
  obtain ⟨y,l,p,hy⟩ := hs
  have hy' : some y ∈ S := by
    rcases hy with rfl|rfl
    · exact h.order.hi
    · exact h.order.lo
  obtain ⟨r,hr,hl,v,hv,he⟩ := hK.contact hk hy' (p.lift u s t)
  have heq := h.unique hK hq hr hk hv ⟨i,rfl⟩ he
  rw [← heq] at hl
  simp at hl

end Gap.Ear
