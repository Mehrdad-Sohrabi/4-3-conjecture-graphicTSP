import Gap.Terminal

/-!
# Two-terminal replacement at a virtual edge (Sections 8 and 9)

The virtual edge has its own multiplicity, even when its endpoints
already have a physical edge. The combined graph uses the disjoint
union of the two vertex types. Its host may have unused extra edges.
-/
noncomputable section
namespace Gap.Replacement
open Finset Sum
open scoped Classical
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {m : V → V → ℕ} {n : W → W → ℕ} {a b : V} {u v : W} {k : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph (V ⊕ W)}

/-- The matrix including a separately labelled virtual edge. -/
def link (m : V → V → ℕ) (a b : V) (k : ℕ) (i j : V) : ℕ :=
  m i j + (if j = b then if i = a then k else 0 else 0) +
    (if j = a then if i = b then k else 0 else 0)

/-- The first attachment is always present, while the second has exactly
the old virtual multiplicity. -/
def first (k : ℕ) : ℕ := if k = 1 then 1 else 2

theorem first_pos (k : ℕ) : 0 < first k := by unfold first; split <;> decide
@[simp] theorem first_single (k : ℕ) : first k = 1 ↔ k = 1 := by
  unfold first
  split <;> omega

def boundary (a b : V) (u v : W) (k : ℕ) (i : V) (j : W) : ℕ :=
  (if j = u then if i = a then first k else 0 else 0) +
    (if j = v then if i = b then k else 0 else 0)

def splice (m : V → V → ℕ) (n : W → W → ℕ) (a b : V) (u v : W) (k : ℕ) :
    V ⊕ W → V ⊕ W → ℕ
  | inl i, inl j => m i j
  | inl i, inr j => boundary a b u v k i j
  | inr i, inl j => boundary a b u v k j i
  | inr i, inr j => n i j

theorem link_deg (m : V → V → ℕ) (a b : V) (k : ℕ) (i : V) :
    deg (link m a b k) i = deg m i +
      (if i = a then k else 0) + (if i = b then k else 0) := by
  simp [deg,link,sum_add_distrib]

theorem link_length (m : V → V → ℕ) (a b : V) (k : ℕ) :
    length (link m a b k) = length m + k := by
  simp [length,link_deg,sum_add_distrib]
  ring

theorem deg_left (m : V → V → ℕ) (n : W → W → ℕ) (a b : V) (u v : W) (k : ℕ) (i : V) :
    deg (splice m n a b u v k) (inl i) = deg m i +
      (if i = a then first k else 0) + (if i = b then k else 0) := by
  simp [deg,Fintype.sum_sum_type,splice,boundary,sum_add_distrib,add_assoc]

theorem deg_right (m : V → V → ℕ) (n : W → W → ℕ) (a b : V) (u v : W) (k : ℕ) (i : W) :
    deg (splice m n a b u v k) (inr i) = deg n i +
      (if i = u then first k else 0) + (if i = v then k else 0) := by
  simp only [deg,Fintype.sum_sum_type,splice,boundary,sum_add_distrib]
  simp only [← ite_sum_zero]
  simp
  omega

theorem splice_length (m : V → V → ℕ) (n : W → W → ℕ) (a b : V) (u v : W) (k : ℕ) :
    length (splice m n a b u v k) =
      length (link m a b k) + length n + first k := by
  rw [link_length]
  simp [length,Fintype.sum_sum_type,deg_left,deg_right,sum_add_distrib]
  ring

/-- A spanning physical multigraph without a parity condition yet. -/
structure Physical (G : SimpleGraph V) (m : V → V → ℕ) : Prop where
  symm : ∀ i j, m i j = m j i
  supp : ∀ i j, ¬ G.Adj i j → m i j = 0
  conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < cut m S

/-- Physical edges and the two attachments are available in the final host. -/
structure Sites (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph (V ⊕ W))
    (a b : V) (u v : W) : Prop where
  outer : ∀ i j, G.Adj i j → K.Adj (inl i) (inl j)
  inner : ∀ i j, H.Adj i j → K.Adj (inr i) (inr j)
  left : K.Adj (inl a) (inr u)
  right : K.Adj (inl b) (inr v)
  distinct : u ≠ v

/-- Connectivity is required only after adjoining the virtual label. -/
structure Outer (G : SimpleGraph V) (a b : V) (m : V → V → ℕ) (k : ℕ) : Prop where
  symm : ∀ i j, m i j = m j i
  supp : ∀ i j, ¬ G.Adj i j → m i j = 0
  conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < cut (link m a b k) S
  cap : k ≤ 2

/-- An open state is required if and only if the virtual edge is single. -/
def State (H : SimpleGraph W) (u v : W) (n : W → W → ℕ) (k : ℕ) : Prop :=
  if k = 1 then OpenTour H u v n else Tour H n

theorem State.physical (h : State H u v n k) : Physical H n := by
  unfold State at h
  split at h <;> exact ⟨h.symm,h.supp,h.conn⟩

private theorem constant_of_conn
    (hc : ∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < cut m S)
    (p : V → Prop) (hp : ∀ i j, 0 < m i j → (p i ↔ p j)) (i j : V) : p i ↔ p j := by
  suffices step : ∀ i j, p i → p j from ⟨step i j,step j i⟩
  intro x y hx
  by_contra hy
  let S := univ.filter p
  have hS : S ≠ univ := by
    intro hs
    have h : y ∈ S := hs.symm ▸ mem_univ _
    exact hy (mem_filter.mp h).2
  have hz : cut m S = 0 := by
    apply sum_eq_zero
    intro z hz
    apply sum_eq_zero
    intro w hw
    exact Nat.eq_zero_of_not_pos fun h =>
      mem_compl.mp hw (mem_filter.mpr ⟨mem_univ _,(hp _ _ h).mp (mem_filter.mp hz).2⟩)
  exact (hc S ⟨_,mem_filter.mpr ⟨mem_univ _,hx⟩⟩ hS).ne' hz

private theorem conn_of_constant (hs : ∀ i j, m i j = m j i)
    (h : ∀ p : V → Prop, (∀ i j, 0 < m i j → (p i ↔ p j)) →
      ∀ i j, p i ↔ p j) :
    ∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < cut m S := by
  rintro S ⟨i,hi⟩ hS
  by_contra! hn
  have step (a b : V) (he : 0 < m a b) (ha : a ∈ S) : b ∈ S := by
    by_contra hb
    have hl : m a b ≤ cut m S := by
      apply le_trans _ (single_le_sum (f := fun x => ∑ y ∈ Sᶜ, m x y)
        (fun _ _ => Nat.zero_le _) ha)
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_compl.mpr hb)
    omega
  have hc (a b : V) (he : 0 < m a b) : a ∈ S ↔ b ∈ S :=
    ⟨step _ _ he,step _ _ (by rw [hs]; exact he)⟩
  exact hS (eq_univ_of_forall fun j => (h (· ∈ S) hc i j).mp hi)

/-- A zero cut cannot split the inside or the outside. The first attachment
then identifies their colors. When the virtual edge is used, the second
attachment ensures that its endpoints also have the same color. -/
theorem physical (hs : Sites G H K a b u v) (hm : Outer G a b m k) (hn : Physical H n) :
    Physical K (splice m n a b u v k) := by
  have hsym (i j : V ⊕ W) : splice m n a b u v k i j = splice m n a b u v k j i := by
    cases i <;> cases j <;> simp only [splice]
    · exact hm.symm _ _
    · exact hn.symm _ _
  have cross (i : V) (j : W) (he : ¬ K.Adj (inl i) (inr j)) :
      boundary a b u v k i j = 0 := by
    have := hs.left
    have := hs.right
    unfold boundary
    split_ifs <;> grind
  refine ⟨hsym,?_,conn_of_constant hsym ?_⟩
  · intro i j he
    cases i <;> cases j
    · exact hm.supp _ _ (mt (hs.outer _ _) he)
    · exact cross _ _ he
    · exact cross _ _ fun h => he h.symm
    · exact hn.supp _ _ (mt (hs.inner _ _) he)
  intro p hp
  have right := constant_of_conn hn.conn (fun i => p (inr i)) (fun i j => hp (inr i) (inr j))
  have h₀ := hp (inl a) (inr u) (by simp [splice,boundary,first_pos])
  have h₁ (hk : 0 < k) : p (inl a) ↔ p (inl b) := by
    have h₂ := hp (inl b) (inr v) (by simp [splice,boundary,hk])
    exact h₀.trans ((right u v).trans h₂.symm)
  have left : ∀ i j, p (inl i) ↔ p (inl j) := by
    apply constant_of_conn hm.conn (fun i => p (inl i))
    intro i j he
    by_cases ht : 0 < m i j
    · exact hp (inl i) (inl j) ht
    have hk : 0 < k := by unfold link at he; split_ifs at he <;> omega
    have hpair : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
      unfold link at he
      split_ifs at he <;> grind
    rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h₁ hk
    · exact (h₁ hk).symm
  have all (i : V ⊕ W) : p i ↔ p (inl a) := by
    cases i with
    | inl i => exact left i a
    | inr i => exact (right i u).trans h₀.symm
  exact fun i j => (all i).trans (all j).symm

theorem outer_parity (m : V → V → ℕ) (n : W → W → ℕ) (a b : V) (u v : W)
    {k : ℕ} (hk : k ≤ 2) (i : V) :
    Odd (deg (splice m n a b u v k) (inl i)) ↔ Odd (deg (link m a b k) i) := by
  rw [deg_left,link_deg,Nat.odd_iff,Nat.odd_iff]
  unfold first
  split_ifs <;> omega

theorem inner_parity (m : V → V → ℕ) (a b : V) (huv : u ≠ v)
    (hk : k ≤ 2) (h : State H u v n k) (i : W) :
    Even (deg (splice m n a b u v k) (inr i)) := by
  rw [deg_right,Nat.even_iff]
  unfold State at h
  split at h
  · have ht := h.odd i
    rw [Nat.odd_iff] at ht
    unfold first
    split_ifs <;> grind
  · have ht := Nat.even_iff.mp (h.even i)
    unfold first
    split_ifs <;> omega

theorem closed (hs : Sites G H K a b u v) (hm : Outer G a b m k)
    (hn : State H u v n k) (hp : ∀ i, Even (deg (link m a b k) i)) :
    Tour K (splice m n a b u v k) := by
  have h := physical hs hm hn.physical
  refine ⟨h.symm,h.supp,?_,h.conn⟩
  rintro (i|i)
  · have he := outer_parity m n a b u v hm.cap i
    rw [Nat.odd_iff,Nat.odd_iff] at he
    have hi := Nat.even_iff.mp (hp i)
    rw [Nat.even_iff]
    omega
  exact inner_parity m a b hs.distinct hm.cap hn i

theorem opened (hs : Sites G H K a b u v) (hm : Outer G a b m k)
    (hn : State H u v n k) {s t : V}
    (hp : ∀ i, Odd (deg (link m a b k) i) ↔ i = s ∨ i = t) :
    OpenTour K (inl s) (inl t) (splice m n a b u v k) := by
  have h := physical hs hm hn.physical
  refine ⟨h.symm,h.supp,?_,h.conn⟩
  rintro (i|i)
  · simpa using (outer_parity m n a b u v hm.cap i).trans (hp i)
  have he := Nat.even_iff.mp (inner_parity m a b hs.distinct hm.cap hn i)
  simp [Nat.odd_iff,he]

end Gap.Replacement
