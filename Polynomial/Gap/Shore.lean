import Gap.Common

/-! # Cut identities and noncrossing arguments for Section 9.3
We work before suppression. Noncrossing only needs three-edge
connectivity on the marked vertices. Other cuts can have size two.
-/
open Finset
open scoped Classical
namespace Gap.Shore
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  {A B : Finset V}

def m (i j : V) : ℕ := if G.Adj i j then 1 else 0
def flow (A B : Finset V) := ∑ i ∈ A, ∑ j ∈ B, m G i j
abbrev d (A : Finset V) := cut (m G) A

omit [Fintype V] [DecidableEq V] in
theorem swap (A B : Finset V) : flow G A B = flow G B A := by
  rw [flow,flow,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [m,G.adj_comm j i]

theorem flip (S : Finset V) : d G Sᶜ = d G S := by
  unfold d cut
  rw [compl_compl]
  exact swap G _ _

omit [Fintype V] in
theorem union_left (h : Disjoint A B) (S : Finset V) :
    flow G (A ∪ B) S = flow G A S + flow G B S := sum_union h

omit [Fintype V] in
theorem union_right (h : Disjoint A B) (S : Finset V) :
    flow G S (A ∪ B) = flow G S A + flow G S B := by
  rw [swap,union_left G h,swap G A,swap G B]

theorem partition (h : Disjoint A B) :
    d G A + d G B = d G (A ∪ B) + 2 * flow G A B := by
  have hx : Aᶜ = B ∪ (A ∪ B)ᶜ := by
    ext i; have : i ∈ A → i ∉ B := fun hi => disjoint_left.mp h hi; simp; tauto
  have hy : Bᶜ = A ∪ (A ∪ B)ᶜ := by
    ext i; have : i ∈ A → i ∉ B := fun hi => disjoint_left.mp h hi; simp; tauto
  change flow G A Aᶜ + flow G B Bᶜ = flow G (A ∪ B) (A ∪ B)ᶜ + _
  rw [hx,hy,union_right G (disjoint_compl_right.mono_left subset_union_right),
    union_right G (disjoint_compl_right.mono_left subset_union_left),union_left G h,swap G B A]
  omega

theorem split (A B : Finset V) :
    d G (A ∩ B) + d G (A ∩ Bᶜ) = d G A + 2 * flow G (A ∩ B) (A ∩ Bᶜ) := by
  have he : (A ∩ B) ∪ (A ∩ Bᶜ) = A := by ext; simp
  have hd : Disjoint (A ∩ B) (A ∩ Bᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  rw [partition G hd,he]

theorem submod (A B : Finset V) :
    d G (A ∩ B) + d G (Aᶜ ∩ Bᶜ) ≤ d G A + d G B := by
  have hx := split G (A ∩ B)ᶜ A
  have hpart : (A ∩ B)ᶜ ∩ A = A ∩ Bᶜ := by ext; simp; tauto
  have hrest : (A ∩ B)ᶜ ∩ Aᶜ = Aᶜ := by ext; simp
  rw [hpart,hrest,flip,flip] at hx
  have hl : flow G (A ∩ Bᶜ) (Aᶜ ∩ Bᶜ) ≤ flow G (A ∩ Bᶜ) Aᶜ :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset inter_subset_left
  have hu := split G Bᶜ A
  rw [flip,inter_comm Bᶜ A,inter_comm Bᶜ Aᶜ] at hu
  omega

/-- Uncrossing on the two sides of A. At equality the two cuts inside
A have sum congruent to d(A) modulo two. The argument covers a 3-cut
against a 3-cut as well as a 2-cut against a 3-cut. -/
theorem no_cross (A B : Finset V) (hB : d G B ≤ 3)
    (h1 : d G A ≤ d G (A ∩ B)) (h2 : 3 ≤ d G (A ∩ Bᶜ))
    (h3 : d G A + 3 ≤ d G (Aᶜ ∩ B) + d G (Aᶜ ∩ Bᶜ)) : False := by
  have h := submod G A B
  have hh := submod G A Bᶜ
  rw [compl_compl,flip] at hh
  have := split G A B
  omega

def ConnectedOn (C : Finset V) (k : ℕ) :=
  ∀ S : Finset V, ∀ i ∈ C, i ∈ S → ∀ j ∈ C, j ∉ S → k ≤ d G S

theorem laminar {C : Finset V} (h : ConnectedOn G C 3)
    (ha : d G A = 3) (hb : d G B = 3) {p q : V}
    (hp : p ∈ C) (hq : q ∈ C) (hpA : p ∈ A) (hpB : p ∈ B) (hqA : q ∉ A) (hqB : q ∉ B) :
    (∀ i ∈ C, i ∈ A → i ∈ B) ∨ (∀ i ∈ C, i ∈ B → i ∈ A) := by
  by_contra! hf
  obtain ⟨⟨x,hx,hxA,hxB⟩,y,hy,hyB,hyA⟩ := hf
  have h1 := h (A ∩ B) p hp (by simp [hpA,hpB]) q hq (by simp [hqA])
  have h2 := h (A ∩ Bᶜ) x hx (by simp [hxA,hxB]) q hq (by simp [hqA])
  have h3 := h (Aᶜ ∩ B) y hy (by simp [hyA,hyB]) p hp (by simp [hpA])
  have h4 := h (Aᶜ ∩ Bᶜ) q hq (by simp [hqA,hqB]) p hp (by simp [hpA])
  exact no_cross G A B hb.le (ha.le.trans h1) h2 (by omega)

theorem value (S : Finset V) (p : V) (_hp : p ∈ S) {u v : V} (hu : u ∉ S) (hv : v ∉ S)
    (huv : u ≠ v) (he : G.Adj p u) (hf : G.Adj p v) :
    2 ≤ flow G {p} Sᶜ := by
  have hs : ({u,v} : Finset V) ⊆ Sᶜ :=
    insert_subset (mem_compl.mpr hu) (singleton_subset_iff.mpr (mem_compl.mpr hv))
  rw [flow,sum_singleton]
  apply le_trans _ (sum_le_sum_of_subset (f:=m G p) hs)
  rw [sum_pair huv]
  simp [m,he,hf]

theorem transfer {p u v : V} (hp : p ∈ A) (hu : u ∉ A) (hv : v ∉ A)
    (huv : u ≠ v) (he : G.Adj p u) (hf : G.Adj p v) (h3 : d G {p} = 3) :
    d G (A.erase p) < d G A := by
  have hl := value G A p hp hu hv huv he hf
  have hh := split G (A.erase p)ᶜ {p}
  have eq1 : (A.erase p)ᶜ ∩ {p} = {p} := by ext; simp
  have eq2 : (A.erase p)ᶜ ∩ {p}ᶜ = Aᶜ := by
    ext i
    simp
    grind
  rw [eq1,eq2,h3,flip,flip] at hh
  omega

end
end Gap.Shore
