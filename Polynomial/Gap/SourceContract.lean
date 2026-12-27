import Gap.SourceMarked

/-! Contract the minimum side to one vertex in the physical graph.
The three-cut matching ensures that all other rows retain a bijection
of neighbours, even if the old dummy had one endpoint on that side. -/
noncomputable section
namespace Gap.Source.Minimal
open Finset Slots Shore Blocks
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p x i j : V} {S : Finset V}

abbrev Outer (S : Finset V) := Option ↥Sᶜ

def proj (S : Finset V) (i : V) : Outer S :=
  if hi : i ∈ S then none else some ⟨i,mem_compl.mpr hi⟩

def graph (G : SimpleGraph V) (S : Finset V) := G.map (proj S)

def restore (G : SimpleGraph V) (S : Finset V) (M : Outer S → Outer S → ℕ) (i j : V) :=
  if G.Adj i j then M (proj S i) (proj S j) else 0

@[simp] theorem proj_eq (S : Finset V) (i) : proj S i = none ↔ i ∈ S := by
  unfold proj
  split <;> simp_all

@[simp] theorem proj_some (i : ↥Sᶜ) : proj S i.val = some i := by
  simp [proj,mem_compl.mp i.property]

theorem same (hi : i ∉ S) : proj S i = proj S j ↔ i = j := by
  unfold proj
  split_ifs <;> simp_all [Subtype.ext_iff]; grind

theorem survives (hi : i ∉ S) (he : G.Adj i j) :
    (graph G S).Adj (proj S i) (proj S j) :=
  ⟨mt (same hi).mp he.ne, i,j,he,rfl,rfl⟩

theorem lift_adjacency (hi : i ∉ S) {w : Outer S} (he : (graph G S).Adj (proj S i) w) :
    ∃ j, G.Adj i j ∧ proj S j = w := by
  obtain ⟨_,u,v,hv,hu,hv'⟩ := he
  obtain rfl := (same hi).mp hu.symm
  exact ⟨v,hv,hv'⟩

theorem restore_symm {M : Outer S → Outer S → ℕ} (hs : ∀ i j, M i j = M j i) (i j : V) :
    restore G S M i j = restore G S M j i := by
  unfold restore
  rw [G.adj_comm,hs]

theorem cut_symm {m : V → V → ℕ} (hs : ∀ i j, m i j = m j i) (A : Finset V) :
    Gap.cut m Aᶜ = Gap.cut m A := by
  rw [Gap.cut,Gap.cut,compl_compl,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hs j i

variable (h : Minimal G p x S)
include h

theorem onto : Function.Surjective (proj S) := by
  rintro (_|i)
  · obtain ⟨v,hv,_⟩ := h.left
    exact ⟨v,(proj_eq _ _).mpr hv⟩
  exact ⟨i.val,proj_some i⟩

theorem no_double (hi : i ∉ S) (hj : G.Adj i j) {k : V} (hk : G.Adj i k)
    (he : proj S j = proj S k) : j = k := by
  by_cases hm : j ∈ S
  · exact h.unique hi hm ((proj_eq _ _).mp (he.symm.trans ((proj_eq _ _).mpr hm))) hj hk
  exact (same hm).mp he

theorem lift_sum (hi : i ∉ S) (M : Outer S → Outer S → ℕ)
    (hz : ∀ u v, ¬ (graph G S).Adj u v → M u v = 0)
    (A : Finset V) (B : Finset (Outer S)) (he : ∀ j, j ∈ A ↔ proj S j ∈ B) :
    ∑ j ∈ A, restore G S M i j = ∑ j ∈ B, M (proj S i) j := by
  unfold restore
  rw [← sum_filter]
  have hh : (A.filter (G.Adj i)).image (proj S) = B.filter ((graph G S).Adj (proj S i)) := by
    ext w
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(he _).mp (mem_filter.mp hj).1,survives hi (mem_filter.mp hj).2⟩
    intro hw
    obtain ⟨j,hj,rfl⟩ := lift_adjacency hi (mem_filter.mp hw).2
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨(he _).mpr (mem_filter.mp hw).1,hj⟩,rfl⟩
  have hinj : Set.InjOn (proj S) (↑(A.filter (G.Adj i))) :=
    fun _ hj _ hk => h.no_double hi (mem_filter.mp hj).2 (mem_filter.mp hk).2
  rw [← sum_filter_of_ne (p:=(graph G S).Adj (proj S i)) (s:=B) (f:=M (proj S i))
    (fun j _ hn => by_contra fun hm => hn (hz _ _ hm)),← hh,sum_image hinj]

theorem lift_deg (hi : i ∉ S) {M : Outer S → Outer S → ℕ}
    (hz : ∀ u v, ¬ (graph G S).Adj u v → M u v = 0) :
    deg (restore G S M) i = deg M (proj S i) :=
  h.lift_sum hi _ hz univ univ (fun _ => by simp)

theorem lift_cut (A : Finset V) (B : Finset (Outer S)) (he : ∀ j, j ∈ A ↔ proj S j ∈ B)
    (hb : none ∉ B) {M : Outer S → Outer S → ℕ}
    (hz : ∀ u v, ¬ (graph G S).Adj u v → M u v = 0) :
    Gap.cut (restore G S M) A = Gap.cut M B := by
  have hn (i) (hi : i ∈ A) : i ∉ S := fun hs =>
    hb (((proj_eq _ _).mpr hs) ▸ ((he i).mp hi))
  unfold Gap.cut
  apply sum_bij (fun i _ => proj S i)
  · exact fun i hi => (he _).mp hi
  · exact fun i hi _ _ => (same (hn i hi)).mp
  · intro w hw
    obtain ⟨i,rfl⟩ := h.onto w
    exact ⟨i,(he _).mpr hw,rfl⟩
  exact fun i hi => h.lift_sum (hn i hi) _ hz _ _ (fun j => by simp [he])

end Gap.Source.Minimal
