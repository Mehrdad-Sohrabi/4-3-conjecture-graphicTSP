import Poly.BipolarSetup
import Poly.BipolarInterval
namespace Poly.Pathway
open Poly.Layout Poly.Trim Gap Gap.Links Gap.Separation Finset
variable {V E : Type} [DecidableEq V] {L : Ends V E} {u v w : V} {A : Finset E} {e : E}

variable [Fintype V] [Fintype E] [DecidableEq E]
    {p : Input} {I : V → ℕ} {J : E → Link} {l : Table} {d : E}

structure Model (I : V → ℕ) (J : E → Link) (L : Ends V E) (e : E) (p : Input) : Prop where
  fit : Bipolar.Fits I (graph L) (L.b e) (L.a e) p.1
  inj : Function.Injective J
  keys : ∀ z, z ∈ p.2 ↔ ∃ d, J d = z
  ends : ∀ d, (J d).2 = (I (L.a d),I (L.b d)) ∨ (J d).2 = (I (L.b d),I (L.a d))

def setOfLinks (J : E → Link) (l : Table) := univ.filter fun d => J d ∈ l
@[simp] theorem key : d ∈ setOfLinks J l ↔ J d ∈ l := by simp [setOfLinks]
def rate (p : Input) (I : V → ℕ) (x : V) := Bipolar.rank p.1 (I x)
def Move (L : Ends V E) (f : V → ℕ) (A : Finset E) (u w : V) : Prop :=
  degree L A u ≠ 0 ∧ ((f u < f w ∧ ∀ i, degree L A i ≠ 0 → f i ≤ f u) ∨
   (f w < f u ∧ ∀ i, degree L A i ≠ 0 → f u ≤ f i))

namespace Model
variable (m : Model I J L e p)
include m

theorem link_in (d : E) : J d ∈ p.2 := (m.keys _).mpr ⟨_,rfl⟩

theorem endpoint {u : V} :
    (J d).2.1 = I u ∨ (J d).2.2 = I u ↔ L.a d = u ∨ L.b d = u := by
  rcases m.ends d with h|h <;> simp [h,m.fit.graph.inj.eq_iff,or_comm]

theorem touch (hl : l ⊆ p.2) (u : V) :
    touches l (I u) ↔ degree L (setOfLinks J l) u ≠ 0 := by
  rw [touches,List.any_eq_true]
  constructor
  · rintro ⟨z,hz,hu⟩
    obtain ⟨a,rfl⟩ := (m.keys z).mp (hl hz)
    have hi := (m.endpoint (d:=a) (u:=u)).mp (by simpa using hu)
    exact Nat.ne_of_gt (card_pos.mpr ⟨a,mem_filter.mpr ⟨key.mpr hz,hi⟩⟩)
  intro h
  obtain ⟨a,ha,hi⟩ := incident h
  exact ⟨_,key.mp ha,by simpa using (m.endpoint.mpr hi)⟩

theorem all_marks (hl : l ⊆ p.2) (P : ℕ → Prop) :
    (∀ z ∈ l, P z.2.1 ∧ P z.2.2) ↔
      ∀ u, degree L (setOfLinks J l) u ≠ 0 → P (I u) := by
  constructor
  · intro h u hu
    obtain ⟨a,ha,hi⟩ := incident hu
    have hh := h _ (key.mp ha)
    rcases m.endpoint.mpr hi with he|he
    · rw [← he]; exact hh.1
    rw [← he]; exact hh.2
  intro h z hz
  obtain ⟨a,rfl⟩ := (m.keys z).mp (hl hz)
  have he := ends_pos (L:=L) (key.mpr hz)
  rcases m.ends a with ht|ht <;> rw [ht]
  · exact ⟨h _ he.1,h _ he.2⟩
  exact ⟨h _ he.2,h _ he.1⟩

theorem test (hl : l ⊆ p.2) (u w : V) :
    across p.1 l (I u) (I w) ↔ Move L (rate p I) (setOfLinks J l) u w := by
  simp only [across,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq,
    m.touch hl,Move,rate]
  rw [m.all_marks hl (fun n => Bipolar.rank p.1 n ≤ Bipolar.rank p.1 (I u)),
      m.all_marks hl (fun n => Bipolar.rank p.1 (I u) ≤ Bipolar.rank p.1 n)]

theorem passes (hl : l ⊆ p.2) (d : E) :
    J d ∈ cand p l ↔
      ∃ u w, L.joins d u w ∧ Move L (rate p I) (setOfLinks J l) u w := by
  simp only [cand,List.mem_filter,m.link_in,true_and,Bool.or_eq_true]
  have hh : across p.1 l (J d).2.1 (J d).2.2 ∨ across p.1 l (J d).2.2 (J d).2.1 ↔
      Move L (rate p I) (setOfLinks J l) (L.a d) (L.b d) ∨
      Move L (rate p I) (setOfLinks J l) (L.b d) (L.a d) := by
    rcases m.ends d with h|h <;> simp only [h,m.test hl] <;> tauto
  rw [hh]
  constructor
  · rintro (h|h)
    · exact ⟨_,_,.inl ⟨rfl,rfl⟩,h⟩
    exact ⟨_,_,.inr ⟨rfl,rfl⟩,h⟩
  rintro ⟨u,v,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),hv⟩ <;> tauto

end Model
end Poly.Pathway
