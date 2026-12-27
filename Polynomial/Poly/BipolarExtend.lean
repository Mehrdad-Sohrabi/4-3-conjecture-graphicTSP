import Poly.BipolarTest
namespace Poly.Pathway
open Poly.Layout Poly.Trim Gap Gap.Links Gap.Separation Finset
variable {V E : Type} [DecidableEq V] {L : Ends V E} {u v w : V} {A : Finset E} {e : E}
variable [Fintype V] [Fintype E] [DecidableEq E]
    {p : Input} {I : V → ℕ} {J : E → Link} {l : Table} {d : E}

namespace Model
variable (m : Model I J L e p)
include m


theorem top (i : V) : rate p I i ≤ rate p I (L.a e) := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (rate p I) ⟨i,mem_univ i⟩
  by_cases h : j = L.a e
  · subst j; exact hj i (mem_univ i)
  obtain ⟨k,_,hk⟩ := m.fit.following h
  exact (hk.not_ge (hj k (mem_univ _))).elim

theorem bottom (i : V) : rate p I (L.b e) ≤ rate p I i := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (rate p I) ⟨i,mem_univ i⟩
  by_cases h : j = L.b e
  · subst j; exact hj i (mem_univ i)
  obtain ⟨k,_,hk⟩ := m.fit.previous h
  exact (hk.not_ge (hj k (mem_univ _))).elim

theorem endpoint_max (q : Interval L (rate p I) A u v)
    (h : ∀ d, (∃ a b, L.joins d a b ∧ Move L (rate p I) A a b) → False) :
    u = L.a e ∧ v = L.b e := by
  constructor
  · by_contra hn
    obtain ⟨w,⟨_,k,hk⟩,hlt⟩ := m.fit.following hn
    exact h k ⟨u,w,hk,by simp [q.path.first],.inl ⟨hlt,fun i hi => (q.bounds _ hi).2⟩⟩
  by_contra hn
  obtain ⟨w,⟨_,k,hk⟩,hlt⟩ := m.fit.previous hn
  exact h k ⟨v,w,hk,by simp [q.path.last],.inr ⟨hlt,fun i hi => (q.bounds _ hi).1⟩⟩

theorem extend_one (q : Interval L (rate p I) A u v)
    (h : ∃ a b, L.joins d a b ∧ Move L (rate p I) A a b) :
    d ≠ e ∧ d ∉ A ∧ ∃ i j, Interval L (rate p I) (insert d A) i j := by
  have hi : Function.Injective (rate p I) := m.fit.inj
  obtain ⟨a,b,hj,h₀,hh⟩ := h
  rcases hh with ⟨hlt,hm⟩|⟨hlt,hm⟩
  · have hu := hm u (by simp [q.path.first])
    obtain rfl : a = u := hi (le_antisymm (q.bounds a h₀).2 hu)
    have he : d ≠ e := by
      rintro rfl
      have := m.top b
      have := m.bottom v
      have := q.lt
      unfold Ends.joins at hj
      grind
    obtain ⟨hn,hq⟩ := q.higher (Or.symm hj) hlt
    exact ⟨he,hn,_,_,hq⟩
  have hv := hm v (by simp [q.path.last])
  obtain rfl : a = v := hi (le_antisymm hv (q.bounds a h₀).1)
  have he : d ≠ e := by
    rintro rfl
    have := m.bottom b
    have := m.top u
    have := q.lt
    unfold Ends.joins at hj
    grind
  obtain ⟨hn,hq⟩ := q.lower (Or.symm hj) hlt
  exact ⟨he,hn,_,_,hq⟩

theorem done (hl : l ⊆ p.2) (hh : cand p l = []) (ls : Table) :
    setOfLinks J (ls.foldl (advance p) l) = setOfLinks J l := by
  have step (b : Table) (he : setOfLinks J b = setOfLinks J l) : cand p b = [] →
      ∀ z, setOfLinks J (advance p b z) = setOfLinks J l := by
    intro h z
    rw [← he]
    ext d
    simp [advance,h,m.link_in]
  suffices hx : ∀ b : Table, b ⊆ p.2 → setOfLinks J b = setOfLinks J l →
      setOfLinks J (ls.foldl (advance p) b) = setOfLinks J l from hx l hl rfl
  induction ls with
  | nil => exact fun _ _ h => h
  | cons z zs ih =>
    intro b hb he
    have h : cand p b = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨d,rfl⟩ := (m.keys a).mp (List.mem_filter.mp ha).1
      rw [m.passes hb,he,← m.passes hl,hh] at ha
      contradiction
    exact ih _ List.filter_sublist.subset (step b he h z)

end Model
end Poly.Pathway
