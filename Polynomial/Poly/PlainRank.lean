import Poly.PlainWalk

namespace Poly.Plain
open Poly.Layout Poly.Pathway Gap Gap.Links Gap.Separation Finset

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {L : Ends V E} {p : Pathway.Input} {I : V → ℕ} {J : E → Link} {d a : E} {q x : V}
    {b : Bool}

abbrev top (L : Ends V E) (d : E) (b : Bool) := if b then L.a d else L.b d
abbrev lv (p : Pathway.Input) (I : V → ℕ) (b : Bool) (x : V) := level (p,b) (I x)

variable (m : Model I J L d p)
include m

omit [Fintype E] [DecidableEq E] in
theorem bounded (x : V) : rate p I x ≤ p.1.2.length :=
  (m.fit.rank_props x).2 _ (m.fit.complete x)

theorem smaller :
    lv p I b x < lv p I b q ↔ if b then rate p I q < rate p I x else rate p I x < rate p I q := by
  cases b
  · exact Iff.rfl
  have := bounded m x
  have := bounded m q
  change p.1.2.length - rate p I x < p.1.2.length - rate p I q ↔ rate p I q < rate p I x
  omega

theorem bottom (x : V) (b : Bool) : lv p I b (top L d b) ≤ lv p I b x := by
  cases b
  · exact m.bottom x
  exact Nat.sub_le_sub_left (m.top x) _

theorem candidates (x : V) (b : Bool) (z : Link) :
    z ∈ exits (p,b) (I x) ↔ ∃ a y, J a = z ∧ L.joins a x y ∧ lv p I b y < lv p I b x := by
  simp only [exits,List.mem_filter,m.keys,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,rfl⟩,h₁,h₂⟩
    have hh := m.endpoint.mp h₁
    rw [m.opp hh] at h₂
    exact ⟨a,_,rfl,pair_at hh,h₂⟩
  rintro ⟨a,y,rfl,ha,hr⟩
  have h₁ : L.a a = x ∨ L.b a = x := by unfold Ends.joins at ha; tauto
  have h₂ : alt L x a = y := by unfold Ends.joins at ha; unfold alt; split_ifs <;> grind
  refine ⟨⟨a,rfl⟩,m.endpoint.mpr h₁,?_⟩
  rw [m.opp h₁,h₂]
  exact hr

theorem still (h : x = top L d b) (s : Table) :
    next (p,b) (I x,s) = (I x,s) := by
  have he : exits (p,b) (I x) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨a,y,_,_,hr⟩ := (candidates m _ _ _).mp hz
    rw [h] at hr
    exact hr.not_ge (bottom m y b)
  simp only [next,he,List.isEmpty_nil,ite_true]

theorem moves (h : x ≠ top L d b) (s : Table) :
    ∃ a y, L.joins a x y ∧ lv p I b y < lv p I b x ∧ next (p,b) (I x,s) = (I y,J a :: s) := by
  have hc : ∃ z, z ∈ exits (p,b) (I x) := by
    simp only [candidates m]
    cases b
    · obtain ⟨y,⟨_,a,ha⟩,hr⟩ := m.fit.previous h
      exact ⟨_,a,y,rfl,ha,hr⟩
    obtain ⟨y,⟨_,a,ha⟩,hr⟩ := m.fit.following h
    exact ⟨_,a,y,rfl,ha,(smaller m).mpr hr⟩
  obtain ⟨a,y,he,ha,hy⟩ := (candidates m _ _ _).mp (head_witness default hc)
  have h₁ : L.a a = x ∨ L.b a = x := by unfold Ends.joins at ha; tauto
  have h₂ : alt L x a = y := by unfold Ends.joins at ha; unfold alt; split_ifs <;> grind
  have hn : (exits (p,b) (I x)).isEmpty = false := by
    rcases hc with ⟨z,hz⟩
    exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hz)
  exact ⟨a,y,ha,hy,by simp only [next,hn,Bool.false_eq_true,ite_false,← he,m.opp h₁,h₂]⟩

end Poly.Plain
