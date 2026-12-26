import Gap.EarSproutRoute

/-! # Orienting a new arm toward its point of attachment -/
noncomputable section
namespace Gap.Ear.Sprout
open Finset Links Separation
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E}
  {K D U A : Finset V} {B : Finset E} {i x y z : V} {e : E} {g h : V → ℕ}

def Leads (L : Ends V E) (g : V → ℕ) (e : E) (x : V) :=
  ∃ y, L.joins e x y ∧ g y < g x

omit [DecidableEq V] in
lemma Leads.unique (he : Leads L g e x) (hd : Leads L g e y) : x = y := by
  obtain ⟨z,hz,hy⟩ := he
  obtain ⟨w,hw,hh⟩ := hd
  unfold Ends.joins at *
  grind

omit [DecidableEq V] in
lemma Leads.transfer (he : Leads L g e x) (hs : h (L.a e) = g (L.a e))
    (ht : h (L.b e) = g (L.b e)) : Leads L h e x := by
  obtain ⟨y,hj,hh⟩ := he
  refine ⟨y,hj,?_⟩
  unfold Ends.joins at hj
  grind

structure Serial (L : Ends V E) (A : Finset V) (B : Finset E) (g : V → ℕ) : Prop where
  bound : ∀ e ∈ B, ∃ x ∈ A, Leads L g e x
  exits : ∀ x ∈ A, ∃! e, e ∈ B ∧ Leads L g e x

lemma Serial.extend (t : Serial L A B g) (hx : x ∉ A) (he : Leads L h e x)
    (hs : ∀ d ∈ B, h (L.a d) = g (L.a d) ∧ h (L.b d) = g (L.b d)) :
    Serial L (insert x A) (insert e B) h := by
  have transport (d) (hd : d ∈ B) (v) : Leads L g d v ↔ Leads L h d v :=
    ⟨fun hw => hw.transfer (hs _ hd).1 (hs _ hd).2,
      fun hw => hw.transfer (hs _ hd).1.symm (hs _ hd).2.symm⟩
  constructor
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact ⟨x,mem_insert_self _ _,he⟩
    obtain ⟨v,hv,hh⟩ := t.bound d hd
    exact ⟨v,mem_insert_of_mem hv,(transport d hd v).mp hh⟩
  intro v hv
  rcases mem_insert.mp hv with hv|hv
  · subst v
    refine ⟨e,⟨mem_insert_self _ _,he⟩,?_⟩
    rintro d ⟨hd,hw⟩
    apply (mem_insert.mp hd).resolve_right
    intro hh
    obtain ⟨v,hv,hd⟩ := t.bound _ hh
    exact hx ((hd.unique ((transport _ hh x).mpr hw)) ▸ hv)
  obtain ⟨d,⟨hd,hw⟩,hu⟩ := t.exits v hv
  refine ⟨d,⟨mem_insert_of_mem hd,(transport _ hd _).mp hw⟩,?_⟩
  rintro d' ⟨hd',ht⟩
  have hne : d' ≠ e := by
    intro h'
    subst d'
    exact ne_of_mem_of_not_mem hv hx (ht.unique he)
  have hm := (mem_insert.mp hd').resolve_left hne
  exact hu d' ⟨hm,(transport _ hm v).mpr ht⟩

lemma Path.avoid (p : Path L K D U i x A B) (hz : z ∉ A) (ht : ¬ End K U i z)
    (e) (he : e ∈ B) : L.a e ≠ z ∧ L.b e ≠ z := by
  obtain ⟨a,ha,b,hb,hj⟩ := p.touches _ he
  have ha' := ne_of_mem_of_not_mem ha hz
  have hb' : b ≠ z := fun h => (h ▸ hb).elim hz ht
  unfold Ends.joins at hj
  grind

variable [Fintype V]

lemma Path.number (p : Path L K D U i x A B) (hd : D ⊆ K)
    (hl : ∀ e, L.a e ≠ L.b e) (init : V → ℕ) :
    ∃ g, (∀ v ∉ A, g v = init v) ∧ Serial L A B g := by
  induction p with
  | done => exact ⟨init,fun _ _ => rfl,by constructor <;> simp⟩
  | @cons x y e A B hx hu hn hj t ih =>
    obtain ⟨g,hg,ht⟩ := ih
    let h (v : V) := if v = x then univ.sup g + 1 else g v
    have hne : y ≠ x := by
      have := hl e
      unfold Ends.joins at hj
      grind
    have hh : Leads L h e x := by
      refine ⟨y,hj,?_⟩
      rw [show h y = g y from ite_eq_right hne,show h x = univ.sup g + 1 from ite_eq_left rfl]
      exact Nat.lt_succ_of_le (le_sup (s:=univ) (f:=g) (mem_univ y))
    refine ⟨h,?_,ht.extend hn hh ?_⟩
    · intro v hv
      simp only [mem_insert,not_or] at hv
      rw [show h v = g v from ite_eq_right hv.1,hg _ hv.2]
    intro d hh
    obtain ⟨ha,hb⟩ := t.avoid hn (by simp [End,hu,hd hx]) _ hh
    exact ⟨ite_eq_right ha,ite_eq_right hb⟩

end Gap.Ear.Sprout

