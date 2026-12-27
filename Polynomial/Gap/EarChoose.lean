import Gap.EarLift

/-!
# First-ear alternatives on a single ordinary cycle

A single certificate supplies the graph, the two routes, and the
choice of central ports. With three ports on an odd rim and no close
turn guarantee we may omit a specified site of a private component
from the two central exits, choosing between its two contacts.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E P : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {L : Ends V E} {z q : V} {side : E → Bool}

/-- The network version of the turn criterion. -/
theorem ports [DecidableEq P]
    (h : Nonseparable L) (hp : Proper L z side) (hq : q ≠ z)
    (port : E → P) (hn : 2 ≤ ((inc L.a L.b q).image port).card)
    {allow : P → P → Prop} (hc : PortConnected ((inc L.a L.b q).image port) allow) :
    ∃ a b p r, a ≠ b ∧ port a ≠ port b ∧ allow (port a) (port b) ∧
      Turn (graph (split L z side)) (some z) none (some q)
        (far L z side q a) (far L z side q b) p r ∧
      Nonempty (Network L z q side p r a b) := by
  obtain ⟨a,b,p,r,hne,⟨hh,ha⟩,ht,hN⟩ := first_network h hp hq (hc.allowed rfl hn)
  exact ⟨a,b,p,r,hne,hh,ha,ht,hN⟩

theorem first_cases {n : ℕ} (h : Nonseparable L) (hp : Proper L z side) (hq : q ≠ z)
    (port : E → Fin n) (hn : 4 ≤ n) (hs : 2 ≤ ((inc L.a L.b q).image port).card)
    {s t : Fin n} (hst : s ≠ t) :
    let S := (inc L.a L.b q).image port
    ∃ a b p r, a ≠ b ∧ port a ≠ port b ∧
      (Circle.Close (port a) (port b) ∨ S.card = 2 ∨ (S.card = 3 ∧ Odd n ∧
        ((s ≠ port a ∧ s ≠ port b) ∨ (t ≠ port a ∧ t ≠ port b)))) ∧
      Turn (graph (split L z side)) (some z) none (some q)
        (far L z side q a) (far L z side q b) p r ∧
      Nonempty (Network L z q side p r a b) := by
  let S := (inc L.a L.b q).image port
  let allow (i j : Fin n) := Circle.Close i j ∨ S.card = 2 ∨ (S.card = 3 ∧ Odd n ∧
    ((s ≠ i ∧ s ≠ j) ∨ (t ≠ i ∧ t ≠ j)))
  have hc : PortConnected S allow := by
    intro A B ha hb hd he
    by_cases hclose : ∃ i ∈ A, ∃ j ∈ B, Circle.Close i j
    · obtain ⟨i,hi,j,hj,hh⟩ := hclose
      exact ⟨i,hi,j,hj,.inl hh⟩
    push Not at hclose
    have hf := Circle.disconnected_ports hn A B ha hb hd hclose
    rw [he] at hf
    rcases hf with h2|⟨h3,ho⟩
    · obtain ⟨i,hi⟩ := ha
      obtain ⟨j,hj⟩ := hb
      exact ⟨i,hi,j,hj,.inr (.inl h2)⟩
    obtain ⟨i,hi,j,hj,hh⟩ := connected_except_pair h3.ge hst A B ha hb hd he
    exact ⟨i,hi,j,hj,.inr (.inr ⟨h3,ho,hh⟩)⟩
  exact ports h hp hq port hs hc

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma arm_next {G : SimpleGraph V} {x s : V} {l : List V}
    (h : Route G x s l) (q : V) (i : Fin l.length) (hi : dst q l i ≠ s) :
    ∃ j, src q l j = dst q l i := by
  have hh : i.val + 1 < l.length := by
    by_contra hn
    have he : i.succ = Fin.last _ := Fin.ext (by simp; omega)
    exact hi (by rw [dst,he,point_last q h])
  exact ⟨⟨i.val+1,hh⟩,rfl⟩

omit [Fintype V] [Fintype E] in
/-- Each internal vertex on either arm has exactly one exit. -/
lemma exits {a b : E} {p r : List (Option V)}
    (N : Network L z q side p r a b)
    (h : Turn (graph (split L z side)) (some z) none (some q)
        (far L z side q a) (far L z side q b) p r)
    (i : Arc p r) (hi : toV z q p r i ≠ z) (hq : toV z q p r i ≠ q) :
    ∃! j, fromV z q p r j = toV z q p r i := by
  have ex : ∃ j, fromV z q p r j = toV z q p r i := by
    cases i with
    | inl i =>
      obtain ⟨j,hj⟩ := arm_next h.left (some q) i (fun he => hi (congrArg (project z) he))
      exact ⟨.inl j,congrArg (project z) hj⟩
    | inr i =>
      obtain ⟨j,hj⟩ := arm_next h.right (some q) i (fun he => hi (congrArg (project z) he))
      exact ⟨.inr j,congrArg (project z) hj⟩
  obtain ⟨j,hj⟩ := ex
  exact ⟨j,hj,fun k hk => N.unique _ _ (hk.trans hj.symm) (fun he => hq (hk.symm.trans he))⟩

end Gap.Ear
