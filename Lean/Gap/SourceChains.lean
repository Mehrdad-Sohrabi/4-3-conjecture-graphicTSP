import Gap.SourceSection
import Gap.AdaptiveNetwork

/-!
# Suppressing degree-two vertices in the physical graph

A temporary bipolar ordering gives a strict direction on every physical
edge. At each nonterminal degree-two vertex there is a unique predecessor
and successor. Follow these directions to assign each edge its first
and last physical label. This constructs the chains, including those of
length one, without assuming a subdivision witness.
-/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {p x : V} {K : V → Prop}

structure Chains (G : SimpleGraph V) (K : V → Prop) (E : Type) [Fintype E] where
  a : E → V
  b : E → V
  pos : V → ℕ
  adj : ∀ e, G.Adj (a e) (b e)
  step : ∀ e, pos (a e) < pos (b e)
  all : ∀ i j, G.Adj i j → ∃ e, (a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i)
  number : ∀ i, (inc a b i).card = (neigh G i).card
  thru : ∀ i, ¬ K i → ∃ e f, a e = i ∧ b f = i ∧ inc a b i = {e,f}

theorem build_chains (hbase : Shore.ConnectedOn G univ 2) (hsub : Subcubic G)
    (hne : p ≠ x) (hdp : (neigh G p).card = 2)
    (hp : K p) (hx : K x) (hh : ∀ i, (neigh G i).card = 3 → K i) :
    ∃ (E : Type) (_ : Fintype E), Nonempty (Chains G K E) := by
  have hg := Shore.nonseparable hbase hsub
  have hn : 3 ≤ Fintype.card V := by
    have := card_lt_univ_of_notMem (s := neigh G p) (x := p) (by simp)
    have := hdp
    omega
  obtain ⟨f,hf,hd,hu⟩ := Terminal.st hg hne (card_pos.mp (by rw [hdp]; decide))
  obtain ⟨E,inst,A,B,adj,_,hlt,hle,down,up,_,_⟩ := Slice.edge_order hg hn hf hd
  have cover (i j) (he : G.Adj i j) :
      ∃ e, (B e = i ∧ A e = j) ∨ (B e = j ∧ A e = i) := by
    rcases lt_or_gt_of_ne (hf.ne he.ne) with hl|hl
    · obtain ⟨e,h₁,h₂⟩ := up _ _ he hl
      exact ⟨e,.inl ⟨h₁,h₂⟩⟩
    obtain ⟨e,h₁,h₂⟩ := up _ _ he.symm hl
    exact ⟨e,.inr ⟨h₁,h₂⟩⟩
  have number (i) : (inc B A i).card = (neigh G i).card := by
    have eq : inc B A i = inc A B i := by ext; simp [inc,or_comm]
    refine le_antisymm (by rw [eq]; exact hle i) ?_
    let other := fun e => if B e = i then A e else B e
    have hs : neigh G i ⊆ (inc B A i).image other := by
      intro j hj
      have he := mem_neigh.mp hj
      obtain ⟨e,he'⟩ := cover _ _ he
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by grind⟩,by
        have := he.ne; unfold other; split; all_goals grind⟩
    exact (card_le_card hs).trans card_image_le
  refine ⟨E,inst,⟨⟨B,A,f,fun e => (adj e).symm,hlt,cover,number,?_⟩⟩⟩
  intro i hi
  have hip : i ≠ p := fun e => hi (e.symm ▸ hp)
  have hix : i ≠ x := fun e => hi (e.symm ▸ hx)
  have hd3 : (neigh G i).card ≠ 3 := mt (hh i) hi
  obtain ⟨j,hj,hl⟩ := hu i hip hix
  obtain ⟨e,he,_⟩ := up _ _ hj hl
  obtain ⟨d,hd⟩ := down _ hix
  have hed : e ≠ d := by rintro rfl; exact (adj e).ne (hd.trans he.symm)
  refine ⟨e,d,he,hd,?_⟩
  have hs : ({e,d} : Finset E) ⊆ inc B A i :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,.inl he⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,.inr hd⟩))
  have hle : (neigh G i).card ≤ 3 := hsub i
  exact (eq_of_subset_of_card_le hs (by rw [number,card_pair hed]; grind)).symm

theorem Piece.chains (h : Piece G p x) :
    ∃ (E : Type) (_ : Fintype E), Nonempty (Chains G (Core G p x) E) :=
  build_chains h.base h.subcubic h.distinct h.left (.inl rfl) (.inr (.inl rfl))
    (fun _ hi => .inr (.inr hi))

namespace Chains
variable (P : Chains G K E)

abbrev First := {e // K (P.a e)}
abbrev Last := {e // K (P.b e)}

def prev (i : V) (hi : ¬ K i) : E := (P.thru i hi).choose_spec.choose
def next (i : V) (hi : ¬ K i) : E := (P.thru i hi).choose

theorem prev_target (i) (hi : ¬ K i) : P.b (P.prev i hi) = i :=
  (P.thru i hi).choose_spec.choose_spec.2.1

theorem next_source (i) (hi : ¬ K i) : P.a (P.next i hi) = i :=
  (P.thru i hi).choose_spec.choose_spec.1

theorem prev_eq {i} (hi : ¬ K i) {e} (he : P.b e = i) : P.prev i hi = e := by
  have hs := (P.thru i hi).choose_spec.choose_spec.2.2
  have hh : e ∈ inc P.a P.b i := mem_filter.mpr ⟨mem_univ _,.inr he⟩
  rw [hs,mem_insert,mem_singleton] at hh
  change e = P.next i hi ∨ e = P.prev i hi at hh
  exact (hh.resolve_left fun he' => (P.adj e).ne
    ((congrArg P.a he').trans ((P.next_source i hi).trans he.symm))).symm

theorem next_eq {i} (hi : ¬ K i) {e} (he : P.a e = i) : P.next i hi = e := by
  have hs := (P.thru i hi).choose_spec.choose_spec.2.2
  have hh : e ∈ inc P.a P.b i := mem_filter.mpr ⟨mem_univ _,.inl he⟩
  rw [hs,mem_insert,mem_singleton] at hh
  change e = P.next i hi ∨ e = P.prev i hi at hh
  exact (hh.resolve_right fun he' => (P.adj e).ne
    (he.trans ((P.prev_target i hi).symm.trans (congrArg P.b he'.symm)))).symm

def first (e : E) : P.First :=
  if h : K (P.a e) then ⟨e,h⟩ else first (P.prev (P.a e) h)
termination_by P.pos (P.a e)
decreasing_by
  have ht := P.step (P.prev (P.a e) h)
  rwa [P.prev_target] at ht

def upper := 1 + ∑ i, P.pos i

theorem bound (i) : P.pos i < P.upper := by
  have := single_le_sum (s:=univ) (f:=P.pos) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold upper
  omega

def last (e : E) : P.Last :=
  if h : K (P.b e) then ⟨e,h⟩ else last (P.next (P.b e) h)
termination_by P.upper - P.pos (P.b e)
decreasing_by
  have ht := P.step (P.next (P.b e) h)
  rw [P.next_source] at ht
  have := P.bound (P.b e)
  omega

@[simp] theorem first_start (e : P.First) : P.first e.val = e := by
  rw [first,dite_eq_left e.property]

@[simp] theorem last_end (e : P.Last) : P.last e.val = e := by
  rw [last,dite_eq_left e.property]

theorem first_eq (e : E) (he : K (P.a e)) : P.first e = ⟨e,he⟩ := by
  rw [first,dite_eq_left he]

theorem last_eq (e : E) (he : K (P.b e)) : P.last e = ⟨e,he⟩ := by
  rw [last,dite_eq_left he]

theorem follow {i : V} (hi : ¬ K i) : P.first (P.next i hi) = P.first (P.prev i hi) := by
  rw [first]
  simp only [P.next_source,hi,dite_false]

theorem back {i : V} (hi : ¬ K i) : P.last (P.prev i hi) = P.last (P.next i hi) := by
  rw [last]
  simp only [P.prev_target,hi,dite_false]

theorem first_last (e : E) : P.first (P.last e).val = P.first e := by
  induction e using last.induct P with
  | case1 e he => rw [P.last_eq e he]
  | case2 e he ih =>
    rw [last,dite_eq_right he,ih]
    exact P.follow he |>.trans (by rw [P.prev_eq he rfl])

theorem last_first (e : E) : P.last (P.first e).val = P.last e := by
  induction e using first.induct P with
  | case1 e he => rw [P.first_eq e he]
  | case2 e he ih =>
    rw [first,dite_eq_right he,ih]
    exact P.back he |>.trans (by rw [P.next_eq he rfl])

theorem span (e : E) : P.pos (P.a e) < P.pos (P.b (P.last e).val) := by
  induction e using last.induct P with
  | case1 e he => rw [P.last_eq e he]; exact P.step e
  | case2 e he ih =>
    rw [last,dite_eq_right he]
    rw [P.next_source] at ih
    exact (P.step e).trans ih

end Chains
end Gap.Source
