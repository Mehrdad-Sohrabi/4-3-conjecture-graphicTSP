import Gap.Links

/-! # Minimal covering links in one pass
Rows list eligible input edge IDs. Multiplicities in a row have no
semantic role. Deleting an ID always deletes all of its occurrences.
-/
namespace Poly.Prune
open Finset

abbrev Rows := List (List ℕ)

def hits (rs : Rows) (s : List ℕ) : Bool :=
  rs.all fun r => r.any fun a => s.contains a

def step (rs : Rows) (s : List ℕ) (e : ℕ) : List ℕ :=
  let rest := s.filter (fun a => a != e)
  if hits rs rest then rest else s

def prune (x : Rows × List ℕ) := x.2.foldl (step x.1) x.2

def Meets (rs : Rows) (s : Finset ℕ) : Prop :=
  ∀ r ∈ rs, ∃ e ∈ r, e ∈ s

theorem hits_iff (rs : Rows) (s : List ℕ) : hits rs s = true ↔ Meets rs s.toFinset := by
  simp [hits,Meets]

theorem mono {rs : Rows} {s t : Finset ℕ} (h : Meets rs s) (h' : s ⊆ t) :
    Meets rs t := by
  intro r hr
  obtain ⟨e,he,ha⟩ := h r hr
  exact ⟨e,he,h' ha⟩

theorem shrink (rs : Rows) (s : List ℕ) (e : ℕ) : (step rs s e).Sublist s := by
  unfold step
  dsimp
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem erase_eq (s : List ℕ) (e : ℕ) :
    (s.filter fun a => a != e).toFinset = s.toFinset.erase e := by
  ext a
  simp [and_comm]

theorem one (rs : Rows) (s : List ℕ) (e : ℕ) (h : Meets rs s.toFinset) :
    Meets rs (step rs s e).toFinset ∧
    (e ∈ step rs s e → ¬ Meets rs ((step rs s e).toFinset.erase e)) := by
  simp only [step]
  split <;> simp only [hits_iff,erase_eq] at *
  · exact ⟨by assumption, fun h => by simp at h⟩
  · exact ⟨h,fun _ => by assumption⟩

theorem sweep (rs : Rows) (xs s : List ℕ) (h : Meets rs s.toFinset) :
    let z := xs.foldl (step rs) s
    z.Sublist s ∧ Meets rs z.toFinset ∧
    ∀ e ∈ xs, e ∈ z → ¬ Meets rs (z.toFinset.erase e) := by
  induction xs generalizing s with
  | nil => exact ⟨List.Sublist.refl _,h,fun _ h => by cases h⟩
  | cons e es ih =>
    obtain ⟨hp,hn⟩ := one rs s e h
    obtain ⟨hs,ha,hb⟩ := ih _ hp
    refine ⟨hs.trans (shrink rs s e), ha, ?_⟩
    intro a hmem hz
    rcases List.mem_cons.mp hmem with rfl|hmem
    · intro bad
      apply hn (hs.subset hz)
      apply mono bad
      intro j hj
      have hj' := mem_erase.mp hj
      exact mem_erase.mpr ⟨hj'.1,List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp hj'.2))⟩
    exact hb a hmem hz

theorem minimal (rs : Rows) (xs : List ℕ) (h : Meets rs xs.toFinset) :
    let s := (prune (rs,xs)).toFinset
    Meets rs s ∧ ∀ t ⊆ s, Meets rs t → t = s := by
  obtain ⟨hs,ha,hb⟩ := sweep rs xs xs h
  refine ⟨ha,?_⟩
  intro t ht hm
  apply Subset.antisymm ht
  intro e he
  by_contra hne
  have hz := List.mem_toFinset.mp he
  apply hb e (hs.subset hz) hz
  apply mono hm
  intro a h
  exact mem_erase.mpr ⟨fun heq => hne (heq ▸ h),ht h⟩

theorem private_row (rs : Rows) (xs : List ℕ) (h : Meets rs xs.toFinset) (e : ℕ)
    (he : e ∈ prune (rs,xs)) :
    ∃ r ∈ rs, e ∈ r ∧ ∀ j ∈ prune (rs,xs), j ∈ r → j = e := by
  obtain ⟨hs,ha,hb⟩ := sweep rs xs xs h
  have hn := hb e (hs.subset he) he
  unfold Meets at hn
  push Not at hn
  obtain ⟨r,hr,hn⟩ := hn
  have uniq : ∀ j ∈ prune (rs,xs), j ∈ r → j = e :=
    fun j hj h => Classical.byContradiction fun hne => hn j h (mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hj⟩)
  obtain ⟨j,hj,hk⟩ := ha r hr
  exact ⟨r,hr,uniq j (List.mem_toFinset.mp hk) hj ▸ hj,uniq⟩


open Gap.Links
variable {V R : Type} {T : Tests V ℕ R} {L : Ends V ℕ}

/-- Incidence data may list any number of endpoints per requirement.
The hypotheses say exactly which labels a row represents. -/
structure Represents (rs : Rows) (T : Tests V ℕ R) (L : Ends V ℕ) : Prop where
  complete : ∀ r, ∃ row ∈ rs, ∀ e, e ∈ row ↔ T.covers L r e
  sound : ∀ row ∈ rs, ∃ r, ∀ e, e ∈ row ↔ T.covers L r e

theorem Represents.iff_meets {rs : Rows} (hr : Represents rs T L) (s : Finset ℕ) :
    Meets rs s ↔ T.meets L s := by
  constructor
  · intro h r
    obtain ⟨row,hw,hh⟩ := hr.complete r
    obtain ⟨e,he,hs⟩ := h row hw
    exact ⟨e,hs,(hh e).mp he⟩
  intro h row hw
  obtain ⟨r,hh⟩ := hr.sound row hw
  obtain ⟨e,he,hc⟩ := h r
  exact ⟨e,(hh e).mpr hc,he⟩

/-- The actual computed IDs realize the minimal-family condition
used by the orientation argument in the gap proof. -/
theorem realizes {rs : Rows} (xs : List ℕ) (hr : Represents rs T L)
    (hs : T.meets L xs.toFinset) :
    ∃ c : Choice T L, c.chosen = (prune (rs,xs)).toFinset := by
  let S := (prune (rs,xs)).toFinset
  have h := (hr.iff_meets _).mpr hs
  obtain ⟨hgood,hmin⟩ := minimal rs xs h
  have hp (e : ↥S) : ∃ r, T.covers L r e.val ∧ ∀ f : ↥S, T.covers L r f.val → f = e := by
    obtain ⟨row,hw,he,hu⟩ := private_row rs xs h _ (List.mem_toFinset.mp e.property)
    obtain ⟨r,hf⟩ := hr.sound row hw
    exact ⟨r,(hf _).mp he,fun f hh =>
      Subtype.ext (hu f.val (List.mem_toFinset.mp f.property) ((hf _).mpr hh))⟩
  choose test hc hu using hp
  unfold Tests.covers at hc
  choose tail head hj hi ho using hc
  exact ⟨⟨S,(hr.iff_meets _).mp hgood,
    fun W hw hm => hmin W hw ((hr.iff_meets _).mpr hm),test,tail,head,hj,hi,ho,hu⟩,rfl⟩

end Poly.Prune
