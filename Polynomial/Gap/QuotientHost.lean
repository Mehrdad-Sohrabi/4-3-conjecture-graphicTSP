import Gap.QuotientCore

/-!
# Host edges of the contraction

Loop deletion keeps one label for each physical edge between distinct
members, including parallel edges. A cut after deleting a physical vertex
implies both the noncut property for singleton members and the two-site
property for branches incident to any larger member.
-/
noncomputable section
namespace Gap.Contraction
open Finset Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  {i j : V} {A : Member M}

abbrev Edge (M G : SimpleGraph V) := {p : V × V //
  G.Adj p.1 p.2 ∧ part M p.1 ≠ part M p.2 ∧ Fintype.equivFin V p.1 < Fintype.equivFin V p.2}

def left (e : Edge M G) := part M e.val.1
def right (e : Edge M G) := part M e.val.2

omit [DecidableEq V] in
lemma loopless (e : Edge M G) : left e ≠ right e := e.property.2.1

omit [DecidableEq V] in
lemma labelled (he : G.Adj i j) (hn : part M i ≠ part M j) :
    ∃ e : Edge M G, e.val = (i,j) ∨ e.val = (j,i) := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne he.ne) with h|h
  · exact ⟨⟨(i,j),he,hn,h⟩,.inl rfl⟩
  exact ⟨⟨(j,i),he.symm,hn.symm,h⟩,.inr rfl⟩

omit [DecidableEq V] in
theorem bridgeless (M : SimpleGraph V) (hg : Bridgeless G) :
    Labelled.noBridge (left (M:=M) (G:=G)) right := by
  intro S e he he'
  let T := univ.filter fun i => part M i ∈ S
  have mem (i : V) : i ∈ T ↔ part M i ∈ S := by simp [T]
  obtain ⟨i,hi,j,hj,hij,hne⟩ := hg T _ _ ((mem _).mpr he) (mt (mem _).mp he') e.property.1
  have his := (mem i).mp hi
  have hjs := mt (mem j).mpr hj
  obtain ⟨d,hd|hd⟩ := labelled hij (ne_of_mem_of_not_mem his hjs)
  · refine ⟨d,?_,?_⟩
    · intro h; subst d
      exact hne.elim (fun h => h (congrArg Prod.fst hd.symm)) (fun h => h (congrArg Prod.snd hd.symm))
    · simp [left,right,hd,his,hjs]
  · refine ⟨d,?_,?_⟩
    · intro h; subst d
      unfold left at he
      simp [hd,hjs] at he
    · simp [left,right,hd,his,hjs]

omit [DecidableEq V] in
lemma lift_cut (hg : TwoConnected G) (S : Set (Member M))
    (c : V) (hc : part M c ∉ S) (ha : ∃ a, a ∈ S)
    (hb : ∃ b, part M b ∉ S ∧ b ≠ c) :
    ∃ i j, G.Adj i j ∧ part M i ∈ S ∧ part M j ∉ S ∧ j ≠ c := by
  let T := univ.filter (fun i => part M i ∈ S)
  have mem (i : V) : i ∈ T ↔ part M i ∈ S := by simp [T]
  obtain ⟨a,ha⟩ := ha
  obtain ⟨v,rfl⟩ := onto M a
  obtain ⟨b,hb,hne⟩ := hb
  obtain ⟨i,hi,j,hj,hne,hij⟩ := hg c T (mt (mem _).mp hc)
    ⟨v,(mem _).mpr ha⟩ ⟨b,mt (mem _).mp hb,hne⟩
  exact ⟨i,j,hij,(mem _).mp hi,mt (mem _).mpr hj,hne⟩

def Noncut (G : SimpleGraph V) (r : V) :=
  ∀ S : Finset V, r ∉ S → S.Nonempty → (∃ b ∉ S, b ≠ r) →
    ∃ a ∈ S, ∃ b ∉ S, b ≠ r ∧ G.Adj a b

omit [DecidableEq V] in
theorem noncut (hg : TwoConnected G) (h : Plain A) : Noncut (graph M G) A := by
  obtain ⟨r,rfl⟩ := onto M A
  rintro S hr ⟨a,ha⟩ ⟨b,hb,hne⟩
  obtain ⟨v,rfl⟩ := onto M b
  obtain ⟨i,j,he,hi,hj,hjr⟩ := lift_cut hg (S : Set (Member M)) r hr
    ⟨a,ha⟩ ⟨v,hb,fun e => hne (congrArg (part M) e)⟩
  exact ⟨_,hi,_,hj,fun e => hjr (h _ _ e rfl),collapse M he (ne_of_mem_of_not_mem hi hj)⟩

omit [Fintype V] [DecidableEq V] in
lemma other_site (hn : ¬Plain A) (c : V) : ∃ b, part M b = A ∧ b ≠ c := by
  unfold Plain at hn
  push Not at hn
  obtain ⟨i,j,hi,hj,hne⟩ := hn
  by_cases h : i = c
  · exact ⟨j,hj,fun h' => hne (h.trans h'.symm)⟩
  exact ⟨i,hi,h⟩

omit [DecidableEq V] in
/-- The conclusion applies to each nonempty union of components outside
a contracted member, in particular to a single branch of the block tree. -/
theorem two_sites (hg : TwoConnected G) (h : ¬Plain A)
    (S : Set (Member M)) (hne : S.Nonempty) (ha : A ∉ S)
    (hc : ∀ a ∈ S, ∀ b, (graph M G).Adj a b → b ∉ S → b = A) :
    ∃ i j k l, G.Adj i j ∧ G.Adj k l ∧ part M i ∈ S ∧ part M k ∈ S ∧
      part M j = A ∧ part M l = A ∧ j ≠ l := by
  have step (c : V) (hpart : part M c = A) :
      ∃ i j, G.Adj i j ∧ part M i ∈ S ∧ part M j = A ∧ j ≠ c := by
    obtain ⟨b,hb,hbc⟩ := other_site h c
    obtain ⟨i,j,he,hi,hj,hjc⟩ := lift_cut hg S c (by rwa [hpart]) hne
      ⟨b,by rwa [hb],hbc⟩
    exact ⟨i,j,he,hi,hc _ hi _ (collapse M he (ne_of_mem_of_not_mem hi hj)) hj,hjc⟩
  obtain ⟨c,hc⟩ := onto M A
  obtain ⟨i,j,he,hi,hj,_⟩ := step c hc
  obtain ⟨k,l,hf,hk,hl,hne⟩ := step j hj
  exact ⟨i,j,k,l,he,hf,hi,hk,hj,hl,hne.symm⟩

end Gap.Contraction
