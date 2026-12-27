import Poly.RelayTest

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

theorem quiet_iff (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k) :
    quiet (job d C r) w (name d C k) ↔
      ∀ v ∈ fiber k, X.Active k v → ∃ e ∈ X.outs k, X.a e = v := by
  obtain ⟨hc,hf⟩ := cell h k
  simp only [quiet,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · intro hh v hv ha
    have hs := ((tape h hw).safe_iff (v:=v) (lists_stays h hw hv)).mpr ha
    have ht := (hh v.val (mem_elems.mp (hf.symm ▸ hv))).resolve_right (by
      intro he
      exact Bool.noConfusion (hs.symm.trans he))
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ht
    obtain ⟨e,he,ha,_⟩ := (at_site (r:=r) h hw ho hv i).mp hi
    exact ⟨e,he,ha⟩
  intro hh u hu
  let v : Fin n := ⟨u,hc.2 _ hu⟩
  have hv : v ∈ fiber k := hf ▸ mem_elems.mpr hu
  by_cases ha : X.Active k v
  · obtain ⟨e,he,ha'⟩ := hh v hv ha
    exact .inl (List.ne_nil_of_mem ((at_site (r:=r) h hw ho hv _).mpr ⟨e,he,ha',rfl⟩))
  exact .inr (Bool.eq_false_iff.mpr (ha ∘ ((tape h hw).safe_iff (v:=v) (lists_stays h hw hv)).mp))

theorem targets_iff (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (hr : X.outs r = ∅) :
    name d C k ∈ targets (job d C r) w ↔
      Leaves d C w r k ∧ C.circlePart k ∧ Nonempty (X.Pivot k) := by
  simp only [targets,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,
    show (job d C r).1 = (graphInput G,d) from rfl,round_at h,count_out h hw (ho k),
    crosses_iff h hw ho,quiet_iff h hw (ho k)]
  constructor
  · rintro ⟨hl,⟨⟨⟨hc,he⟩,ht⟩,hq⟩⟩
    have hk : k ≠ r := by rintro rfl; simp [hr] at he
    obtain ⟨a,b,hne,hab⟩ := card_eq_two.mp he
    refine ⟨hl,⟨hc.2,hc.1⟩,⟨⟨a,b,hab,?_,ht,?_,?_⟩⟩⟩
    · intro ha
      have hh : X.Together k (X.a a) := ⟨he,by simp [hab,ha]⟩
      have hv := (mem_filter.mp (show a ∈ X.outs k by simp [hab])).2.1
      obtain ⟨u,hu⟩ := Contraction.onto C.packing r
      have hp := (Mandate.passed_over h hw ho hk hl).2 u hu ⟨hc.2,hc.1⟩
      simp [Physical.charge,Mandate.hold_same (ho k) hv hh ht,he] at hp
      omega
    · intro v hv
      exact (X.inner_card k v hv).trans (hc.2 v hv)
    intro v hv h₁ h₂ ha
    obtain ⟨e,he',ha'⟩ := hq v hv ha
    rw [hab,mem_insert,mem_singleton] at he'
    rcases he' with rfl|rfl
    · exact h₁ ha'.symm
    exact h₂ ha'.symm
  rintro ⟨hl,hc,⟨l⟩⟩
  refine ⟨hl,⟨⟨⟨⟨hc.2,hc.1⟩,l.size⟩,l.through⟩,?_⟩⟩
  intro v hv ha
  by_cases he : v = X.a l.e
  · exact ⟨_,l.first,he.symm⟩
  exact ⟨_,l.last,(by_contra fun hd => l.inactive v hv he hd ha).symm⟩

end Poly.Layout.Physical.Remote
