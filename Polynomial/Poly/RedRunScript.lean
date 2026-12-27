import Poly.RedRunGates

/-! # Keeping all original requests outside the inactive terminals -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


def redScript (j : Job) (w : Solution) : Script :=
  let s := armScript j w
  ((s.1.1,distribute j.1.2 (redNames j w) (gates (j.1,w)) s.1.2),s.2)

theorem redScript_time :
    ComputableInPolyTime (fun a : Job × Solution => redScript a.1 a.2) EWJob encScript := by
  have hp := (fst EJob ESol).fst'
  have hg := gates_time.comp (hp.prod (snd EJob ESol))
  exact (armScript_time.fst'.fst'.prod
    (distribute_time hp.snd' redNames_time hg armScript_time.fst'.snd')).prod armScript_time.snd'

theorem red_reassigned (h : Recorded d C) (hw : Written d C X w)
    (hq : Outer.Requests (encoding h hw) (recipe (job d C r) w).1.2 P)
    (hb : Bundle P X.a X.b) :
    ∃ Q, Outer.Requests (encoding h hw) (redScript (job d C r) w).1.2 Q ∧ Bundle Q X.a X.b ∧
      (∀ k, (Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) →
        ((C.circlePart k ∨ activeVertices X k ≠ ∅) ∧ ∀ v ∈ fiber k, Q v = X.requestAt k v) ∨
        (Leaves d C w r k ∧ ¬C.circlePart k ∧ activeVertices X k = ∅ ∧ GateAt X Q k)) ∧
      (∀ k, ¬(Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) → ∀ v ∈ fiber k, Q v = P v) := by
  obtain ⟨R,hr,hb',hi,hd⟩ := arm_reassigned h hw hq hb
  obtain ⟨T,ht,hb'',hs⟩ := gates_spec h hw
  refine ⟨_,divide h hw ht hr (redNames (job d C r) w),?_,?_,?_⟩
  · intro v
    rw [splitReq]
    split
    · exact hb'' v
    exact hb' v
  · intro k hk
    by_cases hh : name d C k ∈ redNames (job d C r) w
    · obtain ⟨hl,hc,hz⟩ := (redNames_iff h hw).mp hh
      refine .inr ⟨hl,hc,hz,?_⟩
      intro v hv
      rw [split_at h hv,ite_eq_left hh]
      exact hs v
    refine .inl ⟨?_,?_⟩
    · by_contra! h'
      apply hh
      refine (redNames_iff h hw).mpr ⟨hk.resolve_right ?_,h'.1,h'.2⟩
      intro hn
      obtain ⟨hv,he⟩ := List.mem_filter.mp hn
      have hh : name d C k ∈ roundMembers d := hv
      exact h'.1 ((and_comm.mp ((round_at h k).mp hh)))
    intro v hv
    rw [split_at h hv,ite_eq_right hh,hi k hk v hv]
  intro k hk v hv
  have hh : name d C k ∉ redNames (job d C r) w :=
    fun he => hk (.inl ((redNames_iff h hw).mp he).1)
  rw [split_at h hv,ite_eq_right hh,hd k hk v hv]

end Poly.Layout.Physical
