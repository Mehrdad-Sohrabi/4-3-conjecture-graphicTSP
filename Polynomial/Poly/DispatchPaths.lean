import Poly.DispatchRead

/-! # The two decoded sequences agree with the two arms of the ear -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP Finset Gap.Ear
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {hint : Pair} {q : ↥(partSet d C t)}
    {side : Edge C.packing G → Bool}
    {A : Course C.exterior (partSet d C s) (partSet d C t) side q}
    {w : Plain.Output}

noncomputable abbrev printed (hint : Pair) (A : Course C.exterior (partSet d C s) (partSet d C t) side q)
    (i : A.Index) := edgeCode hint d C s t (some (A.net.label i))

theorem read_both (h : Recorded d C)
    (hw : Plain.Runs (edgeCode hint d C s t) A.net (w.2.1,w.2.2.1)) :
    pathNames w.2.1 = A.p.map (token d C t) ∧
    pathNames w.2.2.1 = A.r.map (token d C t) := by
  let P := token d C t
  let y := some (some q)
  let S := Ear.source y A.p A.r
  let H := Ear.target y A.p A.r
  have hf (i : A.Index) : segment (printed hint A i).2 (P (S i)) (P (H i)) := by
    have he := segment_of (hint:=hint) h (s:=s) (t:=t) (A.net.label i)
    change segment _ (tag d C t (A.start i)) (tag d C t (A.stop i))
    rcases A.net.joins i with ⟨ha,hb⟩|⟨ha,hb⟩
    · change _ = A.start i at ha
      change _ = A.stop i at hb
      rw [← ha,← hb]
      exact he
    change _ = A.stop i at ha
    change _ = A.start i at hb
    rw [← ha,← hb]
    exact he.symm
  have hp (i : A.Index) : P (S i) ≠ 0 :=
    fun e => A.start_ne i (tag_inj h t (a₁:=A.start i) (a₂:=none) e)
  have hd (i : A.Index) : Ear.level (some q) A.p A.r (A.stop i) <
      Ear.level (some q) A.p A.r (A.start i) := A.net.down i
  have he (i : A.Index) : P (S i) ≠ P (H i) := by
    intro e
    have hi : A.start i = A.stop i := tag_inj h t e
    exact (hd i).ne (congrArg _ hi.symm)
  have hn (i j : A.Index) (e : H i = S j) : P (S i) ≠ P (H j) := by
    have hj : A.stop i = A.start j := congrArg (Ear.project none) e
    have hh := hd j
    rw [← hj] at hh
    intro ee
    have hi : A.start i = A.stop j := tag_inj h t ee
    exact (hh.trans (hd i)).ne (congrArg _ hi.symm)
  constructor
  · refine read_path y P (fun i => printed hint A (.inl i)) _ ?_
      (fun i => hf (.inl i)) (fun i => hp (.inl i)) (fun i => he (.inl i))
      (fun i j => hn (.inl i) (.inl j)) ?_
    · have hh := hw.1; rw [List.map_ofFn] at hh; exact hh
    rw [point_last y A.turn.left]
    rfl
  refine read_path y P (fun i => printed hint A (.inr i)) _ ?_
    (fun i => hf (.inr i)) (fun i => hp (.inr i)) (fun i => he (.inr i))
    (fun i j => hn (.inr i) (.inr j)) ?_
  · have hh := hw.2; rw [List.map_ofFn] at hh; exact hh
  rw [point_last y A.turn.right]
  rfl

end Poly.Layout.Dispatch
