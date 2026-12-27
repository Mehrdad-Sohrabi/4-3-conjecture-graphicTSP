import Poly.RemoteRunFlag

/-! # The graph on internal labels punctured at the two pivot sites -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Poly.Kernel Gap.Labelled Gap.Circle.Stem
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

variable {ho : Downward X} {hL : Oriented h hw r S L} {p : Coupling.Law (List Bool)}
    {Q : Rows} {l : X.Pivot k}


def line (H : MGraph) (d : Record) (k a b : ℕ) :=
  (Outer.indices H).map fun i =>
    (row (fibers d) k).flatMap fun v =>
      if v != a && v != b && (stays H d v).contains i then stays H d v else []

def side (H : MGraph) (d : Record) (k a b i : ℕ) :=
  (component (line H d k a b) (Outer.indices H) ((stays H d a).headD 0)).contains i

section
variable {α : Type} {e : α ↪ List Bool}
    {D : α → Record} {t a b i : α → ℕ} {H : α → MGraph}
@[fun_prop] theorem line_time (hh : ComputableInPolyTime H e encMGraph)
    (hd : ComputableInPolyTime D e ERecord) (ht : ComputableInPolyTime t e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun z => line (H z) (D z) (t z) (a z) (b z)) e ER := by
  unfold line Outer.indices ER EL
  fun_prop

@[fun_prop] theorem side_time (hh : ComputableInPolyTime H e encMGraph)
    (hd : ComputableInPolyTime D e ERecord) (ht : ComputableInPolyTime t e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => side (H z) (D z) (t z) (a z) (b z) (i z)) e encBool := by
  unfold side Outer.indices
  fun_prop
end

theorem linked (h : Recorded d C) (hw : Written d C X w) (a b : Fin n)
    (e f : X.Wire) :
    (tape h hw).pos f ∈ row (line (graph (graphInput G,d) w.1) d
      (name d C k) a.val b.val) ((tape h hw).pos e) ↔
    ∃ v ∈ fiber k, v ≠ a ∧ v ≠ b ∧ e ∈ X.insideAt k v ∧ f ∈ X.insideAt k v := by
  let D := tape h hw
  let H := graph (graphInput G,d) w.1
  rw [line,Outer.indices,Mandate.Tape.pos,row_range,List.mem_flatMap]
  obtain ⟨hc,hf⟩ := cell h k
  have he (v : Fin n) (hv : v ∈ fiber k) (i : X.Wire) :
      D.pos i ∈ stays H d v.val ↔ i ∈ X.insideAt k v :=
    D.member (lists_stays h hw hv)
  constructor
  · rintro ⟨i,hi,hj⟩
    let v : Fin n := ⟨i,hc.2 _ hi⟩
    have hv : v ∈ fiber k := hf ▸ mem_elems.mpr hi
    split at hj
    · rename_i hm
      simp only [Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at hm
      exact ⟨v,hv,fun h => hm.1.1 (congrArg Fin.val h),fun h => hm.1.2 (congrArg Fin.val h),
        (he v hv e).mp hm.2,(he v hv f).mp hj⟩
    contradiction
  rintro ⟨v,hv,ha,hb,h₁,h₂⟩
  refine ⟨v.val,mem_elems.mp (hf.symm ▸ hv),?_⟩
  simp only [Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem]
  split
  · exact (he v hv f).mpr h₂
  rename_i hn
  exact (hn ⟨⟨Fin.val_injective.ne ha,Fin.val_injective.ne hb⟩,(he v hv e).mpr h₁⟩).elim

end Poly.Layout.Physical.Remote
