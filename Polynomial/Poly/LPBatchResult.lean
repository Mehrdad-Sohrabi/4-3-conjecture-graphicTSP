import Poly.LPBatch

/-! Read the selected thresholds as rational entries of the half-integral point. -/
namespace Poly.Face.Adaptive
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity Gap
variable {V : Type}

def tags (f : Check) (input : Input) : List ℕ := (run f input).map Prod.fst

theorem tags_time {f : Check} (hf : ComputableInPolyTime f feasibilityInput encBool) :
    ComputableInPolyTime (tags f) EI (encList encUnary) := by
  unfold tags
  exact mapWithInput (run_time hf) ((snd EI ET).fst')

theorem program_keys (t : Test V) (M : ℕ) (gs : List (Goal V)) (rows : Rows V) :
    ((program M gs rows).eval t).map Prod.fst = gs.reverse ++ rows.map Prod.fst := by
  induction gs generalizing rows with
  | nil => rfl
  | cons g gs ih =>
    rw [program,scan_hit,ih]
    simp

variable [DecidableEq V]

def recover (D : List (V × V)) (answers : List ℕ) : V → V → ℚ :=
  decode ((stages D).reverse.zip answers)

theorem recover_tags (f : Check) (a : Index V) (c : Mask V) (D : List (V × V)) :
    recover D (tags f (encode a c D)) = select a.size D (f ∘ system a c) := by
  let rs := (plan a.size D).eval (f ∘ system a c)
  have ht : tags f (encode a c D) = rs.map Prod.snd := by
    rw [tags,run_plan,List.map_map]
    rfl
  have hk : rs.map Prod.fst = (stages D).reverse := by
    simpa [rs,plan] using program_keys (f ∘ system a c) (limit a.size D) (stages D) []
  rw [recover,ht,← hk]
  have hz : (rs.map Prod.fst).zip (rs.map Prod.snd) = rs := by
    generalize rs = l
    induction l <;> simp_all only [List.map_nil,List.zip_nil_left,List.map_cons,
      List.zip_cons_cons,Prod.mk.eta]
  rw [hz]
  rfl

variable [Fintype V] {x : Mat V} {G : SimpleGraph V} {c : Mask V} {D : List (V × V)}

theorem tags_correct {f : Check} (hf : Sound f) (a : Index V)
    (hn : 4 ≤ Fintype.card V) (hx : Feasible G x) (hc : Capped x)
    (hd : Covers D x) (hmask : Describes c x) :
    let z := realify (recover D (tags f (encode a c D)))
    HalfOptimal x z ∧ penalty z ≤ 2 * (cost x - Fintype.card V) := by
  rw [recover_tags,a.size_eq]
  exact selected_half hn hx hc hd (answers a c f hf (by omega) hmask)

end Poly.Face.Adaptive
