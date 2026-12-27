import Poly.LPRaw
namespace Poly.Face.Raw
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime GraphicTSP.PolyTime Cslib.Complexity
open Controller Adaptive
variable {A : Type} {e : A ↪ List Bool}

@[fun_prop] theorem E_time {i j u v : A → ℕ}
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hu : ComputableInPolyTime u e encUnary) (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => E (i x) (j x) (u x) (v x)) e encIntBin := by
  unfold E
  polytime

@[fun_prop] theorem F_time {t i j w u v : A → ℕ}
    (ht : ComputableInPolyTime t e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hw : ComputableInPolyTime w e encUnary)
    (hu : ComputableInPolyTime u e encUnary) (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun x => F (t x) (i x) (j x) (w x) (u x) (v x)) e encIntBin := by
  unfold F
  polytime

@[fun_prop] theorem row_time {n : A → ℕ} {f : A → ℕ → ℕ → ℤ} {g : A → ℕ → ℤ} {b : A → ℤ}
    (hn : ComputableInPolyTime n e encUnary)
    (hf : ComputableInPolyTime (fun x : (A × ℕ) × ℕ => f x.1.1 x.1.2 x.2)
      (encPair (encPair e encUnary) encUnary) encIntBin)
    (hg : ComputableInPolyTime (fun x : A × ℕ => g x.1 x.2)
      (encPair e encUnary) encIntBin)
    (hb : ComputableInPolyTime b e encIntBin) :
    ComputableInPolyTime (fun x => row (n x) (f x) (g x) (b x)) e encLinearInequality := by
  have h : ComputableInPolyTime (fun x => pairs (n x) (f x)) e (encList encIntBin) := by
    unfold pairs
    apply many_time hn
    apply each_time _ hf
    fun_prop
  have h' := each_time hn hg
  have hm : ComputableInPolyTime (fun p : List ℤ × ℤ => LinearInequality.mk p.1 p.2)
      (encPair (encList encIntBin) encIntBin) encLinearInequality := by fun_prop
  exact hm.comp ((listAppend' h h').prod hb)

@[fun_prop] theorem flow_time {n : A → ℕ} {f : A → ℕ → ℕ → ℤ}
    {g : A → ℕ → ℕ → ℕ → ℤ} {b : A → ℤ}
    (hn : ComputableInPolyTime n e encUnary)
    (hf : ComputableInPolyTime (fun x : (A × ℕ) × ℕ => f x.1.1 x.1.2 x.2)
      (encPair (encPair e encUnary) encUnary) encIntBin)
    (hg : ComputableInPolyTime (fun x : ((A × ℕ) × ℕ) × ℕ => g x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair e encUnary) encUnary) encUnary) encIntBin)
    (hb : ComputableInPolyTime b e encIntBin) :
    ComputableInPolyTime (fun x => flow (n x) (f x) (g x) (b x)) e encLinearInequality := by
  have h : ComputableInPolyTime (fun x => pairs (n x) (f x)) e (encList encIntBin) := by
    unfold pairs
    apply many_time hn
    apply each_time _ hf
    fun_prop
  have h' : ComputableInPolyTime (fun x => triples (n x) (g x)) e (encList encIntBin) := by
    unfold triples pairs
    apply many_time hn
    apply many_time
    · fun_prop
    apply each_time _ hg
    fun_prop
  have hm : ComputableInPolyTime (fun p : List ℤ × ℤ => LinearInequality.mk p.1 p.2)
      (encPair (encList encIntBin) encIntBin) encLinearInequality := by fun_prop
  exact hm.comp ((listAppend' h h').prod hb)

set_option maxHeartbeats 800000 in
theorem init_time : ComputableInPolyTime initData encMGraph optimizationInput := by
  unfold initData optimizationInput feasibilityInput LPFeasibility.encSystem
    weightRows arcRows balance MGraph.card L adj triples pairs
  polytime

set_option maxHeartbeats 800000 in
theorem table_time : ComputableInPolyTime table encUnary (encList ER) := by
  unfold table ER EG edgeTemplates vertexTemplates triangle T contact ident empty
  fun_prop

set_option maxHeartbeats 800000 in
theorem options_time : ComputableInPolyTime options encUnary (encList EB) := by
  unfold options EB ES ET noUse takeEntry trials empty
  polytime

theorem make_time : ComputableInPolyTime make encMGraph EA := by
  have hn : ComputableInPolyTime MGraph.card encMGraph encUnary := by
    unfold MGraph.card; polytime
  have hp : ComputableInPolyTime (fun h : MGraph => h.card*h.card+h.card) encMGraph encUnary :=
    by polytime
  exact init_time.prod (hp.prod ((table_time.comp hn).prod (options_time.comp hn)))

end Poly.Face.Raw
