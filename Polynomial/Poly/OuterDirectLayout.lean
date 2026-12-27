import Poly.OuterDirectMixed
import Poly.LayoutMembers

/-! # Computing switch tables from the canonical member names

Supply the list of names of the ordinary circuits to switch. All edge
indices and membership tests use the computed partition of the packing.
-/
namespace Poly.Outer.Direct
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Assembly Gap.Accounts Poly.Block.Matrix Poly.Layout Poly.Repair
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

abbrev Script := Outer.Input × List ℕ
abbrev encScript := encPair Outer.encInput (encList encUnary)

def internal (d : Trim.Record) (H : MGraph) (k e : ℕ) :=
  (leader d (H.endsN e).1 == k) && (leader d (H.endsN e).2 == k)

def group (d : Trim.Record) (H : MGraph) (U : List ℕ) (e : ℕ) :=
  let k := leader d (H.endsN e).1
  if U.contains k && internal d H k e then (indices H).filter (internal d H k) else []

def table (d : Trim.Record) (H : MGraph) (U : List ℕ) :=
  (indices H).map (group d H U)

def compile (d : Trim.Record) (s : Script) : Direct.Plan := (s.1,table d s.1.1 s.2)

def plans (f : Instance → List Script) : Instance → List Direct.Plan := fun p =>
  (f p).map (compile p.2)

theorem compile_time : ComputableInPolyTime (fun z : Trim.Record × Script => compile z.1 z.2)
    (encPair Trim.ERecord encScript) encPlan := by
  unfold compile encPlan encScript Outer.encInput encTable table group internal indices
  polytime

theorem plans_time {f : Instance → List Script}
    (hf : ComputableInPolyTime f encInstance (encList encScript)) :
    ComputableInPolyTime (plans f) encInstance (encList encPlan) :=
  mapWithInput (f:=fun p : Instance => compile p.2) hf
    (compile_time.comp ((fst encInstance encScript).snd'.prod (snd _ _)))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
    {d : Trim.Record} {H : MGraph} {z : Outer.Encoding X.a X.b H}

noncomputable def family (d : Trim.Record) (X : Wiring C.packing G) (U : List ℕ) (e : X.Wire) :=
  let k := C.owner (X.a e)
  if Layout.name d C k ∈ U ∧ C.owner (X.b e) = k then
    internals X.a X.b (fiber k) else ∅

theorem internal_iff (h : Trim.Recorded d C) (hz : ∀ i, z.name i = i.val)
    (k : C.Piece) (e : X.Wire) : internal d H (Layout.name d C k) (z.idx e).val ↔
    X.a e ∈ fiber k ∧ X.b e ∈ fiber k := by
  simp only [internal,H.endsN_eq (z.idx e).isLt,z.ends,hz,← name_owner h,Bool.and_eq_true,
    beq_iff_eq,(name_inj h).eq_iff,mem_fiber]
  rfl

theorem group_get (d : Trim.Record) (H : MGraph) (U : List ℕ) (e : H.Edge) :
    (table d H U).getD e.val [] = group d H U e.val := by
  simp [table,indices,List.getD_eq_getElem?_getD,e.isLt]

theorem table_descent (h : Trim.Recorded d C) (hz : ∀ i, z.name i = i.val) (U : List ℕ) :
    Descent z (table d H U) (family d X U) := by
  have hm (k : C.Piece) (j : ℕ) :
      j ∈ (indices H).filter (internal d H (Layout.name d C k)) ↔
      ∃ f ∈ internals X.a X.b (fiber k), (z.idx f).val = j := by
    simp only [List.mem_filter,indices,List.mem_range]
    constructor
    · rintro ⟨hj,hh⟩
      obtain ⟨f,hf⟩ := z.idx.surjective ⟨j,hj⟩
      have he : (z.idx f).val = j := congrArg Fin.val hf
      exact ⟨f,mem_filter.mpr ⟨mem_univ _,(internal_iff h hz k f).mp (he.symm ▸ hh)⟩,he⟩
    rintro ⟨f,hf,rfl⟩
    exact ⟨(z.idx f).isLt,(internal_iff h hz k f).mpr (mem_filter.mp hf).2⟩
  constructor
  · intro e
    rw [group_get]
    unfold group
    dsimp only
    split
    · exact List.nodup_range.filter _
    simp
  intro e j
  rw [group_get]
  simp only [group,H.endsN_eq (z.idx e).isLt,z.ends,hz,← name_owner h,family]
  have hk : internal d H (Layout.name d C (C.owner (X.a e))) (z.idx e).val = true ↔
      C.owner (X.b e) = C.owner (X.a e) := by
    rw [internal_iff h hz,mem_fiber,mem_fiber]
    exact and_iff_right rfl
  simp only [Bool.and_eq_true,List.contains_iff_mem,hk]
  split
  · exact hm _ _
  simp

end Poly.Outer.Direct
