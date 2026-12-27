import Gap.AdaptiveScheme

/-! # Unsuppressing no paths: the kernel minus its dummy edge -/
namespace Poly.Kernel.Direct
open Finset GraphicTSP Gap.Adaptive Gap.Adaptive.Network Gap.Labelled
open scoped Classical
noncomputable section
variable {J : MGraph}
abbrev V (J : MGraph) := ↥J.verts.toFinset
abbrev E (b : J.Edge) := {e : J.Edge // e ≠ b}
def left (w : J.WF) (b : J.Edge) : V J := ⟨_,List.mem_toFinset.mpr (w.fst_mem b)⟩
def right (w : J.WF) (b : J.Edge) : V J := ⟨_,List.mem_toFinset.mpr (w.snd_mem b)⟩
def a (w : J.WF) (b : J.Edge) (e : E b) := left w e.val
def d (w : J.WF) (b : J.Edge) (e : E b) := right w e.val

lemma incidence (w : J.WF) (b : J.Edge) (e : E b) (v : V J) :
    e ∈ inc (a w b) (d w b) v ↔ J.Incident e.val v.val := by
  simp [inc,a,d,left,right,MGraph.Incident,Subtype.ext_iff]

def net (w : J.WF) (b : J.Edge) :
    Network (⊤ : SimpleGraph (V J)) J (fun e => e ≠ b) (fun e : E b => e.val) where
  a := a w b
  d := d w b
  adj e := fun he => w.fst_ne_snd e.val (congrArg Subtype.val he)
  base v := some v.val
  unique u v _ h₁ h₂ := Subtype.ext (Option.some.inj (h₁.trans h₂.symm))
  full f _ i hi := ⟨⟨i,List.mem_toFinset.mpr (by
    rcases hi with rfl | rfl
    · exact w.fst_mem _
    · exact w.snd_mem _)⟩,rfl⟩
  nodes v i hi := by
    obtain rfl := Option.some.inj hi
    refine ⟨List.mem_toFinset.mp v.property,?_,?_,?_⟩
    · exact fun e he => ⟨e.property,(incidence w b e v).mp he⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    · exact fun f hf => ⟨⟨f,hf.1⟩,(incidence w b _ _).mpr hf.2,rfl⟩
  runs e := e.property
  first _ _ h := Option.some.inj h
  last _ _ h := Option.some.inj h
  inner _ h := by contradiction
  pos _ := 0
  increasing _ h := by contradiction

theorem finish (h : Primitive J) (b : J.Edge) :
    Ends (net h.wf b) (right h.wf b) (J.ends b).1 (J.ends b).2 where
  sink := rfl
  omitted e hn := by
    obtain rfl := not_ne_iff.mp hn
    exact .inl rfl
  start v hv := by
    obtain he : v.val = (J.ends b).1 := Option.some.inj hv
    have hn := ((net h.wf b).nodes v _ hv).2
    rw [same_size hn]
    let s := univ.filter (fun e => J.Incident e (J.ends b).1)
    have hs : s.card = 3 := h.cubic _ (h.wf.fst_mem b)
    have hb : b ∈ s := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
    have heq : univ.filter (fun e => e ≠ b ∧ J.Incident e (J.ends b).1) = s.erase b := by
      ext; simp [s]
    rw [heq,card_erase_of_mem hb,hs]

end
end Poly.Kernel.Direct
