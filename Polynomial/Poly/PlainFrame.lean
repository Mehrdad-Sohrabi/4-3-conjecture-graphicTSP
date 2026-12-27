import Poly.PlainPin

namespace Poly.Plain
open Poly.Layout Poly.Pathway Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame} {hint : Layout.Pair}

theorem edge_inj (hint : Layout.Pair) (d : Record) (C : Cover G) (s t : List ℕ) :
    Function.Injective (Dispatch.edgeCode hint d C s t) := by
  rintro (_|a) (_|b) he
  · rfl
  · exact (code_ne b.val (congrArg Prod.fst he.symm)).elim
  · exact (code_ne a.val (congrArg Prod.fst he)).elim
  exact congrArg some (Subtype.ext (code_inj (congrArg Prod.fst he)))

theorem model (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f) :
    Model (Layout.point d C f.2.1) (Dispatch.edgeCode hint d C f.1 f.2.1)
      (Dispatch.split hint d C f.1 f.2.1) none (search f) := by
  refine ⟨⟨hf.rows,rfl,rfl,by simp [Dispatch.split,Layer.pair,Separation.split],
    hf.linked.noCut,hf.linked.connected⟩,edge_inj _ _ _ _ _,?_,Dispatch.endpoints h⟩
  intro z
  change z ∈ f.2.2.2.2.1 ↔ _
  rw [hf.active]
  exact Dispatch.network_mem h

noncomputable abbrev keyJob (hint : Layout.Pair) (d : Record) (C : Cover G) (f : Frame)
    (q : ↥(partSet d C f.2.1)) (a b : Layout.Edges d C f.1 f.2.1) :=
  job (Layout.point d C f.2.1) (Dispatch.edgeCode hint d C f.1 f.2.1) (some q) a b

noncomputable abbrev work (G : SimpleGraph (Fin n)) (d : Record) (f : Frame) : Work :=
  ((graphInput G,d),f)

abbrev Found (hint : Layout.Pair) (d : Record) (C : Cover G) (f : Frame)
    (q : ↥(partSet d C f.2.1)) (a b : Layout.Edges d C f.1 f.2.1) :=
  Candidate (search f) (Layout.point d C f.2.1) (Dispatch.edgeCode hint d C f.1 f.2.1) q a b

variable {q : ↥(partSet d C f.2.1)} {a b : Layout.Edges d C f.1 f.2.1} {j : Job}

theorem find_job (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (hj : j ∈ jobs (search f)) :
    ∃ q a b, j = keyJob hint d C f q a b ∧ Found hint d C f q a b := by
  have m := model h hf
  obtain ⟨(_|q),hn,a,b,rfl,ha,hb,hl⟩ := (jobs_iff m).mp hj
  · contradiction
  exact ⟨q,a,b,rfl,hj,ha,hb⟩

theorem course (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (hj : Found hint d C f q a b) :
    ∃ A : Course C.exterior (partSet d C f.1) (partSet d C f.2.1)
      (Dispatch.divide hint d G C f.1) q, A.a = a ∧ A.b = b ∧
        Runs (Dispatch.edgeCode hint d C f.1 f.2.1) A.net
        (traceBoth (search f) (keyJob hint d C f q a b)) := by
  have m := model h hf
  obtain ⟨_,_,_,_,_,_,_,hl⟩ := (jobs_iff m).mp hj.1
  obtain ⟨g,hg,_⟩ := hf.center
  obtain ⟨hn,u,v,ht,N,hN⟩ := tracing m (Option.some_ne_none q) hj.2.1 hj.2.2 hl
  exact ⟨⟨hg.sub,a,b,hn,u,v,ht,N⟩,rfl,rfl,hN⟩

end Poly.Plain
