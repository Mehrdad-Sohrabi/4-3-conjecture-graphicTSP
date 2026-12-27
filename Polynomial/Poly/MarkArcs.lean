import Poly.MarkUsed

/-! # A complete representation of all directed arcs in the expanded network -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}
    {a : Rows} {d : T.KeptV D}
variable {h : Carved I vs A G w T D} {H : (T.pieces D G site).Centers h.trunk.regrade}
    {C : Coupon h H d} {l : Slate}

open Finset
noncomputable section

variable {exit : T.Group D G → T.KeptV D} {root : T.Group D G → T.PiecePoint D G site}
    {F : Woods root}

abbrev Place (C : Coupon h H d) (F : Woods root) :=
  T.KeptV D ⊕ F.Vertex (pin C)

abbrev Arc (C : Coupon h H d) (F : Woods root) :=
  (h.trunk.regrade.Branch ⊕ C.RealLink (Pieces.real C)) ⊕ F.Label (pin C)

abbrev pos (C : Coupon h H d) (F : Woods root) : Place C F → V :=
  Sum.elim Subtype.val (fun z => z.val.snd.val)

abbrev src (C : Coupon h H d) (F : Woods root) : Arc C F → Place C F :=
  Expansion.expand (Choice.coreTail h.trunk.regrade C (Pieces.real C))
    (F.source (pin C) (C.fromVirtual (Pieces.real C)))

abbrev dst (C : Coupon h H d) (F : Woods root) (exit : T.Group D G → T.KeptV D) :
    Arc C F → Place C F :=
  Expansion.expand (Choice.coreHead h.trunk.regrade C (Pieces.real C)) (F.target (pin C) exit)

def encoded (C : Coupon h H d) (F : Woods root) (exit : T.Group D G → T.KeptV D)
    (e : Arc C F) := (I (pos C F (src C F e)),I (pos C F (dst C F exit e)))

theorem escape_eq (hr : ExitRead I (A,vs,w,l) T D G site exit root)
    (hf : Shows I (A,vs,w,l) F)
    (z : F.Vertex (pin C)) :
    (codeAt I z.val,escape (A,vs,w,l) (codeAt I z.val)) =
      encoded C F exit (.inr (.inl z)) := by
  refine Prod.ext rfl ?_
  change escape (A,vs,w,l) (codeAt I z.val) =
    I (pos C F (F.target (pin C) exit (.inl z)))
  rw [escape,hr.matches z.val]
  dsimp only [Expansion.Forest.target,Sum.elim_inl]
  by_cases he : z.val = root z.val.fst
  · rw [dite_eq_left he,ite_eq_left (beq_iff_eq.mpr (congrArg (codeAt I) he))]
    rfl
  rw [dite_eq_right he,ite_eq_right (mt beq_iff_eq.mp ((codeAt_inj h.graph.inj).ne he))]
  exact (hf z.val).1.symm

theorem Elected.internal (he : Elected h H C l) (hc : CentersOK h H)
    (hr : ExitRead I (A,vs,w,l) T D G site exit root)
    (hf : Shows I (A,vs,w,l) F) (bound : ∀ v, I v < A.length)
    (q : Pair) :
    q ∈ internals (A,vs,w,l) ↔
      ∃ z : F.Vertex (pin C), encoded C F exit (.inr (.inl z)) = q := by
  constructor
  · intro hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    obtain ⟨ha,hu⟩ := List.mem_filter.mp hi
    obtain ⟨z,rfl⟩ := (remote_names (site:=site) h i).mp ha
    let v : F.Vertex (pin C) := ⟨z,(he.retains hc hf bound z).mp hu⟩
    exact ⟨v,(escape_eq hr hf v).symm⟩
  rintro ⟨z,rfl⟩
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨(remote_names h _).mpr ⟨z.val,rfl⟩,(he.retains hc hf bound _).mpr z.property⟩,escape_eq hr hf z⟩

theorem Elected.all_arcs (he : Elected h H C l) (hc : CentersOK h H)
    (hr : ExitRead I (A,vs,w,l) T D G site exit root)
    (hf : Shows I (A,vs,w,l) F) (bound : ∀ v, I v < A.length)
    (q : Pair) :
    q ∈ expand (A,vs,w,l) ↔ ∃ e : Arc C F, encoded C F exit e = q := by
  rw [expand,List.mem_append,he.core_mem,List.mem_append,he.internal hc hr hf bound,he.inward hc]
  constructor
  · rintro (⟨e,rfl⟩|⟨z,rfl⟩|⟨f,rfl⟩)
    · exact ⟨.inl e,rfl⟩
    · exact ⟨.inr (.inl z),rfl⟩
    exact ⟨.inr (.inr f),rfl⟩
  rintro ⟨(e|z|f),rfl⟩
  · exact .inl ⟨e,rfl⟩
  · exact .inr (.inl ⟨z,rfl⟩)
  exact .inr (.inr ⟨f,rfl⟩)

end
end Poly.Layout.Mark
