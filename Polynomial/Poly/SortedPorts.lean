import Poly.SortedTape

/-! # Simultaneously requesting all available two-exit gates -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Gap.Missing Gap.Labelled
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def drops (H : MGraph) (w : List ℕ) (v : ℕ) :=
  (Outer.indices H).filter fun i => Mandate.touches H v i && decide (w.getD (Mandate.away H v i) 0 < w.getD v 0)

def ramps (H : MGraph) (w : List ℕ) := (List.range H.verts.length).map (drops H w)

def gates : Book := fun a =>
  let H := graph a.1 a.2.1
  Mandate.requests H (ramps H (physicalRanks a.1.2 a.2))

variable {α : Type} {e : α ↪ List Bool} {M : α → MGraph} {W : α → List ℕ}

theorem ramps_time (hm : ComputableInPolyTime M e encMGraph)
    (hw : ComputableInPolyTime W e EL) :
    ComputableInPolyTime (fun u => ramps (M u) (W u)) e ER := by
  unfold ramps drops Outer.indices ER EL
  fun_prop

theorem gates_time : ComputableInPolyTime gates EBookInput Outer.encTable := by
  have hp := fst EI ESol
  have hw := snd EI ESol
  have hg := graph_time.comp (hp.prod hw.fst')
  exact Mandate.requests_time hg (ramps_time hg (ranks_time hp.snd' hw))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Trim.Record} {w : Solution} {r : C.Piece}

noncomputable def exitsAt (X : Wiring C.packing G) (v : Fin n) :=
  univ.filter fun e => X.a e = v ∧ X.level (X.b e) < X.level v

theorem lists_drops (h : Recorded d C) (hw : Written d C X w) (v : Fin n) :
    (tape h hw).Lists
      (row (ramps (graph (graphInput G,d) w.1) (physicalRanks d w)) v.val) (exitsAt X v) := by
  let D := tape h hw
  have he : (graph (graphInput G,d) w.1).verts.length = n := by rw [D.verts];simp
  rw [ramps,he,row_range]
  intro i
  simp only [drops,List.mem_filter,D.positions,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e,rfl⟩,ht,hl⟩
    obtain ⟨j,hj,hc⟩ := D.at_site ht
    rw [hj,ranks_eq h hw,ranks_eq h hw] at hl
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rcases hc with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨ha,hb.symm ▸ hl⟩
    exact ((weak X e).not_gt (by rw [ha,hb];exact hl)).elim
  rintro ⟨e,he,rfl⟩
  obtain ⟨ha,hb⟩ := (mem_filter.mp he).2
  obtain ⟨ht,he'⟩ := (D.contact (v:=v) (e:=e) (i:=X.b e)).mpr (.inl ⟨ha,rfl⟩)
  exact ⟨⟨e,rfl⟩,ht,by rw [he',ranks_eq h hw,ranks_eq h hw];exact hb⟩

theorem gates_spec (h : Recorded d C) (hw : Written d C X w) :
    ∃ P, Outer.Requests (encoding h hw) (gates ((graphInput G,d),w)) P ∧
      Bundle P X.a X.b ∧ ∀ v, Mandate.Best X.a X.b v (exitsAt X v) (P v) := by
  obtain ⟨P,hP,hs⟩ := (tape h hw).registers (lists_drops h hw)
  refine ⟨P,⟨fun v => hP v⟩,?_,hs⟩
  intro v hv
  obtain ⟨_,ht,he⟩ := (hs v).sound hv
  exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,.inl (mem_filter.mp (ht hi)).2.1⟩,he⟩

end Poly.Layout.Physical
