import Poly.UnlockLeafRead
import Poly.UnlockLeafTime
import Poly.UnlockStation

/-! # Strict physical terminal machine for a residual branch
The physical input carries no set identifying the branch, no corner set,
no promises about a preselected kernel and no supplied state rows. -/
namespace Poly.Unlock.Bud
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM
open Finset Gap Gap.Shore Gap.Slots Gap.Source Gap.Source.Leaf Gap.Blocks
open Poly.Unlock.Seam Poly.Block Poly.Trim
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {r a c x p q : V} {C Y : Finset V} {f : Fin n ≃ V} {A : Rows}
    {eff : V → Prop}

def Supplied (G : SimpleGraph V) (s t : V) :=
  ∀ {n : ℕ} (e : Fin n ≃ V) {B : Rows}, Codes B (G.comap e) →
    Table e G s t (Bud.solve (B,coords e s,coords e t))

theorem supplied (h : Serves G r a) : Supplied G r a := by
  intro n f A hA
  apply table_names f
  apply choose_spec hA
  exact ⟨_,List.mem_cons_self,table_good (h f hA)⟩

theorem source (hg : ConnectedOn G univ 2) (hd : Subcubic G)
    (h : Leaf G r c x Y) (ha : a ∉ Y) (hne : r ≠ a)
    (hp : Prepared (part G (insert r Y)) (port r Y) h.tip) :
    Supplied G r a := by
  intro n f A hA
  obtain ⟨d,hi,ho⟩ := found hA hg h
  obtain ⟨B,hb,ht⟩ := offers hA (nonseparable hg hd) hd h ha hne hp d hi ho
  apply table_names f
  apply choose_spec hA
  exact ⟨B,List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_flatMap.mpr
    ⟨_,in_guesses hA (f.symm d) (f.symm c) (f.symm r) (f.symm x),hb⟩))),table_good ht⟩

theorem residual (h : Gap.Source.Residual G p q c x r Y C eff)
    (hg : Components G p q C eff) (ht : Triangles G C) (b : Leaf G r c x Y) :
    Supplied G p q ∨ Supplied G q p := by
  have hh := eligible h hg b ht
  rcases h.terminal with rfl|rfl
  · exact .inl (source hg.base hg.cubic b (fun hh => (h.branch.inside _ hh).2 rfl) hg.ne hh)
  exact .inr (source hg.base hg.cubic b (fun hh => (h.branch.inside _ hh).1 rfl) hg.ne.symm hh)

theorem leaf_machine :
    RunsInPolyTime ERoute EP Bud.solve ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {r c x p q : V} {C Y : Finset V} {eff : V → Prop},
      Gap.Source.Residual G p q c x r Y C eff → Components G p q C eff → Triangles G C →
        Leaf G r c x Y → Supplied G p q ∨ Supplied G q p :=
  ⟨runsInPolyTime_of_computableInPolyTime Bud.solve_time,fun h hg ht b => residual h hg ht b⟩

end Poly.Unlock.Bud
