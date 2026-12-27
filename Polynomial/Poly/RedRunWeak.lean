import Poly.RedRunTriple

/-! # Weak terminal rows after deleting one removable edge -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Poly.PrismCost Poly.Weave Poly.Layout.Dispatch
open Poly.Unlock Poly.Unlock.Basic Poly.Unlock.Seam
open Finset Gap Gap.Adaptive Gap.Slots Gap.Shore Gap.Source Gap.Lines
open scoped Classical

def redWeak (r : Unlock.Route) := weakSelect (r,Unlock.Remove.oneBy Basic.weak r)

theorem redWeak_time : ComputableInPolyTime redWeak ERoute Trim.EP :=
  weakSelect_time.comp (id'.prod (Unlock.Remove.one_time Basic.weak_time))

def redWeakExtra (p : Layout.Input) (w : Solution) (i : ℕ) : Rows :=
  Weave.groupBy redWeak p w i

def redWeakStation (p : Layout.Input) (w : Solution) (i : ℕ) : Station :=
  let u := redStation p w i
  (u.1,u.2.1,u.2.2 ++ redWeakExtra p w i)

theorem redWeakExtra_time : ComputableInPolyTime (fun a : Desk => redWeakExtra a.1.1 a.1.2 a.2)
    EDesk ER := by
  unfold redWeakExtra Weave.groupBy
  exact group_time (f:=fun z => prepBy redWeak z.1.1.1 z.1.1.2 z.1.2 z.2)
    (prep_time (f:=redWeak) redWeak_time)

theorem redWeakStation_time : ComputableInPolyTime (fun a : Desk => redWeakStation a.1.1 a.1.2 a.2)
    EDesk Weave.ES := by
  unfold redWeakStation
  dsimp only
  exact redStation_time.fst'.prod (redStation_time.snd'.fst'.prod
    (listAppend' redStation_time.snd'.snd' redWeakExtra_time))

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p q : V} {n : ℕ} {f : Fin n ≃ V} {A : Rows}

theorem red_weak_deleting (hA : Codes A (G.comap f)) (hb : ConnectedOn G univ 2)
    (hd : Subcubic G) (hne : p ≠ q) (hc : (neigh G p).card = 3)
    (hr : Removable G p) :
    WeakTable f G p q (redWeak (A,coords f p,coords f q)) := by
  obtain ⟨u,ha,hu⟩ := hr
  have hh := sub_codes hA (f.symm p) (f.symm q) (f.symm u) (f.symm q)
  have he : breakAt (breakAt (G.comap f) (f.symm p) (f.symm u)) (f.symm q) (f.symm q) =
      (breakAt G p u).comap f := by
    ext i j
    simp only [breakAt,SimpleGraph.comap_adj,Equiv.eq_symm_apply]
    have hi : G.Adj (f i) (f j) → f i ≠ f j := fun h => h.ne
    grind
  rw [he] at hh
  let H := breakAt G p u
  have hl : H ≤ G := break_le _ _ _
  have hd' := Gap.Shore.down hd hl
  have hc' : (neigh H p).card = 2 := by
    rw [← Shore.singleton,show d H {p} = 2 from Shore.ends ha (by rwa [Shore.singleton])]
  have h := weak_answer hh (Unlock.base_names f (hu.delete hb ha)) (Unlock.sub_names f hd')
    (f.symm.injective.ne hne) (by rw [Unlock.deg_names,f.apply_symm_apply,hc'])
  apply weak_table_names f
  apply weakSelect_spec hA
  refine ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨_,in_pairs hA (f.symm u) (f.symm q),rfl⟩),?_⟩
  exact h.lift fun _ _ h => h.1

end Poly.Layout.Physical
