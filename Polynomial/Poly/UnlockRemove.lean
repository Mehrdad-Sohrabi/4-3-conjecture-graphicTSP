import Poly.UnlockQuiet
import Gap.AdaptiveCubic

/-! # A removable cubic source on the far side of a quiet shore -/
namespace Poly.Unlock.Remove
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Trim Poly.Layout Poly.PrismCost Poly.Unlock.Seam
open Finset Gap Gap.Adaptive Gap.Slots Gap.Shore Gap.Source Gap.Lines
open scoped Classical

def oneBy (f : Route → Trim.Pair) (r : Route) :=
  f r :: (pairs r.1).map (attemptWith f r)
def bothBy (f : Route → Trim.Pair) (r : Route) := oneBy f r ++ oneBy f (rev r)
abbrev both := bothBy whole

theorem one_time {f : Route → Trim.Pair} (hf : ComputableInPolyTime f ERoute Trim.EP) :
    ComputableInPolyTime (oneBy f) ERoute EM :=
  cons' hf (mapWithInput (f:=attemptWith f) (pairs_time.comp (fst _ _)) (attemptWith_time hf))

theorem both_by_time {f : Route → Trim.Pair} (hf : ComputableInPolyTime f ERoute Trim.EP) :
    ComputableInPolyTime (bothBy f) ERoute EM :=
  (listAppend _).comp ((one_time hf).prod ((one_time hf).comp rev_time))

theorem both_time : ComputableInPolyTime both ERoute EM := both_by_time whole_time

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p q a b : V} {S : Finset V} {n : ℕ} {f : Fin n ≃ V} {A : Rows}

def Wins (G : SimpleGraph V) (p q : V) :=
  ∀ {n : ℕ} (f : Fin n ≃ V) {A : Rows}, Codes A (G.comap f) →
    ∃ z ∈ both (A,coords f p,coords f q), Table f G p q z

lemma Wins.flip (h : Wins G p q) : Wins G q p := by
  intro n f A hA
  obtain ⟨z,hz,ht⟩ := h f hA
  refine ⟨z,?_,table_names f (table_good ht).flip⟩
  exact List.mem_append.mpr (List.mem_append.mp hz).symm

lemma use_whole
    (h : ∀ {n : ℕ} (f : Fin n ≃ V) {A : Rows}, Codes A (G.comap f) →
      Table f G p q (whole (A,coords f p,coords f q))) : Wins G p q :=
  by intro n f A hA; exact ⟨_,List.mem_append.mpr (.inl List.mem_cons_self),h f hA⟩

lemma deleting (u : V)
    (h : ∀ {n : ℕ} (f : Fin n ≃ V) {A : Rows}, Codes A ((breakAt G p u).comap f) →
      Table f (breakAt G p u) p q (whole (A,coords f p,coords f q))) :
    Wins G p q := by
  intro n f A hA
  have hh := sub_codes hA (f.symm p) (f.symm q) (f.symm u) (f.symm q)
  have he : breakAt (breakAt (G.comap f) (f.symm p) (f.symm u)) (f.symm q) (f.symm q) =
      (breakAt G p u).comap f := by
    ext i j
    simp only [breakAt,SimpleGraph.comap_adj,Equiv.eq_symm_apply]
    have hi : G.Adj (f i) (f j) → f i ≠ f j := fun h => h.ne
    grind
  rw [he] at hh
  have ht := h f hh
  refine ⟨_,List.mem_append.mpr (.inl (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨_,in_pairs hA (f.symm u) (f.symm q),rfl⟩))),?_⟩
  exact table_names f ((table_good ht).lift fun _ _ hh => hh.1)

lemma removable {x y : ↥S} (h : Source.MinimalShore G S) (hd : Subcubic G)
    (hp : p ∉ S) (hq : q ∉ S) (hne : p ≠ q) (hc : (neigh G p).card = 3)
    (hr : Removable G p) (hxy : x ≠ y) (ha : a ∉ S) (hb : b ∉ S)
    (hx : G.Adj a x.val) (hy : G.Adj b y.val) (hs : Prepared (Blocks.part G S) x y) :
    Wins G p q := by
  obtain ⟨u,he,hu⟩ := hr
  have hu' : u ∉ S := by
    intro hu'
    have ht := hu Sᶜ (mem_compl.mpr hp) (by simp [hu'])
    rw [Shore.flip,h.size] at ht
    contradiction
  let H := breakAt G p u
  have hl : H ≤ G := break_le _ _ _
  have hd' := down hd hl
  have hc' : (neigh H p).card ≤ 2 := by
    rw [← Shore.singleton,show d H {p} = 2 from ends he (by rwa [Shore.singleton])]
  have hkeep (i j) (hj : j ∈ S) (hij : G.Adj i j) : H.Adj i j :=
    ⟨hij,fun hz => hu' (hz.2 ▸ hj),fun hz => hp (hz.2 ▸ hj)⟩
  have hh' : Blocks.part H S = Blocks.part G S := by
    ext i j
    exact ⟨fun h => hl h, fun h => hkeep _ _ j.property h⟩
  have hm : Prepared (Blocks.part H S) x y := by rwa [hh']
  have hw : d H S = 2 := by
    have eq : d H S = d G S := by
      unfold d Gap.cut
      refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
      have he' : H.Adj i j ↔ G.Adj i j :=
        ⟨@hl _ _,fun he => (hkeep j i hi he.symm).symm⟩
      simp only [Shore.m,he']
    exact eq.trans h.size
  apply deleting u
  intro n f A hA
  exact shore_wins hA (hu.delete h.base he) hd' hne hc' hw ha hb hp hq hxy
    (hkeep _ _ x.property hx) (hkeep _ _ y.property hy)
    (fun i hi j hj hij => all_edges h.size hxy ha hb hx hy i hi j hj (hl hij)) hm

end Poly.Unlock.Remove
