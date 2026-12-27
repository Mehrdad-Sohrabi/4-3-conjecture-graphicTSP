import Poly.UnlockTerminal
import Gap.ReplacementShore

/-! # Keeping the original names when a selected cut is opened -/
namespace Poly.Unlock.Seam
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Trim Poly.Layout Poly.PrismCost
open Finset Gap Gap.Slots Gap.Shore Gap.Adaptive Gap.Lines
open scoped Classical
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {A : Rows} {a b u v : V} {f : Fin n ≃ V}

abbrev Partition := Rows × Edge × Edge
abbrev EPart := encPair ER EC

def within (p : Partition) :=
  let D := sub (p.1,p.2.1) p.2.2
  (List.range p.1.length).filter fun i => (reach D p.2.2.1).contains i

def away (p : Partition) :=
  (List.range p.1.length).filter fun i => !(within p).contains i

def induced (A : Rows) (l : List ℕ) :=
  l.map fun i => (List.range l.length).filter fun j => (row A i).contains (l.getD j 0)

theorem within_time : ComputableInPolyTime within EPart EL := by
  have hs := sub_time.comp (((fst ER EC).prod (snd ER EC).fst').prod (snd ER EC).snd')
  have h : ComputableInPolyTime (fun p : Partition => sub (p.1,p.2.1) p.2.2) EPart ER := hs
  have hr := reach_time h (snd ER EC).snd'.fst'
  have hf : ComputableInPolyTime (fun z : Rows × List ℕ =>
      (List.range z.1.length).filter fun i => z.2.contains i) (encPair ER EL) EL := by
    unfold ER EL;polytime
  exact hf.comp ((fst ER EC).prod hr)

theorem away_time : ComputableInPolyTime away EPart EL := by
  have h := within_time
  unfold away EPart EC encE ER EL
  polytime

theorem induced_time : ComputableInPolyTime (fun p : Rows × List ℕ => induced p.1 p.2)
    (encPair ER EL) ER := by
  unfold induced row ER EL;polytime

def coords (f : Fin n ≃ V) (v : V) := (f.symm v).val

def argument (A : Rows) (f : Fin n ≃ V) (a b u v : V) : Partition :=
  (A,(coords f a,coords f b),coords f u,coords f v)

structure Located (f : Fin n ≃ V) (S : Finset V) (l : List ℕ) : Prop where
  clean : l.Nodup
  bounded : ∀ i ∈ l, i < n
  match' : ∀ v, coords f v ∈ l ↔ v ∈ S

variable {l : List ℕ}
namespace Located
variable (h : Located f S l)

def take (i : Fin l.length) : ↥S :=
  ⟨f ⟨l.get i,h.bounded _ (List.get_mem _ _)⟩,(h.match' _).mp (by simp [coords])⟩

lemma named (i : Fin l.length) : coords f (h.take i).val = l.get i := by simp [take,coords]

noncomputable def chart : Fin l.length ≃ ↥S := Equiv.ofBijective h.take <| by
  constructor
  · intro i j he
    apply List.nodup_iff_injective_get.mp h.clean
    rw [← h.named,← h.named,he]
  intro v
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((h.match' v.val).mpr v.property)
  refine ⟨i,Subtype.ext (f.symm.injective (Fin.ext ?_))⟩
  exact (h.named i).trans hi

lemma index (v : ↥S) : l.idxOf (coords f v.val) = (h.chart.symm v).val := by
  obtain ⟨j,rfl⟩ := h.chart.surjective v
  rw [h.chart.symm_apply_apply]
  change l.idxOf (coords f (h.take j).val) = _
  rw [h.named,List.get_idxOf h.clean]

lemma get (i : Fin l.length) : l.getD i.val 0 = coords f (h.chart i).val := by
  change _ = coords f (h.take i).val
  rw [h.named,List.getD_eq_getElem _ _ i.isLt]
  rfl

lemma codes (ha : Codes A (G.comap f)) :
    Codes (induced A l) ((G.comap (Subtype.val : ↥S → V)).comap h.chart) := by
  refine ⟨by simp [induced],?_⟩
  intro i j
  have hi : l[i.val] = coords f (h.chart i).val := (h.named i).symm
  have hj : l[j.val] = coords f (h.chart j).val := (h.named j).symm
  simp [induced,row,List.getD_eq_getElem?_getD,hi,hj,coords]
  simpa [row,List.getD_eq_getElem?_getD] using ha.2 (f.symm (h.chart i).val) (f.symm (h.chart j).val)

end Located

theorem locate (ha : Codes A (G.comap f)) (hS : d G S = 2) (hg : ConnectedOn G univ 2)
    (ha' : a ∉ S) (hb : b ∉ S) (hu : u ∈ S) (hv : v ∈ S)
    (hcut : ∀ i ∉ S, ∀ j ∈ S, G.Adj i j → (i = a ∧ j = u) ∨ (i = b ∧ j = v)) :
    Located f S (within (argument A f a b u v)) ∧ Located f Sᶜ (away (argument A f a b u v)) := by
  let H := breakAt (breakAt (G.comap f) (f.symm a) (f.symm u)) (f.symm b) (f.symm v)
  have he (w : V) : H.Reachable (f.symm u) (f.symm w) ↔ w ∈ S := by
    constructor
    · intro hr
      suffices f (f.symm w) ∈ S by simpa
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      generalize f.symm w = y at hr ⊢
      induction hr with
      | refl => simpa
      | @tail x y _ hxy ih =>
        by_contra hy
        have h' : G.Adj (f y) (f x) := hxy.1.1.symm
        rcases hcut _ hy _ ih h' with ⟨ha,hu⟩|⟨hb,hv⟩
        · exact hxy.1.2.2 ⟨f.eq_symm_apply.mpr hu,f.eq_symm_apply.mpr ha⟩
        exact hxy.2.2 ⟨f.eq_symm_apply.mpr hv,f.eq_symm_apply.mpr hb⟩
    intro hw
    let K := G.induce (↑S : Set V)
    have h' : K.Reachable ⟨u,hu⟩ ⟨w,hw⟩ := Small.path hg hS hu hw
    let g : K →g H := ⟨fun v => f.symm v.val,by
      intro i j hij
      refine ⟨⟨?_,fun hh => ha' (f.symm.injective hh.1 ▸ i.property),
        fun hh => ha' (f.symm.injective hh.2 ▸ j.property)⟩,
        fun hh => hb (f.symm.injective hh.1 ▸ i.property),
        fun hh => hb (f.symm.injective hh.2 ▸ j.property)⟩
      change G.Adj (f (f.symm i.val)) (f (f.symm j.val))
      rw [f.apply_symm_apply,f.apply_symm_apply]
      exact hij⟩
    exact h'.map g
  have inner : Located f S (within (argument A f a b u v)) := by
    refine ⟨List.nodup_range.filter _,fun i hi => ha.1 ▸ List.mem_range.mp (List.mem_filter.mp hi).1,?_⟩
    intro w
    have hh := reach_iff (sub_codes ha (f.symm a) (f.symm b) (f.symm u) (f.symm v)) (f.symm u) (f.symm w)
    simp only [within,argument,coords,List.mem_filter,List.mem_range,List.contains_iff_mem,ha.1,
      Fin.isLt,true_and,hh]
    exact he _
  refine ⟨inner,List.nodup_range.filter _,fun i hi => ha.1 ▸ List.mem_range.mp (List.mem_filter.mp hi).1,?_⟩
  intro w
  rw [away,List.mem_filter,List.mem_range]
  change _ < A.length ∧ _ ↔ _
  simp [ha.1,coords]
  exact not_congr (inner.match' w)

end Poly.Unlock.Seam
