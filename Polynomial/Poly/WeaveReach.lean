import Poly.WeaveCode

/-! # The graph search is equivalent to the local cut condition -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}

def Escape (S : Finset (Fin n)) (r : Fin n) (h : Fin n → ℕ) (m : Fin n → Fin n → ℕ) :=
  ∀ T ⊆ S, T.Nonempty → r ∉ T →
    ∃ i ∈ T, ∃ j ∉ T, 0 < m i j ∧ (j ∈ S ∨ h j < h i)

theorem supports (i j : Fin n) :
    j.val ∈ row (support n t) i.val ↔ 0 < tourMatrix n t i j := by
  simp only [support,row_range,List.mem_filter,List.mem_range,j.isLt,true_and,decide_eq_true_eq]
  rfl

theorem ends (hr : p.1 = base.val) (hh : ∀ i : Fin n, p.2.1.getD i.val 0 = h i)
    (i : Fin n) :
    endAt p (support n t) i.val ↔
      i = base ∨ ∃ j, 0 < tourMatrix n t i j ∧ h j < h i := by
  simp only [endAt,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq,hr,Fin.val_inj]
  apply or_congr_right
  constructor
  · rintro ⟨j,hj,hd⟩
    have hj' : j < n := by
      unfold support at hj
      rw [row_range] at hj
      exact List.mem_range.mp (List.mem_filter.mp hj).1
    let v : Fin n := ⟨j,hj'⟩
    refine ⟨v,(supports i v).mp hj,?_⟩
    rw [← hh,← hh]
    exact hd
  rintro ⟨j,hj,hd⟩
  exact ⟨j.val,(supports i j).mpr hj,by rwa [hh,hh]⟩

theorem reaches (hc : ∀ i ∈ S, ∀ j ∈ S, h i = h j) (hv : Trim.Valid n s) (hs : elems n s = S)
    (hr : p.1 = base.val) (hh : ∀ i : Fin n, p.2.1.getD i.val 0 = h i) :
    escape p (support n t) s ↔ Escape S base h (tourMatrix n t) := by
  subst S
  simp only [escape,List.all_eq_true,List.any_eq_true]
  constructor
  · intro hesc T hT hn hb
    obtain ⟨i,hi⟩ := hn
    let B := support n t
    obtain ⟨u,hu,he⟩ := hesc _ (mem_elems.mp (hT hi))
    by_contra! hno
    have all := Layout.sound (p:=((B,i.val),s)) (fun j => ∃ v ∈ T, v.val = j)
      (fun _ _ e => ⟨i,hi,e.symm⟩) (by
        rintro j hj _ ⟨v,hv',rfl⟩ hj'
        let w : Fin n := ⟨j,hv.2 _ hj⟩
        refine ⟨w,by_contra fun hw => ?_,rfl⟩
        exact (hno _ hv' w hw ((supports v w).mp hj')).1 (mem_elems.mpr hj)) u hu
    obtain ⟨v,hv',rfl⟩ := all
    rcases (ends hr hh v).mp he with rfl|⟨w,hw,hl⟩
    · exact hb hv'
    by_cases hw' : w ∈ T
    · have hmem := hT hw'
      have hmem' := hT hv'
      exact hl.ne (hc _ hmem _ hmem')
    exact hl.not_ge (hno v hv' w hw' hw).2
  intro hesc u hu
  let i : Fin n := ⟨u,hv.2 u hu⟩
  let T := elems n (component (support n t) s i.val)
  have hT : T ⊆ elems n s := fun _ hm => mem_elems.mpr (component_sub (mem_elems.mp hm))
  by_cases hb : base ∈ T
  · exact ⟨base.val,mem_elems.mp hb,(ends hr hh base).mpr (.inl rfl)⟩
  obtain ⟨x,hx,y,hy,hp,hor⟩ := hesc T hT ⟨i,mem_elems.mpr (comp_self hu)⟩ hb
  refine ⟨x.val,mem_elems.mp hx,(ends hr hh x).mpr (.inr ⟨y,hp,hor.resolve_left ?_⟩)⟩
  intro hy'
  exact hy (mem_elems.mpr (closed (mem_elems.mp hy')
    (.inr ⟨_,mem_elems.mp hx,(supports x y).mpr hp⟩)))

end Poly.Weave
