import Poly.PlainCircle

namespace Poly.Plain
open Poly.Trim Poly.Layout GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

def inner (s : List ℕ) (a b : ℕ) := s.filter fun i => i != a && i != b
def sideSize (A : Rows) (s : List ℕ) (x : ℕ) :=
  (s.filter (component A s x).contains).length

def balanced (A : Rows) (s : List ℕ) (a b : ℕ) :=
  let t := inner s a b
  t.any fun x =>
    let r := sideSize A t x
    decide (s.length < 2*r+4) && decide (2*r < s.length)

variable {α : Type} {e : α ↪ List Bool} {a b : α → ℕ}
    {s : α → List ℕ} {A : α → Rows}

@[fun_prop] theorem inner_time (hs : ComputableInPolyTime s e EL)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => inner (s x) (a x) (b x)) e EL := by
  unfold inner
  fun_prop

@[fun_prop] theorem side_time (h : ComputableInPolyTime A e ER)
    (hs : ComputableInPolyTime s e EL) (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => sideSize (A x) (s x) (a x)) e encUnary := by
  unfold sideSize
  fun_prop

@[fun_prop] theorem balanced_time (h : ComputableInPolyTime A e ER)
    (hs : ComputableInPolyTime s e EL) (ha : ComputableInPolyTime a e encUnary)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => balanced (A x) (s x) (a x) (b x)) e encBool := by
  unfold balanced
  fun_prop

end Poly.Plain

namespace Poly.Plain
open Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input Gap Gap.Circle Gap.Contraction Gap.Ear Finset
open scoped Classical

variable {n : ℕ} {M G : SimpleGraph (Fin n)} {k : Member M}
    {s : List ℕ} {a b : Fin (fiber k).card} {A : Rows} {x : ℕ}

theorem readHost (G : SimpleGraph (Fin n)) :
    Read Fin.val (List.range n) (hostRows (graphInput G)) G := by
  refine ⟨Fin.val_injective,fun i => ?_,(hostRows_codes G).2⟩
  rw [List.mem_range]
  exact ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.isLt⟩

variable (W : Wheel G k)

noncomputable def white (W : Wheel G k) (t : List ℕ) (x : ℕ) :=
  univ.filter fun i => (W.point i).val ∈ Layout.component (hostRows (graphInput G)) t x

theorem inner_iff (hs : elems n s = fiber k) (i : Fin (fiber k).card) :
    (W.point i).val ∈ inner s (W.point a).val (W.point b).val ↔ i ≠ a ∧ i ≠ b := by
  have hh : (W.point i).val ∈ s := mem_elems.mp (hs.symm ▸ (W.atPos i).property)
  have hinj : Function.Injective (fun i => (W.point i).val) :=
    fun _ _ he => W.atPos.injective (Subtype.ext (Fin.ext he))
  simp only [inner,List.mem_filter,hh,true_and,Bool.and_eq_true,bne_iff_ne,ne_eq,
    show ∀ j, (W.point i).val = (W.point j).val ↔ i = j from fun _ => hinj.eq_iff]

theorem white_size (hv : Trim.Valid n s) (hs : elems n s ⊆ fiber k) :
    (white W s x).card = sideSize (hostRows (graphInput G)) s x := by
  let ys := s.filter (Layout.component (hostRows (graphInput G)) s x).contains
  have hy : Trim.Valid n ys := hv.sub List.filter_sublist
  change _ = ys.length
  rw [← hy.card]
  apply card_bij (fun i _ => W.point i)
  · intro i hi
    have hc := (mem_filter.mp hi).2
    exact mem_elems.mpr (List.mem_filter.mpr ⟨component_sub hc,List.contains_iff_mem.mpr hc⟩)
  · intro i _ j _ he
    exact W.atPos.injective (Subtype.ext he)
  intro v hv'
  obtain ⟨hv',hc⟩ := List.mem_filter.mp (mem_elems.mp hv')
  have he : W.point (W.pos v) = v := W.point_pos (mem_fiber.mp (hs (mem_elems.mpr hv')))
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,by rw [he];exact List.contains_iff_mem.mp hc⟩,he⟩

theorem white_mem (i : Fin (fiber k).card) :
    i ∈ white W s x ↔ (W.point i).val ∈ Layout.component (hostRows (graphInput G)) s x := by
  simp [white]

end Poly.Plain
