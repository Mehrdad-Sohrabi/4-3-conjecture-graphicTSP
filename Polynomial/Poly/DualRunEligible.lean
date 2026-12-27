import Poly.DualRunBill
import Poly.DualRunSound

/-! # Local charge when two terminal vertices have external exits -/
namespace Poly.Layout.Mandate.Two
open Gap Gap.Source Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Slots Finset
open scoped Classical
variable {n : ℕ} {S : Finset (Fin n)} {E : Type} [Fintype E] [DecidableEq E]
    {a b A B : E → Fin n} {J : SimpleGraph ↥S} {p q c x y : ↥S}
    {f : Fin n → ℕ} {U P : Finset E} {i : Fin n}

open GraphicTSP Poly.Trim Poly.Weave
variable {G : MGraph} {s w : List ℕ}

theorem eligible (D : Tape a b G) (h : Fits a b S f s w)
    (hr : Region J p q) (h₀ : Inner p q c)
    (hj : ∀ i j : ↥S, J.Adj i j ↔ ∃ e, Touch a b i.val e j.val)
    (hn : ∀ i : ↥S, (Missing.inner a b S i.val).card = (neigh J i).card)
    (hu : ∀ (i j : ↥S) (e d : E), Touch a b i.val e j.val → Touch a b i.val d j.val → e = d)
    (hb : Bypass a b S)
    (hc : Safe a b c.val (fun e => decide (e ∈ Missing.inner a b S c.val)))
    (hp : (ports a b S p.val).card ≤ 2) (hp' : ports a b S p.val ≠ ∅)
    (h₁ : (ports a b S p.val).card = 2 → Safe a b p.val (fun e => decide (e ∈ ports a b S p.val)))
    (hq : (ports a b S q.val).card = 1)
    (ho : ∀ x : ↥S, Inner p q x → ports a b S x.val = ∅)
    {z : ℕ} (hz : (neigh J c).card ≤ 2 + z) :
    (p.val.val,q.val.val,c.val.val) ∈ offers (instanceFor G s w false) z := by
  let I := fun x : ↥S => x.val.val
  let t := (I p,I q,I c)
  let F := fun v : Fin n => weight G s t v.val
  have hG : Read I s (adjacency G) J := by
    have hh := D.induced_read h.names
    refine ⟨hh.inj,hh.names,?_⟩
    intro i j
    rw [hj]
    change j.val.val ∈ row (adjacency G) i.val.val ↔ _
    rw [D.reads.adj]
    constructor
    · rintro ⟨_,e,he⟩
      refine ⟨e,?_⟩
      simp only [Links.Ends.joins,Tape.asEnds,Touch] at he ⊢
      tauto
    rintro ⟨e,he⟩
    have := D.ne e
    simp only [Touch] at he
    refine ⟨by grind,e,?_⟩
    simp only [Links.Ends.joins,Tape.asEnds]
    tauto
  have ht : Ranks J p q c (fun v => F v.val) :=
    numbered hG (fun i => by rw [D.verts,List.length_range];exact i.val.isLt) hr h₀
  have hi (u) (hu : u ∈ S) (v) (hv : v ∈ S) (hne : u ≠ v) : F u ≠ F v :=
    ht.inj.ne (a₁:=⟨u,hu⟩) (a₂:=⟨v,hv⟩) (fun he => hne (congrArg Subtype.val he))
  obtain ⟨A,B,hf,hd⟩ := direct D F hi
  have H : Direction a b A B S J F := ⟨hf,hd,hj,hn,hu,hb,D.ne⟩
  apply bid D h (Weave.installed (h.names.mem.mpr p.property) (h.names.mem.mpr q.property)
    (h.names.mem.mpr c.property)) hi hf hd
  · intro v hv
    let x : ↥S := ⟨v,hv⟩
    change exits A x.val ≠ ∅
    by_cases he : x = p
    · rw [he]
      exact ne_empty_iff_nonempty.mpr ((ne_empty_iff_nonempty.mp hp').mono (H.outside p))
    by_cases he' : x = q
    · rw [he']
      exact ne_empty_iff_nonempty.mpr ((card_pos.mp (by omega : 0 < (ports a b S q.val).card)).mono (H.outside q))
    obtain ⟨y,hy,hf⟩ := ht.lower x ⟨he,he'⟩
    obtain ⟨e,he,_⟩ := H.into hy hf
    exact ne_empty_iff_nonempty.mpr ⟨e,he⟩
  intro P hP
  have bound (v) (hv : v ∈ S) :
      units (exits A v) (P v) ≤ 2 + (if v = c.val then z else 0) := by
    let x : ↥S := ⟨v,hv⟩
    change units (exits A x.val) (P x.val) ≤ 2 + (if x.val = c.val then z else 0)
    by_cases he : x = p
    · rw [he]
      exact (H.first_cost ht (hP _ p.property) hp h₁).trans (Nat.le_add_right _ _)
    by_cases he' : x = q
    · rw [he']
      exact (H.second_cost ht hr (hP _ q.property) hq.le).trans (Nat.le_add_right _ _)
    exact H.middle_cost ht hr ⟨he,he'⟩ (hP _ hv) (ho _ ⟨he,he'⟩) hc z hz
  refine (sum_le_sum bound).trans ?_
  simp [sum_add_distrib,c.property,mul_comm]

end Poly.Layout.Mandate.Two
