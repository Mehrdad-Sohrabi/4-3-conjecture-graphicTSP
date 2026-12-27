import Poly.KernelDirect
import Poly.CoupleSourceCore

/-! # The adaptive orientations yield connected multisets on the kernel -/
namespace Poly.Kernel.Direct
open Finset GraphicTSP GraphicTSP.Matching GraphicTSP.MGraph Gap.Adaptive Gap.Labelled
open scoped Classical
noncomputable section
variable {J : MGraph} {b : J.Edge} {t : V J}
abbrev O (b : J.Edge) (t : V J) := Order (⊤ : SimpleGraph (V J)) t (E b)
def oriented (o : O b t) : Prop :=
  ∀ e, ((o.a e).val = (J.ends e.val).1 ∧ (o.b e).val = (J.ends e.val).2) ∨
       ((o.a e).val = (J.ends e.val).2 ∧ (o.b e).val = (J.ends e.val).1)

def mult (o : O b t) (B : J.Edge → Bool) (f : J.Edge) : ℕ :=
  if h : f ≠ b then copies o.reserve (fun e => B e.val) ⟨f,h⟩ else 0

theorem preserves (o : O b t) (B : J.Edge → Bool) (f : J.Edge) :
    J.oddPart (mult o B) f = (B f && decide (f ≠ b)) := by
  by_cases he : f = b
  · simp [he,oddPart,mult]
  simp only [oddPart,mult,dite_eq_left he,copies,decide_eq_true he,Bool.and_true]
  by_cases hf : B f = true
  · simp [hf]
  have hff := (Bool.not_eq_true _).mp hf
  by_cases hr : o.reserve ⟨f,he⟩ = true <;> simp [hff,hr]

theorem size_eq (o : O b t) (B : J.Edge → Bool) :
    (J.size (mult o B) : ℝ) = o.size Subtype.val B := by
  have hh : ∑ f ∈ univ.erase b, (mult o B f : ℝ) = ∑ f, (mult o B f : ℝ) := by
    rw [← add_sum_erase _ (fun e => (mult o B e : ℝ)) (mem_univ b)]
    simp [mult]
  rw [MGraph.size,Nat.cast_sum,← hh,
    sum_subtype (univ.erase b) (p:=fun e => e ≠ b) (by simp),Order.size]
  exact sum_congr rfl fun e _ => by simp only [mult,dite_eq_left e.property]

theorem positive {o : O b t} (ho : oriented o) {B : J.Edge → Bool}
    (hm : IsPerfectMatching J (fun e => B e = false))
    {v : V J} (hv : v ≠ t) :
    ∃ e, o.a e = v ∧ 0 < mult o B e.val := by
  by_contra! hn
  have hall (e) (he : e ∈ exits o.a v) : B e.val = false ∧ o.reserve e = false := by
    have h := hn e (mem_filter.mp he).2
    simp only [mult,dite_eq_left e.property,copies] at h
    cases hee : B e.val <;> cases hrr : o.reserve e <;> simp_all
  rcases o.sizes v hv with hc|hc
  · obtain ⟨e,he⟩ := card_pos.mp (show 0 < (exits o.a v).card by omega)
    have h := (hall e he).2
    simp [Order.reserve,(mem_filter.mp he).2,hc] at h
  have hh : (exits o.a v).card ≤ degIn J (fun e => B e = false) v.val := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ he => Subtype.ext he)
    intro e he
    have helper (P : J.Edge → Prop) (inst : DecidablePred P) (h : P e.val) :
        e.val ∈ (↑(@Finset.filter _ P inst univ) : Set J.Edge) := by
      let _ := inst
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    refine helper _ _ ?_
    exact ⟨(hall e he).1,by
      rw [← (mem_filter.mp he).2]
      rcases ho e with he'|he'
      · exact Or.inl he'.1.symm
      · exact Or.inr he'.1.symm⟩
  rw [hm v.val (List.mem_toFinset.mp v.property)] at hh
  omega

theorem connected {o : O b t} (ho : oriented o) {B : J.Edge → Bool}
    (hm : IsPerfectMatching J (fun e => B e = false)) :
    J.ConnectedBy (fun e => 0 < mult o B e) := by
  let P := fun e => 0 < mult o B e
  have path (v : V J) : J.Linked P v.val t.val := by
    induction v using (measure o.rank).wf.induction with
    | h v ih =>
      by_cases h : v = t
      · subst v; exact Linked.refl _ _
      obtain ⟨e,rfl,hpos⟩ := positive ho hm h
      have hn : J.Linked P (o.a e).val (o.b e).val := by
        rcases ho e with ⟨he,hf⟩|⟨he,hf⟩
        · rw [he,hf]; exact linked_ends hpos
        · rw [he,hf]; exact (linked_ends (S:=P) (e:=e.val) hpos).symm
      exact hn.trans (ih _ (o.down e))
  intro u hu v hv
  exact (path ⟨_,List.mem_toFinset.mpr hu⟩).trans (path ⟨_,List.mem_toFinset.mpr hv⟩).symm

end
end Poly.Kernel.Direct
