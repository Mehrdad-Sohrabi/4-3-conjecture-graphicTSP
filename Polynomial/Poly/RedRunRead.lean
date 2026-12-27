import Poly.RedRunClose

/-! # Physical interpretation of the additional closed rows -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block
open scoped Classical
variable {n : ℕ} {G M : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Common} {u : Station} {base : Fin n} {level : Fin n → ℕ}
    {s t : ↥S} {A : Rows} (z : Inside G S u.1.1)

theorem red_read (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (ha : (Blocks.part M S).Adj s t) (hh : Bud.Supplied (Blocks.part M S) s t)
    (hf : Full z M) :
    ∃ w ∈ tables (enrichBy redPair (A,u)), ∃ m, Saves n u.1.1 w m ∧
      Tour (Blocks.part M S) m ∧ 3 * Gap.length m ≤ 4 * (S.card : ℝ) - 4 := by
  have hz : Codes A (M.comap (Equiv.refl (Fin n))) := hA
  have hc := (locate_station z).codes hz
  have he : Poly.Unlock.Seam.pos u.1.1.verts (u.1.2.1,u.1.2.2.1) =
      (coords (numbering z) s,coords (numbering z) t) := by
    rw [hs,ht];exact pos_eq (locate_station z) s t
  obtain ⟨T,hT,hh,hl⟩ := redPair_answer (numbering z) hc ha hh
  refine ⟨encodeRow u.1.1 T,?_,_,restored z hf hh.symm hh.supp,hh,?_⟩
  · simp only [tables,enrichBy,Register.register,question,he,List.mem_cons]
    exact .inr (.inr (.inr (.inr (.inr (hT.elim
      (fun h => .inl (congrArg _ h)) (fun h => .inr (.inl (congrArg _ h))))))))
  rwa [Fintype.card_coe] at hl

variable {I : Type} [Fintype I] {wt : I → ℝ} {r : I → Common}

theorem red_earns (hA : Codes A M) (hs : u.1.2.1 = s.val.val) (ht : u.1.2.2.1 = t.val.val)
    (ha : (Blocks.part M S).Adj s t) (hh : Bud.Supplied (Blocks.part M S) s t)
    (hf : Full z M) (hpermit : ∀ i, Permitted G S base level (r i) u)
    (hw : ∑ i, wt i = 1) (hp : ∀ i, ∀ x ∈ S, Even (Weave.exitsAt (r i).2.2 x.val))
    {b : ℝ} (he : ∑ i, wt i * (3 * ((pay (r i) u).length : ℝ)) ≤ b) :
    Earns G S base level r wt (enrichBy redPair (A,u)) (4 * (S.card : ℝ) - 4 + b) := by
  obtain ⟨w,hw',m,hm,hh,hl⟩ := red_read z hA hs ht ha hh hf
  refine ⟨fun i => 3 * (Gap.length m + (pay (r i) u).length),?_,?_⟩
  · intro i
    have h := hpermit i
    have h' : Permitted G S base level (r i) (enrichBy redPair (A,u)) :=
      ⟨h.room,h.root,h.crossing,h.descends,h.reserve⟩
    exact usable h' hm hw' (fun a => (hh.even a).add (hp i _ a.property)) hh.conn
  simp only [mul_add,sum_add_distrib]
  rw [←sum_mul,hw,one_mul]
  exact add_le_add hl he

end Poly.Layout.Physical
