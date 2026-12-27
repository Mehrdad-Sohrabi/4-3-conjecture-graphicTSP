import Poly.SlimSolveForkDegree

/-! # Contracting a tour on the split graph -/
namespace Poly.Slim.Fork
open GraphicTSP GraphicTSP.MGraph Poly.Cut Finset
variable {G : MGraph} {v : ℕ} {S : Ids}

namespace Valid
variable (h : Valid G v)
include h

theorem projected {l : List ℕ} (ht : (splitGraph G v S).IsTour ((splitGraph G v S).mult l)) :
    G.IsTour (G.mult l.tail) := by
  let H := splitGraph G v S
  let P := fun i : H.Edge => 0 < H.mult l i
  let Q := fun i : G.Edge => 0 < G.mult l.tail i
  have lift {a b : ℕ} (hl : H.Linked P a b) : G.Linked Q (back G v a) (back G v b) := by
    induction hl with
    | refl _ => exact Linked.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
    | rel i j hij =>
      obtain ⟨e,he,heq⟩ := hij
      obtain ⟨a,rfl⟩ := (pos_bij G v S).2 e
      cases a with
      | none =>
        change (v,G.card) = (i,j) at heq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
        simp only [back,ite_true,ite_self]
        exact Linked.refl _ _
      | some a =>
        have hm := h.mapped S a
        rw [heq] at hm
        have ha : Q a := by
          simpa [H,Q,P,MGraph.mult,pos,List.getD_eq_getElem?_getD] using he
        have hd := linked_ends (G:=G) ha
        rw [← hm] at hd
        exact hd
  refine ⟨h.even S ht,?_⟩
  intro i hi j hj
  have hu := lift (ht.2 i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
  simpa only [back,h.new hi,h.new hj,ite_false] using hu

end Valid
end Poly.Slim.Fork
