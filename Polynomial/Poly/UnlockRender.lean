import Poly.UnlockFollow
import Poly.ParityWrite

/-! # Realize the actual prism lists as matrices indexed by original vertices. -/
namespace Poly.Unlock
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Matching
open Turing.MultiTapeTM ComputableInPolyTime Poly.PrismCost Poly.Trim Poly.Block
open Gap Finset Gap.Adjacent Gap.Replacement

def Good {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) (z : Trim.Pair) (k : ℕ := 6) :=
  Gap.Tour G (tourMatrix n z.1) ∧ Gap.OpenTour G p q (tourMatrix n z.2) ∧
    Gap.length (tourMatrix n z.1) + 2*Gap.length (tourMatrix n z.2) + k ≤ 4*(n:ℝ)

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {p q : Fin n} {z : Trim.Pair} {k : ℕ}

theorem Good.flip (h : Good G p q z k) : Good G q p z k :=
  ⟨h.1,⟨h.2.1.symm,h.2.1.supp,fun i => (h.2.1.odd i).trans or_comm,h.2.1.conn⟩,h.2.2⟩

theorem Good.lift (h : Good H p q z k) (hh : H ≤ G) : Good G p q z k :=
  let x := Shore.lift_states hh h.1 h.2.1
  ⟨x.1,x.2,h.2.2⟩

theorem Good.weaken (h : Good G p q z k) {j : ℕ} (hj : j ≤ k) : Good G p q z j :=
  ⟨h.1,h.2.1,(add_le_add_right (Nat.cast_le.mpr hj) _).trans h.2.2⟩

def draw (n : ℕ) (l : PrismCost.Edges) : Rows :=
  (List.range n).map fun i => (List.range n).map fun j =>
    (l.map fun e =>
      (if j = e.2 then if i = e.1 then 1 else 0 else 0) +
      (if j = e.1 then if i = e.2 then 1 else 0 else 0)).sum

def render (z : ℕ × Frame) : Trim.Pair :=
  (draw z.1 (solve z.2).1,draw z.1 (solve z.2).2)

theorem draw_time : ComputableInPolyTime (fun z : ℕ × PrismCost.Edges => draw z.1 z.2)
    (encPair encUnary encEdges) Trim.ER := by
  unfold draw encEdges ER EL;polytime

theorem render_time : ComputableInPolyTime render (encPair encUnary encFrame) EP := by
  have h := solve_time.comp (snd encUnary encFrame)
  exact (draw_time.comp ((fst _ _).prod h.fst')).prod
    (draw_time.comp ((fst _ _).prod h.snd'))

def read (n : ℕ) (l : PrismCost.Edges) := tourMatrix n (draw n l)

theorem read_cons (x y : Fin n) (l : PrismCost.Edges) :
    read n ((x.val,y.val)::l) = link (read n l) x y 1 := by
  funext i j
  simp [read,tourMatrix,draw,matrixEntry,link,Fin.val_inj,-List.sum_map_add]
  omega

theorem reading {l : PrismCost.Edges} (h : Supported G (tag n) l) :
    let r := read n l
    (∀ i j, r i j = r j i) ∧ (∀ i j, ¬G.Adj i j → r i j = 0) ∧
    Gap.length r = l.length ∧ (∀ i, Gap.deg r i = degree i.val l) ∧
      ∀ S, Gap.cut r S = 0 → Quiet (side (tag n) S) l := by
  induction l with
  | nil =>
    have hz : read n [] = 0 := by funext i j; simp [read,tourMatrix,draw,matrixEntry]
    simp [hz,Gap.deg,Gap.length,degree,Quiet]
  | cons e l ih =>
    obtain ⟨x,y,hxy,rfl⟩ := h e List.mem_cons_self
    obtain ⟨hs,ha,hl,hd,hc⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    change (∀ i j, read n ((x.val,y.val)::l) i j = _) ∧ _
    simp only [tag,Function.Embedding.coeFn_mk,read_cons]
    refine ⟨(sym_iff _ _ _ _).mpr hs,(supp_iff _ hxy _).mpr ha,?_,?_,?_⟩
    · rw [link_length,hl];simp
    · intro i; rw [link_deg,hd,deg_cons];simp [point,Fin.val_inj];omega
    intro S hz
    rw [cut_link] at hz
    rw [quiet_cons]
    refine ⟨?_,hc S (by omega)⟩
    have he : x ∈ S ↔ y ∈ S := by split at hz <;> first | assumption | omega
    change side (tag n) S ((tag n) x) ↔ side (tag n) S ((tag n) y)
    simpa using he

theorem render_good {a b c d : Fin n} {P : G.Walk p q} {Q : G.Walk a c} {R : G.Walk b d}
    (h : Gap.Prism.Frame P Q R) (hn : (P.support ++ Q.support ++ R.support).Nodup) :
    Good G p q (render (n,pack (tag n) P Q R)) 7 := by
  let f := pack (tag n) P Q R
  have hw : Supported G (tag n) (wires f) := pack_supported _ h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := spec (f:=f)
    (pack_path _ P h.st) (pack_path _ Q h.ac) (pack_path _ R h.bd)
  have hv := pack_permutation (tag n) h
  have hc : ∀ v, tag n v ∈ vertices f := by
    intro v
    apply hv.mem_iff.mpr
    exact List.mem_map.mpr ⟨v,by simpa only [List.mem_append,or_assoc] using h.covers v,rfl⟩
  obtain ⟨s,u,l,r,k⟩ := reading (l:=(solve f).1) (fun e he => hw e (h₀ he))
  obtain ⟨s',u',l',r',k'⟩ := reading (l:=(solve f).2) (fun e he => hw e (h₁ he))
  change Gap.Tour G (read n (solve f).1) ∧ Gap.OpenTour G p q (read n (solve f).2) ∧
    Gap.length (read n (solve f).1) + 2*Gap.length (read n (solve f).2) + (↑(7:ℕ):ℝ) ≤ _
  refine ⟨⟨s,u,fun i => Nat.even_iff.mpr (by rw [r,h₄]),fun S hs hh =>
    Nat.pos_of_ne_zero fun e => hh (reaches h₂ hc S (k S e) hs)⟩,
    ⟨s',u',?_,fun S hs hh => Nat.pos_of_ne_zero fun e => hh (reaches h₃ hc S (k' S e) hs)⟩,?_⟩
  · intro i
    rw [Nat.odd_iff,r',h₅]
    change (point i.val p.val + point i.val q.val) % 2 = 1 ↔ _
    simp only [point,Fin.val_inj]
    have := h.st
    split_ifs <;> grind
  have hs := card_le_univ (P.support ++ Q.support ++ R.support).toFinset
  rw [List.toFinset_card_of_nodup hn,Fintype.card_fin] at hs
  have he : order f = (P.support ++ Q.support ++ R.support).length := by
    rw [← vertices_length,hv.length_eq,List.length_map]
  rw [l,l']
  exact_mod_cast h₆.trans (Nat.mul_le_mul_left 4 (he.trans_le hs))

end Poly.Unlock
