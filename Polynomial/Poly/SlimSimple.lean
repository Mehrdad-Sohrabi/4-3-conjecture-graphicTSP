import Poly.SlimParallel

/-! # No parallel shortcut in a low-excess support

Every surviving cubic vertex has strictly positive incident discount
when the optimum is less than n+1/2. A pair of parallel shortcuts traps
all this discount on one original edge. Its tight cut can be improved by
moving one endpoint, a contradiction.
-/
namespace Poly.Slim
open GraphicTSP Poly.Cut Finset
open Poly.Suppress hiding erase
variable {G H : MGraph} {x : G.Edge → ℝ} {A : Finset ℕ} {v : ℕ}


theorem no_pair (d : Data G x) (w : G.IsSimple) (q : Track x H) (k : Kernel H)
    (l : ∀ v ∈ H.verts, 0 < disc x {v}) {i j : H.Edge} (hij : i ≠ j)
    (h : s((H.ends i).1,(H.ends i).2) = s((H.ends j).1,(H.ends j).2)) : False := by
  let a := (H.ends i).1
  let b := (H.ends i).2
  have ha : a ∈ H.verts := k.wf.fst_mem i
  have hb : b ∈ H.verts := k.wf.snd_mem i
  have hn : a ≠ b := k.wf.fst_ne_snd i
  have hh : (a = (H.ends j).1 ∧ b = (H.ends j).2) ∨
      (a = (H.ends j).2 ∧ b = (H.ends j).1) := Sym2.eq_iff.mp h
  have same (A : Finset ℕ) (h : ¬ (a ∈ A ↔ b ∈ A)) :
      i ∈ delta H A ∧ j ∈ delta H A := by
    refine ⟨(boundary i).mpr h,(boundary j).mpr ?_⟩
    grind
  obtain ⟨ia,ja⟩ := same {a} (by simp [Ne.symm hn])
  obtain ⟨ib,jb⟩ := same {b} (by simp [hn])
  have ht : (delta H {a,b}).card ≤ 2 := by
    have hu := two_loss (C:={a,b}) hij ia ja ib jb (by
      intro e he
      simp only [boundary,mem_singleton,mem_insert] at he ⊢
      grind)
    rw [delta_singleton k.wf,delta_singleton k.wf,k.cubic a ha,k.cubic b hb] at hu
    omega
  obtain ⟨h1,A,hs,ha',hb',hc⟩ := light_single d w q ha hb ht (l _ ha)
  have hm : (A.erase a).Nonempty := by
    by_contra hem
    have he : A = {a} := by
      ext u
      rw [mem_singleton]
      constructor
      · exact fun hh => by
          by_contra hne
          exact hem ⟨u,mem_erase.mpr ⟨hne,hh⟩⟩
      exact fun e => e.symm ▸ ha'
    rw [he,delta_singleton k.wf,k.cubic a ha] at hc
    norm_num at hc
    linarith
  have hf := q.feas (A.erase a)
    ⟨(erase_subset _ _).trans hs,hm,b,hb,fun h => hb' (mem_erase.mp h).2⟩
  obtain ⟨iA,jA⟩ := same A (by simp [ha',hb'])
  have hh := two_loss (C:=A.erase a) hij ia ja iA jA (by
    intro e he
    simp only [boundary,mem_singleton,mem_erase] at he ⊢
    grind)
  rw [delta_singleton k.wf,k.cubic a ha] at hh
  have hr : ((delta H (A.erase a)).card : ℝ) + 4 ≤ 3 + (delta H A).card :=
    by exact_mod_cast hh
  linarith [disc_drop d A a]

theorem simple {G : MGraph} {x : G.Edge → ℝ} (d : Data G x) (w : G.IsSimple)
    (k : Cut.Kernel (Suppress.core G [])) (low : ∑ e, x e < (G.card : ℝ) + 1/2) :
    (Suppress.core G []).IsSimple := by
  let H := core G []
  have q := track_core w.1 d
  have l : ∀ v ∈ H.verts, 0 < disc x {v} := fun _ =>
    all_live w.1 d q k (trace w.1 []).diff low
  refine ⟨k.wf,List.nodup_iff_injective_get.mpr ?_⟩
  intro i j hij
  let u : H.Edge := ⟨i.val,by simpa [H] using i.isLt⟩
  let v : H.Edge := ⟨j.val,by simpa [H] using j.isLt⟩
  suffices he : u = v by exact Fin.ext (show i.val = j.val from congrArg (fun z : H.Edge => z.val) he)
  by_contra hu
  apply no_pair d w q k l hu
  simpa [u,v,H,MGraph.ends] using hij

end Poly.Slim
