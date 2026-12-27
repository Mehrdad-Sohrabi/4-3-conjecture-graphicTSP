import Poly.UnlockEasy
import Poly.CoupleRing

/-! # Reopening a closed row at adjacent terminals -/
namespace Poly.Unlock
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Poly.PrismCost Poly.Coupling
open Gap Gap.Slots Gap.Shore Finset
variable {n : ℕ} {A B : Rows} {G H : SimpleGraph (Fin n)} {p a x : Fin n}

def fill (n : ℕ) (f : ℕ → ℕ → ℕ) :=
  (List.range n).map fun i => (List.range n).map (f i)

lemma read_fill (f : ℕ → ℕ → ℕ) :
    tourMatrix n (fill n f) = fun i j => f i.val j.val := by
  funext i j
  simp [tourMatrix,matrixEntry,fill]

def closeRow (r : Route) (B : Rows) :=
  fill r.1.length (Ring.restore (matrixEntry B) r.2.1 r.2.2)

def freshRow (r : Route) (B : Rows) : Rows :=
  if 0 < matrixEntry B r.2.1 r.2.2 then
    fill r.1.length (Ring.remove (matrixEntry B) r.2.1 r.2.2)
  else fill r.1.length (Ring.restore (Ring.peel (matrixEntry B) r.2.2) r.2.1 r.2.2)

def duo (r : Route) (B : Rows) : Trim.Pair := (B,freshRow r B)

def edges (A : Rows) :=
  fill A.length fun i j => if (row A i).contains j then 1 else 0

theorem close_time : ComputableInPolyTime (fun z : Route × Rows => closeRow z.1 z.2)
    (encPair ERoute ER) ER := by
  unfold closeRow fill Ring.restore matrixEntry ERoute ER EL encE
  polytime

theorem fresh_time : ComputableInPolyTime (fun z : Route × Rows => freshRow z.1 z.2)
    (encPair ERoute ER) ER := by
  unfold freshRow fill Ring.restore Ring.peel Ring.remove matrixEntry ERoute ER EL encE
  polytime

theorem duo_time : ComputableInPolyTime (fun z : Route × Rows => duo z.1 z.2)
    (encPair ERoute ER) EP := (snd _ _).prod fresh_time

theorem edges_time : ComputableInPolyTime edges ER ER := by
  unfold edges fill ER EL row
  polytime

lemma read_close (ha : Codes A G) :
    tourMatrix n (closeRow (A,p.val,x.val) B) = Ring.restore (tourMatrix n B) p x := by
  rw [closeRow,ha.1,read_fill]
  funext i j
  simp [Ring.restore,tourMatrix,Fin.val_inj]

lemma read_fresh (ha : Codes A G) :
    tourMatrix n (freshRow (A,p.val,a.val) B) = Ring.reopen (tourMatrix n B) p a := by
  rw [freshRow,ha.1,Ring.reopen]
  by_cases h : 0 < matrixEntry B p.val a.val
  · rw [ite_eq_left h,ite_eq_left (show 0 < tourMatrix n B p a from h),read_fill]
    funext i j
    simp [Ring.remove,tourMatrix,Fin.val_inj]
  rw [ite_eq_right h,ite_eq_right (show ¬0 < tourMatrix n B p a from h),read_fill]
  funext i j
  simp [Ring.restore,Ring.peel,tourMatrix,Fin.val_inj]

lemma read_edges (ha : Codes A G) : tourMatrix n (edges A) = m G := by
  classical
  funext i j
  simp [edges,ha.1,read_fill,ha.2,m]

lemma reopen_spec (ha : Codes A G) (he : G.Adj p a) (hd : (neigh G a).card = 2)
    (hm : Tour G (tourMatrix n B)) (hl : 3 * Gap.length (tourMatrix n B) + 4 ≤ 4 * (n:ℝ)) :
    Good G p a (duo (A,p.val,a.val) B) := by
  obtain ⟨ht,hc⟩ := Ring.reopen_correct he hd hm
  simp only [Good,duo,read_fresh ha]
  exact ⟨hm,ht,by norm_num;linarith⟩

lemma restore_spec (ha : Codes A G) (he : G.Adj p a) (hd : (neigh G a).card = 2)
    (hx : G.Adj p x) (hle : H ≤ G) {z : Trim.Pair} (hz : Good H p x z) :
    ∃ B ∈ [z.1,closeRow (A,p.val,x.val) z.2], Good G p a (duo (A,p.val,a.val) B) := by
  obtain ⟨ht,ho,hc⟩ := hz.lift hle
  norm_num at hc
  by_cases hl : 3 * Gap.length (tourMatrix n z.1) + 4 ≤ 4 * (n:ℝ)
  · exact ⟨_,List.mem_cons_self,reopen_spec ha he hd ht hl⟩
  refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,reopen_spec ha he hd ?_ ?_⟩
  · rw [read_close ha]
    exact Adjacent.add hx ho
  rw [read_close ha]
  change 3 * Gap.length (Replacement.link _ p x 1) + 4 ≤ _
  rw [Replacement.link_length]
  norm_num
  linarith

lemma cycle_spec (ha : Codes A G) (hh : Codes B H) (hhe : H ≤ G) (he : G.Adj p a)
    (hd : (neigh G a).card = 2) (hc : ConnectedOn H univ 2)
    (h : ∀ i, (neigh H i).card = 2) (hn : 4 ≤ n) :
    Good G p a (duo (A,p.val,a.val) (edges B)) := by
  classical
  have hg (i) : Gap.deg (m H) i = 2 := by
    rw [← h i]
    simp only [Gap.deg,neigh,card_filter,m]
  apply reopen_spec ha he hd
  · rw [read_edges hh]
    refine ⟨fun i j => by simp [m,H.adj_comm i j],fun i j hij => by simp [m,mt (@hhe i j) hij],
      fun i => by rw [hg];decide,?_⟩
    rintro S ⟨i,hi⟩ hs
    obtain ⟨j,hj⟩ := show ∃ j, j ∉ S from by by_contra! hh;exact hs (eq_univ_of_forall hh)
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (hc S i (mem_univ _) hi j (mem_univ _) hj)
  rw [read_edges hh]
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  simp only [Gap.length,hg,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith

end Poly.Unlock
