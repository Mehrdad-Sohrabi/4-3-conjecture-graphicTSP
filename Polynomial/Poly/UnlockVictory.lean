import Poly.UnlockPatch
import Poly.UnlockMean
/-! # Completeness of the list in the doubled-arm case -/
namespace Poly.Unlock
open GraphicTSP Poly.Block Poly.Trim Poly.Layout Poly.Repair
open Gap Gap.Slots Gap.Adaptive Gap.Shore Gap.Lines Finset
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {u : ℕ → Fin n}
    {p a x b c : Fin n} {A B : Rows}

def Wins (A : Rows) (G : SimpleGraph (Fin n)) (p a : Fin n) :=
  ∃ z ∈ all (A,p.val,a.val), Good G p a z

lemma Wins.flip (h : Wins A G p a) : Wins A G a p := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨z,?_,he.flip⟩
  have eq (r : Route) : z ∈ all (rev r) ↔ z ∈ all r := by
    simp only [all,gather,List.mem_append,show rev (rev r) = r from rfl,search_rev]
    tauto
  exact (eq (A,p.val,a.val)).mpr hz

lemma Pass.wins (h : Pass A G p a) : Wins A G p a := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hz))),he⟩

lemma by_pool (ha : Codes A G) (x : Fin n) (hm : B ∈ pool (A,p.val,a.val) x.val)
    (hh : Good G p a (duo (A,p.val,a.val) B)) : Wins A G p a := by
  have hx : x.val ∈ List.range A.length := List.mem_range.mpr (ha.1.symm ▸ x.isLt)
  exact ⟨_,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
    (List.mem_map.mpr ⟨B,List.mem_flatMap.mpr ⟨x.val,hx,hm⟩,rfl⟩)))),hh⟩

namespace Shortcut
variable (h : Shortcut G p a x u k)
include h

lemma first : G.Adj p (u 1) := by
  have hh := (h.path.edge 0 (by have := h.path.long;omega)).1
  rwa [h.path.first] at hh

lemma even {m : Fin n → Fin n → ℕ} (hm : Tour G m) :
    (m p (u 1) + m p a + m p x) % 2 = 0 := by
  have hk := h.path.long
  have h₁ := (h.path.inner 0 (by omega)).1
  have h₂ := h.px 1 (by omega)
  have h₃ := h.xa.symm
  have he : neigh G p = {u 1,a,x} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_neigh.mpr h.first) (insert_subset (mem_neigh.mpr h.pa)
        (singleton_subset_iff.mpr (mem_neigh.mpr h.adj)))
    simp [h.pdeg,h₁,h₂,h₃]
  have ht := Nat.even_iff.mp (hm.even p)
  rw [Gap.deg,← sum_subset (subset_univ (neigh G p)) (by
    intro v _ hv;exact hm.supp _ _ (mt mem_neigh.mpr hv)),he,
    sum_insert (by simp [h₁,h₂]),sum_pair h₃,← add_assoc] at ht
  exact ht

lemma sheets_good (ha : Codes A G) (hb : ConnectedOn G univ 2) (hd : Subcubic G) :
    ∃ B ∈ pool (A,p.val,a.val) x.val,
      Tour G (tourMatrix n B) ∧ 3 * Gap.length (tourMatrix n B) + 4 ≤ 4 * (n:ℝ) := by
  obtain ⟨m,hm,ht,hc,hs⟩ := discount_physical hb hd h.pdeg h.first h.pa h.adj
  let B := mat (ofSimpleGraph G) m
  let t := tourMatrix n B
  have hpool : B ∈ listed (graph A) := by
    rw [graph_eq ha];exact List.mem_map.mpr ⟨m,hm,rfl⟩
  have hmem (C : Rows) (hv : C ∈ sheets (A,p.val,a.val) x.val B) :
      C ∈ pool (A,p.val,a.val) x.val :=
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨B,hpool,hv⟩))
  change Tour G t at ht
  change Gap.length t ≤ (m.sum : ℝ) at hc
  change 3*m.sum + 4 + 3*(t p (u 1) % 2) ≤ 4*n + 3*(t p a % 2) + 3*(t p x % 2) at hs
  by_cases hl : 3*m.sum + 4 ≤ 4*n
  · have hh : 3*(m.sum:ℝ) + 4 ≤ 4*(n:ℝ) := by exact_mod_cast hl
    exact ⟨B,hmem _ List.mem_cons_self,ht,by change 3*Gap.length t + 4 ≤ _;linarith⟩
  have hev := h.even ht
  have h' : t p (u 1) % 2 = 0 ∧ 0 < t p x ∧ 3*m.sum + 4 ≤ 4*n + 6 := by omega
  obtain ⟨b,c,hw,hr⟩ := h.shorten ht h'.1 h'.2.1
  have hh : 3*(m.sum:ℝ) + 4 ≤ 4*(n:ℝ) + 6 := by exact_mod_cast h'.2.2
  refine ⟨_,hmem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,in_pairs ha b c,rfl⟩)),?_⟩
  rw [read_patch ha h]
  exact ⟨hw,by unfold t B at *;linarith⟩

lemma victory (ha : Codes A G) (hb : ConnectedOn G univ 2) (hd : Subcubic G)
    (h₂ : (neigh G a).card = 2) : Wins A G p a := by
  obtain ⟨B,hm,ht,hs⟩ := h.sheets_good ha hb hd
  exact by_pool ha x hm (reopen_spec ha h.pa h₂ ht hs)
end Shortcut
end Poly.Unlock
