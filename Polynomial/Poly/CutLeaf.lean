import Poly.CutRecover
import Poly.CutShape
import Gap.AdaptiveMatching

/-! # Prioritizing pairs and recognizing primitive leaves -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
open Finset
variable {G : MGraph} {A T : Finset ℕ} {S : Ids} {k : ℕ}
open GraphicTSP.Matching

@[simp] theorem side_mem {i} {b : Bool} :
    i ∈ side G S b ↔ i ∈ G.verts ∧ S.contains i = b := by simp [side]

theorem complement (h : G.WF) (A : Finset ℕ) :
    delta G (G.verts.toFinset \ A) = delta G A := by
  ext e
  simp only [boundary,mem_sdiff,List.mem_toFinset,h.fst_mem,h.snd_mem,true_and]
  tauto

theorem side_card (h : G.WF) (ha : S.toFinset = A) (hs : A ⊆ G.verts.toFinset) :
    (side G S true).length = A.card ∧
      (side G S false).length = (G.verts.toFinset \ A).card := by
  have hl : (side G S true).toFinset = A := by
    ext i
    simp [← ha]
    exact fun hi => List.mem_toFinset.mp (hs (ha ▸ List.mem_toFinset.mpr hi))
  have hr : (side G S false).toFinset = G.verts.toFinset \ A := by
    ext i
    simp [← ha]
  rw [← List.toFinset_card_of_nodup (show (side G S true).Nodup from h.nodup.filter _),
      ← List.toFinset_card_of_nodup (show (side G S false).Nodup from h.nodup.filter _),hl,hr]
  exact ⟨rfl,rfl⟩

theorem listed (h : Kernel G) (hs : Strong G k) (hk : k = 2 ∨ k = 3)
    (ha : Proper G A) (he : (delta G A).card = k)
    (hl : k ≤ A.card) (hr : k ≤ (G.verts.toFinset \ A).card) : candidates G k ≠ [] := by
  obtain ⟨S,hS,heq⟩ := recover h.wf hs hk ha he
  obtain ⟨hl',hr'⟩ := side_card h.wf heq ha.1
  have hm : S ∈ candidates G k := List.mem_filter.mpr
    ⟨hS,by simp [good,hl',hr',cuts_size,heq,he,hl,hr]⟩
  exact List.ne_nil_of_mem hm

theorem opposite (h : Proper G A) : Proper G (G.verts.toFinset \ A) := by
  obtain ⟨hs,⟨i,hi⟩,j,hj,hj'⟩ := h
  exact ⟨sdiff_subset,⟨j,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hj,hj'⟩⟩,i,
    List.mem_toFinset.mp (hs hi),fun h => (mem_sdiff.mp h).2 hi⟩

theorem pair_large (h : Kernel G) (ha : Proper G A) (he : (delta G A).card = 2) :
    2 ≤ A.card := by
  by_contra! hn
  have := card_pos.mpr ha.2.1
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  rw [delta_singleton h.wf,h.cubic v (List.mem_toFinset.mp (ha.1 (mem_singleton_self _)))] at he
  contradiction

theorem no_pair (h : Kernel G) (hp : candidates G 2 = []) : Strong G 3 := by
  intro A ha
  by_contra! hn
  have := h.strong _ ha
  have he : (delta G A).card = 2 := by omega
  exact listed h h.strong (Or.inl rfl) ha he (pair_large h ha he)
    (pair_large h (opposite ha) ((congrArg Finset.card (complement h.wf A)).trans he)) hp

theorem triple_large (h : Kernel G) (ha : Proper G A) (he : (delta G A).card = 3) :
    A.card = 1 ∨ 3 ≤ A.card := by
  have hh := sum_degIn h.wf.fst_ne_snd (fun _ => True) A
  rw [sum_congr rfl (fun v hv => (degIn_true v).trans
    (h.cubic v (List.mem_toFinset.mp (ha.1 hv)))),sum_const,smul_eq_mul] at hh
  have hd : (univ.filter fun e : G.Edge => True ∧ ((G.ends e).1 ∈ A ↔ (G.ends e).2 ∉ A)) =
      delta G A := by
    ext e
    simp only [mem_filter,boundary,mem_univ]
    tauto
  have key {a b c : ℕ} (h : a*3 = 2*b+c) (he : c = 3) :
      a = 1 ∨ 3 ≤ a := by omega
  refine key hh ?_
  convert (congrArg Finset.card hd).trans he using 1
  apply congrArg Finset.card
  ext e
  simp only [mem_filter]

theorem terminal (h : Kernel G) (hn : options G = []) (ha : Proper G A)
    (he : (delta G A).card = 3) : A.card = 1 ∨ (G.verts.toFinset \ A).card = 1 := by
  obtain ⟨h₂,h₃⟩ := List.append_eq_nil_iff.mp hn
  by_contra! hc
  exact listed h (no_pair h h₂) (Or.inr rfl) ha he
    ((triple_large h ha he).resolve_left hc.1)
    ((triple_large h (opposite ha) ((congrArg Finset.card (complement h.wf A)).trans he)).resolve_left hc.2) h₃

end Poly.Cut
