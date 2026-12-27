import Gap.EarArms

/-!
# Attaching a first ear

Projecting both targets to the reached vertex gives a bridgeless
cycle of labels. The ranking decreases from the center toward both
targets, which have rank zero.
-/
noncomputable section
namespace Gap.Ear
open Finset Labelled
open scoped Classical
variable {V W : Type} {G : SimpleGraph V} {s t q x y : V} {l m : List V}

lemma Turn.attached [Fintype W] (h : Turn G s t q x y l m)
    (f : V → W) (hf : f s = f t) :
    noBridge (f ∘ source q l m) (f ∘ target q l m) := by
  intro S e hs ht
  by_contra hn
  let c (v) := f v ∈ S
  have same (i : Arc l m) (hi : i ≠ e) : c (source q l m i) ↔ c (target q l m i) := by
    by_contra h
    exact hn ⟨i,hi,by change c (source q l m i) ↔ ¬c (target q l m i); tauto⟩
  have hst : c s ↔ c t := by simp only [c,hf]
  apply ht
  cases e with
  | inl e =>
    have ho := arm_constant q m c (fun i => same (.inr i) (by simp)) (Fin.last _)
    rw [point_last q h.right] at ho
    exact (arm_close q h.left c (hst.trans ho).symm e
      (fun i hi => same (.inl i) (fun e => hi (Sum.inl.inj e)))).mp hs
  | inr e =>
    have ho := arm_constant q l c (fun i => same (.inl i) (by simp)) (Fin.last _)
    rw [point_last q h.left] at ho
    exact (arm_close q h.right c (ho.symm.trans hst) e
      (fun i hi => same (.inr i) (fun e => hi (Sum.inr.inj e)))).mp hs

variable [DecidableEq V]
def remaining (l : List V) (v : V) := l.length - (l.idxOf v + 1)

def rank (q : V) (l m : List V) (v : V) :=
  if v = q then l.length + m.length + 1 else remaining l v + remaining m v

lemma remaining_at (hn : l.Nodup) (i : Fin l.length) :
    remaining l l[i.val] = l.length - (i.val + 1) := by
  have h : l.idxOf l[i.val] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem _)
  have he : (⟨l.idxOf l[i.val],h⟩ : Fin l.length) = i :=
    hn.get_inj_iff.mp (List.idxOf_get h)
  exact congrArg (fun j : Fin l.length => l.length - (j.val+1)) he

lemma remaining_zero (h : x ∉ l) : remaining l x = 0 := by
  rw [remaining,List.idxOf_eq_length_iff.mpr h]
  omega

lemma arm_rank (hn : l.Nodup) (hq : q ∉ l) (hd : List.Disjoint l m)
    (i : Fin l.length) :
    rank q l m (dst q l i) = l.length - (i.val + 1) := by
  have h := dst_mem q l i
  have he : dst q l i ≠ q := fun e => hq (e ▸ h)
  rw [rank,ite_eq_right he,remaining_zero (fun h' => hd h h'),add_zero]
  exact remaining_at hn i

lemma rank_comm (q : V) (l m : List V) : rank q l m = rank q m l := by
  funext v
  unfold rank
  rw [Nat.add_comm l.length, Nat.add_comm (remaining l v)]

lemma arm_down (hn : l.Nodup) (hq : q ∉ l) (hd : List.Disjoint l m)
    (i : Fin l.length) :
    rank q l m (dst q l i) < rank q l m (src q l i) := by
  rw [arm_rank hn hq hd]
  rcases i with ⟨_|i,hi⟩
  · change l.length - 1 < rank q l m q
    simp only [rank,ite_true]
    omega
  · change l.length - (i+1+1) < rank q l m (dst q l ⟨i,by omega⟩)
    rw [arm_rank hn hq hd]
    simp
    omega

lemma arm_last (hn : l.Nodup) (hq : q ∉ l) (hd : List.Disjoint l m)
    (p : Route G x s l) : rank q l m s = 0 := by
  have hp : 0 < l.length := List.length_pos_iff.mpr (by
    intro h; have := p.first; simp [h] at this)
  let i : Fin l.length := ⟨l.length-1,by omega⟩
  have he : i.succ = Fin.last _ := Fin.ext (by simp [i]; omega)
  have eq : dst q l i = s := by rw [dst,he,point_last q p]
  have hr := arm_rank hn hq hd i
  rw [eq] at hr
  rw [hr]
  dsimp [i]
  omega

lemma Turn.order (h : Turn G s t q x y l m) :
    rank q l m s = 0 ∧ rank q l m t = 0 ∧
    ∀ e, rank q l m (target q l m e) < rank q l m (source q l m e) := by
  refine ⟨arm_last h.nodup₁ h.avoids₁ h.disjoint h.left,?_,?_⟩
  · rw [rank_comm]
    exact arm_last h.nodup₂ h.avoids₂ h.disjoint.symm h.right
  rintro (i|j)
  · exact arm_down h.nodup₁ h.avoids₁ h.disjoint i
  · rw [rank_comm]
    exact arm_down h.nodup₂ h.avoids₂ h.disjoint.symm j

end Gap.Ear
