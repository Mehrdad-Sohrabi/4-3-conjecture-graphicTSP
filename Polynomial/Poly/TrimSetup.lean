import Poly.TrimPick

namespace Poly.Trim
open Gap Gap.Slots Finset
variable {n : ℕ} {U F : SimpleGraph (Fin n)} {A B : Rows} {s p : List ℕ}

def Good (U F : SimpleGraph (Fin n)) (m : Fin n → Finset (Fin n)) :=
  Full U (capacity F) m ∧ ∀ i, Exception U F i ∨ LocalFree F (m i)

structure Ready (U F : SimpleGraph (Fin n)) (x : SetUp) : Prop where
  size : x.1.length = n
  full : Good U F (marks n x.1)
  large : ∀ i : Fin n, i.val ∈ x.2.2 ↔ 2 < (neigh U i).card
  change : ∀ i : Fin n, 2 < (neigh U i).card → (marks n x.1 i).card = 2 →
    ∃ a ∈ marks n x.1 i, ∃ b ∈ neigh U i, b ∉ marks n x.1 i ∧ marks n x.2.1 i = {a,b}

theorem head_mem {s : List ℕ} {i : ℕ} (hi : i ∈ s) : s.headD 0 ∈ s := by
  cases s with
  | nil => simp at hi
  | cons _ _ => simp

theorem other_spec (hs : Valid n s) (hp : Valid n p) (hc : (elems n p).card = 2)
    (hd : 2 < (elems n s).card) :
    ∃ a ∈ elems n p, ∃ b ∈ elems n s, b ∉ elems n p ∧ elems n (other s p) = {a,b} := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (elems n p).card by omega)
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card (hc.trans_lt hd)
  have ha' := head_mem (mem_elems.mp ha)
  have hb' := head_mem (show b.val ∈ s.filter (fun b => !p.contains b) by
    simp [mem_elems.mp hb, show b.val ∉ p by simpa using hbn])
  obtain ⟨hbm,hbn'⟩ := List.mem_filter.mp hb'
  let u : Fin n := ⟨_,hp.2 _ ha'⟩
  let v : Fin n := ⟨_,hs.2 _ hbm⟩
  refine ⟨u,mem_elems.mpr ha',v,mem_elems.mpr hbm,?_,?_⟩
  · simpa [v] using hbn'
  ext k
  simp [other,Fin.ext_iff,u,v]

theorem ready (hu : Codes A U) (hf : Codes B F) (hb : Clean n B)
    (hd : DegreeTwo F) (h2 : SafeTwo U F (capacity F)) :
    Ready U F (make (start (A,B))) := by
  let f := fun i => neighbors (List.range n) A i
  let g := fun i => pick (f i) B i
  have hv (i : Fin n) : Valid n (f i.val) := (valid_range n).sub List.filter_sublist
  have he (i : Fin n) : elems n (f i.val) = neigh U i := (neighbors_eq A i).trans (hu.eq i)
  have hp (i : Fin n) := pick_spec hf hb hd h2 i (hv i) (he i)
  simp only [start,hu.1,make]
  refine ⟨by simp,⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro i
    unfold marks
    rw [row_range]
    exact (hp i).subset
  · intro i
    unfold marks
    rw [row_range]
    exact (hp i).card
  · intro i
    unfold marks
    rw [row_range]
    exact (hp i).safe
  · intro i
    simp [neighbors_card,hu.eq]
  intro i hgt
  simp only [marks,row_range]
  intro h
  rw [← he] at hgt ⊢
  exact other_spec (hv i) (hp i).valid h hgt

end Poly.Trim
