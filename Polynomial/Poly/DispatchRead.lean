import Poly.DispatchTracks

/-! # Correctness of reading successive links in an arm -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP Finset Gap.Ear
open scoped Classical
attribute [local instance 2500] SetLike.instFintype

def foldEnd (v : ℕ) := if v = 1 then 0 else v
def segment (a : Pair) (x y : ℕ) :=
  (foldEnd a.1 = x ∧ foldEnd a.2 = y) ∨ (foldEnd a.1 = y ∧ foldEnd a.2 = x)

lemma common {a b : Pair} {x y z : ℕ} (ha : segment a x y) (hb : segment b y z)
    (hp : y ≠ 0) (h : x ≠ y) (h' : x ≠ z) : shared a b = y := by
  unfold segment foldEnd at ha hb
  unfold shared
  grind

theorem read_path {V : Type} {l : List V} (q : V) (P : V → ℕ)
    (f : Fin l.length → Link) (k : Table) (hk : k = (List.ofFn f).reverse)
    (hf : ∀ i, segment (f i).2 (P (src q l i)) (P (dst q l i)))
    (hp : ∀ i, P (src q l i) ≠ 0)
    (he : ∀ i, P (src q l i) ≠ P (dst q l i))
    (hn : ∀ i j, dst q l i = src q l j → P (src q l i) ≠ P (dst q l j))
    (hl : P (Ear.point q l (Fin.last _)) = 0) :
    pathNames k = l.map P := by
  rw [hk,pathNames,List.reverse_reverse,track]
  refine List.ext_getElem (by simp) ?_
  intro i h1 h2
  have hi : i < l.length := by simpa using h2
  let a : Fin l.length := ⟨i,hi⟩
  rw [List.getElem_map,List.getElem_range,List.getElem_map,nextName]
  simp only [List.length_map,List.length_ofFn]
  split
  next hj =>
    let b : Fin l.length := ⟨i+1,hj⟩
    have hj' : dst q l a = src q l b := rfl
    have hh := hf b
    rw [← hj'] at hh
    have hc := common (hf a) hh (hj'.symm ▸ hp b) (he a) (hn a b hj')
    change shared (f a).2 (f b).2 = P l[i] at hc
    simpa [List.getD_eq_getElem?_getD,hi,hj,a,b] using hc
  next hj =>
    have hs : a.succ = Fin.last _ := Fin.ext (by simp [a];omega)
    change 0 = P (Ear.point q l a.succ)
    rw [hs,hl]

theorem match_index {V : Type} [DecidableEq V] {P : V → ℕ} {q : V}
    (h : ∀ z, P z = P q ↔ z = q) (l : List V) :
    (l.map P).idxOf (P q) = l.idxOf q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = q
    · simp [ha]
    have hb := (h a).not.mpr ha
    simp [ha,hb,ih]

theorem match_rank {V : Type} [DecidableEq V] {P : V → ℕ} {q : V}
    (h : ∀ z, P z = P q ↔ z = q) (l m : List V) (x : V) :
    Ear.rank (P x) (l.map P) (m.map P) (P q) = Ear.rank x l m q := by
  simp only [Ear.rank,remaining,match_index h,List.length_map,eq_comm (a:=P q),h x,
    eq_comm (a:=x)]

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {hint : Pair}

noncomputable def tag (d : Record) (C : Cover G) (t : List ℕ)
    (w : Option ↥(partSet d C t)) := Layout.point d C t (some w)
noncomputable def token (d : Record) (C : Cover G) (t : List ℕ)
    (w : Points d C t) := tag d C t (Ear.project none w)

theorem tag_inj (h : Recorded d C) (t : List ℕ) : Function.Injective (tag d C t) :=
  fun _ _ he => Option.some.inj (point_inj h t he)

theorem token_eq (d : Record) (C : Cover G) (t : List ℕ) (w : Points d C t) :
    foldEnd (Layout.point d C t w) = token d C t w := by
  rcases w with _|_|x
  · rfl
  · rfl
  change foldEnd (_+2) = _+2
  simp [foldEnd]

theorem segment_of (h : Recorded d C) (e : Edges d C s t) :
    let L := Ear.core C.exterior (partSet d C s) (partSet d C t)
    segment (edgeCode hint d C s t (some e)).2 (tag d C t (L.a e)) (tag d C t (L.b e)) := by
  dsimp only
  rcases endpoints (hint:=hint) h (some e) with he|he <;>
    rw [he] <;> simp only [segment,token_eq]
  · left
    simp [token,split,Layer.pair,Separation.split,Ear.project]
  right
  simp [token,split,Layer.pair,Separation.split,Ear.project]

end Poly.Layout.Dispatch
