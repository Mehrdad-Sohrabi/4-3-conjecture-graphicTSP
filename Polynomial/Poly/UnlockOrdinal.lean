import Poly.BipolarResult
import Poly.OuterEncoding
import Poly.CoupleDuo
import Gap.ReplacementOrder

/-! # Polynomial bipolar orders on labelled multigraphs -/
namespace Poly.Unlock.Order
open GraphicTSP GraphicTSP.PolyTime GraphicTSP.Matching Turing.MultiTapeTM ComputableInPolyTime
open Poly.Trim Poly.Outer Poly.Coupling.Source Gap Gap.Separation Gap.Links Gap.Labelled Finset

def neighbors (J : MGraph) : Trim.Rows :=
  (List.range (J.verts.sum + 1)).map fun i => J.verts.filter fun j =>
    i != j && (J.edges.contains (i,j) || J.edges.contains (j,i))

def job (p : Duo) : Bipolar.Task :=
  ((neighbors p.1,p.2.2,p.2.1),p.1.verts)

def desc (p : Duo) (e : ℕ × ℕ) :=
  if Bipolar.rank (job p) e.2 < Bipolar.rank (job p) e.1 then e.1 else e.2

def reserved (p : Duo) (i : ℕ) :=
  decide ((p.1.edges.filter fun e => desc p e == desc p (p.1.endsN i)).length = 1)

theorem neighbors_time : ComputableInPolyTime neighbors encMGraph ER := by
  unfold neighbors ER EL
  polytime

theorem job_time : ComputableInPolyTime job encDuo Bipolar.ED := by
  have hg := fst encMGraph (encPair encUnary encUnary)
  have hx := snd encMGraph (encPair encUnary encUnary)
  exact ((neighbors_time.comp hg).prod (hx.snd'.prod hx.fst')).prod (verts' hg)

variable {α : Type} {enc : α ↪ List Bool} {r : α → Duo} {e : α → ℕ × ℕ}
@[fun_prop] theorem desc_time (hp : ComputableInPolyTime r enc encDuo)
    (he : ComputableInPolyTime e enc (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun x => desc (r x) (e x)) enc encUnary := by
  have hj := job_time.comp hp
  unfold desc
  fun_prop

theorem reserved_time : ComputableInPolyTime (fun z : Duo × ℕ => reserved z.1 z.2)
    (encPair encDuo encUnary) encBool := by
  unfold reserved encDuo MGraph.endsN
  polytime

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {L : Ends V E} {J : MGraph} (d : Encoding L.a L.b J) {s t : V}

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma read : Layout.Read d.name J.verts (neighbors J) (Separation.graph L) := by
  have hsum {i : ℕ} (l : List ℕ) (h : i ∈ l) : i ≤ l.sum := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      have := ih h
      omega
  refine ⟨d.name.injective,d.vertices,?_⟩
  intro u v
  have hl : d.name u < J.verts.sum + 1 := Nat.lt_succ_of_le (hsum _ (d.vertex _))
  simp only [neighbors,row,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hl,
    Option.map_some,Option.getD_some,List.mem_filter,d.vertex,true_and,Bool.and_eq_true,
    bne_iff_ne,d.name.injective.ne_iff,Bool.or_eq_true,List.contains_iff_mem]
  have he (u v) : (d.name u,d.name v) ∈ J.edges ↔ ∃ e, L.a e = u ∧ L.b e = v := by
    constructor
    · intro hh
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hh
      obtain ⟨e,rfl⟩ := d.idx.surjective i
      change J.ends (d.idx e) = _ at hi
      rw [d.ends,Prod.mk.injEq,d.name.injective.eq_iff,d.name.injective.eq_iff] at hi
      exact ⟨e,hi⟩
    rintro ⟨e,rfl,rfl⟩
    rw [← d.ends];exact J.ends_mem _
  simp only [he,Separation.graph,Ends.joins,exists_or]

def rank (s t : V) (i : V) := Bipolar.rank (job (J,d.name s,d.name t)) (d.name i)
def A (s t : V) (e : E) :=
  if rank d s t (L.b e) < rank d s t (L.a e) then L.a e else L.b e
def B (s t : V) (e : E) :=
  if rank d s t (L.b e) < rank d s t (L.a e) then L.b e else L.a e

lemma end_desc (e : E) :
    desc (J,d.name s,d.name t) (J.ends (d.idx e)) = d.name (A d s t e) := by
  rw [d.ends]
  unfold desc A rank
  dsimp only
  split <;> rfl

lemma reserve (e : E) : reserved (J,d.name s,d.name t) (d.idx e).val =
    decide ((exits (A d s t) (A d s t e)).card = 1) := by
  let p : Duo := (J,d.name s,d.name t)
  let test (f : ℕ × ℕ) := desc p f == desc p (J.endsN (d.idx e).val)
  have he : J.endsN (d.idx e).val = J.ends (d.idx e) := by
    simp [MGraph.endsN,MGraph.ends,List.getD_eq_getElem?_getD]
  have hh : (J.edges.filter test).length = (exits (A d s t) (A d s t e)).card := by
    have ht : (J.edges.filter test).length =
        (J.edges.map fun f => if test f then 1 else 0).sum := by
      induction J.edges with
      | nil => simp
      | cons x l ih =>
        rw [List.filter_cons,List.map_cons,List.sum_cons]
        split <;> simp_all [add_comm]
    rw [ht,← List.ofFn_get J.edges,List.map_ofFn,List.sum_ofFn,exits,card_filter,← d.idx.sum_comp]
    apply sum_congr rfl
    intro f _
    change (if test (J.ends (d.idx f)) then 1 else 0) = _
    simp [test,p,he,end_desc,d.name.injective.eq_iff]
  unfold reserved
  change decide ((J.edges.filter test).length = 1) = _
  rw [hh]

end Poly.Unlock.Order
