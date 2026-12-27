import Poly.MarkContact

/-! # Polynomial search for a safe pair among outgoing positions -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}


def safe (G : MGraph) (v : ℕ) (l : List ℕ) :=
  (Outer.indices G).any fun e =>
    touches G v e && l.contains e &&
      (Outer.indices G).any fun f =>
        touches G v f && !(l.contains f) &&
          outside G v (away G v e) (away G v f)

def candidates (s : List ℕ) : Rows :=
  s.flatMap fun i => (s.filter fun j => i != j).map fun j => [i,j]

def choose (G : MGraph) (v : ℕ) (s : List ℕ) :=
  ((candidates s).filter (safe G v)).headD []

def requests (G : MGraph) (r : Rows) :=
  (List.range G.verts.length).map fun v => choose G v (row r v)

section
variable {α : Type} {D : α ↪ List Bool} {p : α → MGraph} {v : α → ℕ} {s : α → List ℕ} {r : α → Rows}

@[fun_prop] theorem safe_time (hp : ComputableInPolyTime p D encMGraph)
    (hv : ComputableInPolyTime v D encUnary) (hs : ComputableInPolyTime s D EL) :
    ComputableInPolyTime (fun x => safe (p x) (v x) (s x)) D encBool := by
  unfold safe Outer.indices
  fun_prop

@[fun_prop] theorem candidates_time (hs : ComputableInPolyTime s D EL) :
    ComputableInPolyTime (fun x => candidates (s x)) D ER := by
  unfold candidates ER EL
  fun_prop

@[fun_prop] theorem choose_time (hp : ComputableInPolyTime p D encMGraph)
    (hv : ComputableInPolyTime v D encUnary) (hs : ComputableInPolyTime s D EL) :
    ComputableInPolyTime (fun x => choose (p x) (v x) (s x)) D EL := by
  unfold choose
  fun_prop

@[fun_prop] theorem requests_time (hp : ComputableInPolyTime p D encMGraph)
    (hr : ComputableInPolyTime r D ER) :
    ComputableInPolyTime (fun x => requests (p x) (r x)) D ER := by
  unfold requests ER EL
  fun_prop

end

theorem machine : RunsInPolyTime (encPair encMGraph ER) ER
    (fun p : MGraph × Rows => requests p.1 p.2) :=
  runsInPolyTime_of_computableInPolyTime (requests_time (fst _ _) (snd _ _))

theorem candidate {z : List ℕ} :
    z ∈ candidates s ↔ ∃ e ∈ s, ∃ f ∈ s, e ≠ f ∧ [e,f] = z := by
  simp [candidates,and_assoc]

theorem choice_valid {u : ℕ} (h : choose G u s ≠ []) :
    choose G u s ∈ (candidates s).filter (safe G u) := by
  unfold choose at *
  apply head_witness
  exact List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr (fun he => h (by rw [he];rfl)))

theorem choice_complete {u : ℕ} {z : List ℕ} (hz : z ∈ candidates s) (hs : safe G u z) :
    choose G u s ≠ [] := by
  have hh : choose G u s ∈ candidates s :=
    (List.mem_filter.mp (head_witness [] ⟨z,List.mem_filter.mpr ⟨hz,hs⟩⟩)).1
  obtain ⟨_,_,_,_,_,he⟩ := candidate.mp hh
  rw [←he]
  simp

namespace Tape
variable (D : Tape a b G)

def Lists (D : Tape a b G) (s : List ℕ) (U : Finset E) :=
  ∀ j, j ∈ s ↔ ∃ e ∈ U, D.pos e = j

omit [Fintype E] [DecidableEq E] in
theorem member (hs : D.Lists s U) : D.pos e ∈ s ↔ e ∈ U := by
  rw [hs]
  simp [D.injective.eq_iff]

omit [Fintype E] in
theorem listed_pair : D.Lists [D.pos e,D.pos f] {e,f} := by
  intro j
  simp [eq_comm]

omit [Fintype E] in
theorem coded_pair (hs : D.Lists s U) {T : Finset E} (ht : T.card = 2) (hsub : T ⊆ U) :
    ∃ z ∈ candidates s, D.Lists z T := by
  obtain ⟨e,f,he,rfl⟩ := card_eq_two.mp ht
  exact ⟨_,candidate.mpr ⟨_,(D.member hs).mpr (hsub (by simp)),
    _,(D.member hs).mpr (hsub (by simp)),D.injective.ne he,rfl⟩,D.listed_pair (e:=e) (f:=f)⟩

omit [Fintype E] in
theorem read_pair (hs : D.Lists s U) {z : List ℕ} (hz : z ∈ candidates s) :
    ∃ T : Finset E, T.card = 2 ∧ T ⊆ U ∧ D.Lists z T := by
  obtain ⟨i,hi,j,hj,hn,rfl⟩ := candidate.mp hz
  obtain ⟨e,he,rfl⟩ := (hs i).mp hi
  obtain ⟨f,hf,rfl⟩ := (hs j).mp hj
  exact ⟨{e,f},card_pair (D.injective.ne_iff.mp hn),insert_subset he (singleton_subset_iff.mpr hf),D.listed_pair⟩

end Tape
end Poly.Layout.Mandate
