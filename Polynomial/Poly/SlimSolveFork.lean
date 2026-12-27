import Poly.SlimSolveDelete
import Poly.SlimSolveNearWalk

/-! # Splitting a degree-four vertex

The fresh vertex has name G.card, intended for the graph on consecutive
labels. A stem occupies position zero. All other edge positions are
unchanged except for the shift by one.
-/
namespace Poly.Slim.Fork
open GraphicTSP GraphicTSP.Input GraphicTSP.MGraph GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Poly.Cut Finset

def move (G : MGraph) (v : ℕ) (S : Ids) (i a : ℕ) :=
  if S.contains i && a == v then G.card else a

def edge (G : MGraph) (v : ℕ) (S : Ids) (i : ℕ) :=
  (move G v S i (G.endsN i).1,move G v S i (G.endsN i).2)

def splitGraph (G : MGraph) (v : ℕ) (S : Ids) : MGraph :=
  ⟨G.card :: G.verts,(v,G.card) :: (ids G).map (edge G v S)⟩

def half (G : MGraph) (v : ℕ) := (cuts G [v]).take 2
def trial (G : MGraph) (v : ℕ) := (Suppress.best (splitGraph G v (half G v))).tail

theorem split_time : ComputableInPolyTime
    (fun p : MGraph × ℕ => splitGraph p.1 p.2 (half p.1 p.2))
    (encPair encMGraph encUnary) encMGraph := by
  unfold splitGraph half edge move cuts cross MGraph.card ids endsN
  polytime

theorem trial_time : ComputableInPolyTime (fun p : MGraph × ℕ => trial p.1 p.2)
    (encPair encMGraph encUnary) (encList encUnary) := by
  have h := Suppress.best_time.comp split_time
  unfold trial
  polytime

variable {G : MGraph} {v : ℕ} {S : Ids}

def pos (G : MGraph) (v : ℕ) (S : Ids) : Option G.Edge → (splitGraph G v S).Edge
  | none => ⟨0,by simp [splitGraph]⟩
  | some i => ⟨i.val+1,by simp [splitGraph,ids]⟩

theorem pos_bij (G : MGraph) (v : ℕ) (S : Ids) : Function.Bijective (pos G v S) := by
  constructor
  · intro a b h
    have := congrArg Fin.val h
    cases a <;> cases b <;> simp_all [pos,Fin.ext_iff]
  intro i
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero => exact ⟨none,rfl⟩
  | succ i => exact ⟨some ⟨i,by simpa [splitGraph,ids] using hi⟩,rfl⟩

theorem sum_pos (f : (splitGraph G v S).Edge → ℕ) :
    ∑ i, f i = f (pos G v S none) + ∑ i : G.Edge, f (pos G v S (some i)) := by
  rw [← Fintype.sum_bijective (pos G v S) (pos_bij G v S) (f ∘ pos G v S) f (fun _ => rfl),
    Fintype.sum_option]
  rfl

@[simp] theorem start (G : MGraph) (v : ℕ) (S : Ids) :
    (splitGraph G v S).ends (pos G v S none) = (v,G.card) := rfl

@[simp] theorem shifted (i : G.Edge) (v : ℕ) (S : Ids) :
    (splitGraph G v S).ends (pos G v S (some i)) =
      (move G v S i.val (G.ends i).1,move G v S i.val (G.ends i).2) := by
  simp [MGraph.ends,splitGraph,pos,ids,edge,MGraph.endsN,List.getD_eq_getElem?_getD,i.isLt]

def back (G : MGraph) (v a : ℕ) := if a = G.card then v else a

structure Valid (G : MGraph) (v : ℕ) : Prop where
  simple : G.IsSimple
  fresh : G.card ∉ G.verts
  mem : v ∈ G.verts

namespace Valid
variable (h : Valid G v)
include h

theorem new {a : ℕ} (ha : a ∈ G.verts) : a ≠ G.card := fun he => h.fresh (he ▸ ha)

theorem back_move (S : Ids) (i a : ℕ) (ha : a ∈ G.verts) :
    back G v (move G v S i a) = a := by
  simp only [back,move,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq]
  have hh := h.new ha
  split_ifs <;> grind

theorem mapped (S : Ids) (i : G.Edge) :
    Prod.map (back G v) (back G v) ((splitGraph G v S).ends (pos G v S (some i))) =
      G.ends i := by
  rw [shifted]
  simp only [Prod.map_apply,h.back_move _ _ _ (h.simple.1.fst_mem i),
    h.back_move _ _ _ (h.simple.1.snd_mem i)]

theorem wf (S : Ids) : (splitGraph G v S).WF := by
  refine ⟨List.nodup_cons.mpr ⟨h.fresh,h.simple.1.nodup⟩,?_⟩
  intro e he
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
  obtain ⟨j,rfl⟩ := (pos_bij G v S).2 i
  rw [← hi]
  change ((splitGraph G v S).ends _).1 ∈ _ ∧ ((splitGraph G v S).ends _).2 ∈ _ ∧
    ((splitGraph G v S).ends _).1 ≠ ((splitGraph G v S).ends _).2
  cases j with
  | none => exact ⟨List.mem_cons_of_mem _ h.mem,List.mem_cons_self,h.new h.mem⟩
  | some i =>
    have hm (a : ℕ) (ha : a ∈ G.verts) : move G v S i.val a ∈ (splitGraph G v S).verts := by
      unfold move
      split
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ ha
    rw [shifted]
    refine ⟨hm _ (h.simple.1.fst_mem i),hm _ (h.simple.1.snd_mem i),?_⟩
    intro he
    have hh := congrArg (back G v) he
    simp only [h.back_move _ _ _ (h.simple.1.fst_mem i),
      h.back_move _ _ _ (h.simple.1.snd_mem i)] at hh
    exact h.simple.1.fst_ne_snd i hh

theorem split_simple (S : Ids) : (splitGraph G v S).IsSimple := by
  let H := splitGraph G v S
  have inj : Function.Injective (fun e : H.Edge => s((H.ends e).1,(H.ends e).2)) := by
    intro a b he
    have ht := congrArg (Sym2.map (back G v)) he
    obtain ⟨i,rfl⟩ := (pos_bij G v S).2 a
    obtain ⟨j,rfl⟩ := (pos_bij G v S).2 b
    have hd (i : G.Edge) := h.simple.1.fst_ne_snd i
    have hs (i : G.Edge) : s((G.ends i).1,(G.ends i).2) ≠ s(v,v) := by
      rw [ne_eq,Sym2.eq_iff]; grind
    cases i <;> cases j <;>
      simp only [H,Sym2.map_mk,start,shifted,show ∀ i : G.Edge, back G v (move G v S i.val (G.ends i).1) = (G.ends i).1 from
          fun i => h.back_move _ _ _ (h.simple.1.fst_mem i),
        show ∀ i : G.Edge, back G v (move G v S i.val (G.ends i).2) = (G.ends i).2 from
          fun i => h.back_move _ _ _ (h.simple.1.snd_mem i),show back G v v = v by simp [back],
        show back G v G.card = v by simp [back]] at ht
    · rfl
    · exact (hs _ ht.symm).elim
    · exact (hs _ ht).elim
    have hi := unique_simple h.simple ht
    rw [hi]
  refine ⟨h.wf S,List.nodup_iff_injective_get.mpr ?_⟩
  intro i j hij
  let u : H.Edge := ⟨i.val,by simpa [H] using i.isLt⟩
  let t : H.Edge := ⟨j.val,by simpa [H] using j.isLt⟩
  suffices he : u = t by exact Fin.ext (show i.val = j.val from congrArg (fun z : H.Edge => z.val) he)
  apply inj
  simpa [u,t,H,MGraph.ends] using hij

end Valid
end Poly.Slim.Fork
