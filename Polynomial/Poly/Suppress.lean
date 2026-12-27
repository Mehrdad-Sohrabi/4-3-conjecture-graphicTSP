import Poly.CoupleDuo
import Poly.CoupleTrio

/-! # Suppressing degree-two vertices with labelled edge positions

At one step a fresh shortcut becomes edge number zero. The two edges
at the suppressed vertex both point to it. Every other position is
shifted by the stable filter which removes the two incident edges.
-/

namespace Poly.Suppress
open GraphicTSP Coupling Coupling.Stack Coupling.Stack.Bits Coupling.Source
open Cut Finset

abbrev State := MGraph × Ids
abbrev Input := MGraph × Ids

def away (G : MGraph) (v : ℕ) := localIds G [v] false
def erase (G : MGraph) (v : ℕ) := child G [v] false
def address (G : MGraph) (v i : ℕ) :=
  if cross G [v] i then 0 else 1 + (away G v).idxOf i

def eligible (G : MGraph) (T : Ids) (v : ℕ) : Bool :=
  !(T.contains v) && pair G [v] &&
    ((pins G [v] false).headD 0 != (pins G [v] false).tail.headD 0)

def candidates (G : MGraph) (T : Ids) := G.verts.filter (eligible G T)
def pick (G : MGraph) (T : Ids) := (candidates G T).headD 0

def next (T : Ids) (a : State) : State :=
  if (candidates a.1 T).isEmpty then a else
  let v := pick a.1 T
  (erase a.1 v, a.2.map (address a.1 v))

def run (G : MGraph) (T : Ids) (n : ℕ) := (next T)^[n] (G,ids G)
def reduce (u : Input) := run u.1 u.2 u.1.card

variable {G : MGraph} {T : Ids} {v i : ℕ}

structure Smooth (G : MGraph) (T : Ids) (v : ℕ) : Prop where
  mem : v ∈ G.verts
  free : v ∉ T
  pair : Cut.pair G [v]
  diff : (pins G [v] false).headD 0 ≠ (pins G [v] false).tail.headD 0

theorem can : v ∈ candidates G T ↔ Smooth G T v := by
  simp only [candidates,List.mem_filter,eligible,Bool.and_eq_true,Bool.not_eq_true',
    bne_iff_ne]
  simp
  constructor
  · rintro ⟨h,⟨a,b⟩,c⟩
    exact ⟨h,a,b,by simpa using c⟩
  intro h
  exact ⟨h.mem,⟨h.free,h.pair⟩,by simpa using h.diff⟩

theorem picked (h : candidates G T ≠ []) : Smooth G T (pick G T) := by
  apply can.mp
  unfold pick
  cases he : candidates G T with
  | nil => contradiction
  | cons x l => exact List.mem_cons_self

namespace Smooth
variable (s : Smooth G T v)
include s

theorem pins_ne {a b : ℕ} (h : pins G [v] false = [a,b]) : a ≠ b := by
  have := s.diff
  simpa [h] using this

theorem mem_erase {a : ℕ} : a ∈ (erase G v).verts ↔ a ∈ G.verts ∧ a ≠ v := by
  simp [erase,child_mem,s.pair]

theorem good (hw : G.WF) : (erase G v).WF := by
  constructor
  · have hd : (side G [v] false).Nodup := hw.nodup.filter _
    simpa [erase,child,s.pair] using hd
  intro p hp
  have hm (a : ℕ) (ha : a ∈ Uset G [v] false) : a ∈ (erase G v).verts :=
    child_mem.mpr (.inl ha)
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨a,b,ha,hb⟩ := pair_shape s.pair false
    rw [hb] at hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨hm _ (pins_ok hw (by simp [ha])),hm _ (pins_ok hw (by simp [ha])),s.pins_ne ha⟩
  obtain ⟨hl,hr,hn⟩ := kept_ok hw (show p ∈ kept G [v] false from hp)
  exact ⟨hm _ hl,hm _ hr,hn⟩

theorem card (hw : G.WF) : (erase G v).card + 1 = G.card := by
  have he : (erase G v).verts.toFinset = G.verts.toFinset.erase v := by
    ext a
    rw [List.mem_toFinset,s.mem_erase,Finset.mem_erase,List.mem_toFinset,and_comm]
  have hf := Finset.card_erase_add_one (show v ∈ G.verts.toFinset from List.mem_toFinset.mpr s.mem)
  rw [← he,List.toFinset_card_of_nodup (s.good hw).nodup,List.toFinset_card_of_nodup hw.nodup] at hf
  exact hf

end Smooth
end Poly.Suppress
