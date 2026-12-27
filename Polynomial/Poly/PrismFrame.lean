import Poly.PrismCost

/-! # Converting physical walks to the prism solver's arm lists
Take the first edge as the designated break. -/
namespace Poly.PrismCost
open Gap SimpleGraph
variable {V : Type} {G : SimpleGraph V} {s t a b c d : V}
    (tag : V ↪ ℕ)

def trace : {s t : V} → G.Walk s t → Edges
  | _,_,.nil => []
  | x,_,@Walk.cons _ _ _ y _ _ p => (tag x,tag y) :: trace p

def packArm (P : G.Walk s t) : Arm :=
  ((tag s,tag t),(trace tag P).headD (0,0),(trace tag P).tail)

theorem trace_chain (P : G.Walk s t) : Chain (tag s) (tag t) (trace tag P) := by
  induction P with
  | nil => exact .nil _
  | cons _ _ ih => exact .step ih

theorem pack_path (P : G.Walk s t) (hst : s ≠ t) : Path (packArm tag P) := by
  cases P with
  | nil => exact (hst rfl).elim
  | cons _ p => exact ⟨[],_,rfl,.nil _,trace_chain tag p⟩

theorem pack_full (P : G.Walk s t) (hst : s ≠ t) : full (packArm tag P) = trace tag P := by
  cases P with
  | nil => exact (hst rfl).elim
  | cons => rfl

theorem trace_support (P : G.Walk s t) : Supported G tag (trace tag P) := by
  induction P with
  | nil => exact fun _ h => by contradiction
  | @cons i j k hij p ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,_,hij,rfl⟩
    exact ih _ h

theorem perm (P : G.Walk s t) :
    (tag t :: (trace tag P).map Prod.fst).Perm (P.support.map tag) := by
  induction P with
  | nil => exact .refl _
  | @cons i j k hij p ih =>
    exact (List.Perm.swap _ _ _).trans (ih.cons (tag i))

theorem pack_perm (P : G.Walk s t) (hst : s ≠ t) :
    (nodes (packArm tag P)).Perm (P.support.map tag) := by
  rw [nodes,pack_full tag P hst]
  exact perm tag P

end Poly.PrismCost
