import Poly.PrismFrame
import Poly.RedMenu

namespace Poly.PrismCost
open Gap
variable {V : Type} {G : SimpleGraph V} {s t a b c d : V}
    (tag : V ↪ ℕ) {P : G.Walk s t} {Q : G.Walk a c} {R : G.Walk b d}

def pack (P : G.Walk s t) (Q : G.Walk a c) (R : G.Walk b d) : Frame :=
  (packArm tag P,packArm tag Q,packArm tag R)

theorem pack_supported (h : Prism.Frame P Q R) :
    Supported G tag (wires (pack tag P Q R)) := by
  intro e he
  simp only [wires,pack,pack_full tag _ h.st,pack_full tag _ h.ac,pack_full tag _ h.bd,
    List.mem_append] at he
  rcases he with ((he|he)|he)|he
  · simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,_,h.sa,rfl⟩
    · exact ⟨_,_,h.sb,rfl⟩
    · exact ⟨_,_,h.ab,rfl⟩
    · exact ⟨_,_,h.tc,rfl⟩
    · exact ⟨_,_,h.td,rfl⟩
    exact ⟨_,_,h.cd,rfl⟩
  · exact trace_support tag P _ he
  · exact trace_support tag Q _ he
  exact trace_support tag R _ he

theorem pack_permutation (h : Prism.Frame P Q R) :
    (vertices (pack tag P Q R)).Perm ((P.support ++ Q.support ++ R.support).map tag) := by
  simp only [List.map_append]
  exact ((pack_perm tag P h.st).append (pack_perm tag Q h.ac)).append (pack_perm tag R h.bd)

variable [Fintype V] [DecidableEq V]

theorem physical (h : Prism.Frame P Q R)
    (hd : (P.support ++ Q.support ++ R.support).Nodup) :
    let f := pack tag P Q R
    ∃ x y, Tour G x ∧ OpenTour G s t y ∧
      Gap.length x = ((solve f).1.length : ℝ) ∧
      Gap.length y = ((solve f).2.length : ℝ) ∧
      Gap.length x + 2 * Gap.length y ≤ 4 * (Fintype.card V : ℝ) - 7 := by
  have hv := pack_permutation tag h
  apply strict (f:=pack tag P Q R) (pack_path tag P h.st) (pack_path tag Q h.ac)
    (pack_path tag R h.bd) (pack_supported tag h) _ _ _ rfl rfl h.st
  · intro v
    refine hv.mem_iff.mpr (List.mem_map.mpr ⟨v,?_,rfl⟩)
    simpa only [List.mem_append,or_assoc] using h.covers v
  · exact hv.nodup_iff.mpr (hd.map tag.injective)
  intro i hi
  obtain ⟨v,_,hv⟩ := List.mem_map.mp (hv.mem_iff.mp hi)
  exact ⟨v,hv⟩

end Poly.PrismCost
