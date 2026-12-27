import Poly.PruneJointRead

/-! # The joint algorithm with an arbitrary deleted set -/
namespace Poly.Outer.Pruned
open GraphicTSP Finset Poly.Coupling Poly.Kernel
open Gap.Labelled Gap.Missing
open scoped Classical
variable {V F : Type} [Fintype F] [DecidableEq F] [DecidableEq V]
    {a b : F → V} {G : MGraph} {d : Encoding a b G} {D : List ℕ}
    {Q : V → Finset F} {p : Law (List Bool)}

theorem transfer (ha : ∀ v, ∀ e ∈ Q v, (d.idx e).val ∉ D)
    (hp : Bundled (encoding d D) (restrict d D Q) p) :
    Spec d D Q (extend G D p) := by
  let j := source G D p
  refine ⟨hp.bitLaw.valid.map _,?_,?_,?_,?_,?_,?_,off d,?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    simp [expand,indices]
  · intro i
    rw [mass]
    exact hp.positive _
  · simp only [mass]
    exact (j.sum_comp (weight p)).trans hp.accounts.prob
  · intro i v
    have hh (e : Live d D) :
        e ∈ inc (fun e : Live d D => a e.val) (fun e => b e.val) v ↔ e.val ∈ inc a b v := by
      rw [inc,inc,mem_filter,mem_filter]
      simp only [mem_univ]
    rw [selected d i hh]
    exact hp.accounts.even _ _
  · intro i v hv
    obtain ⟨e,he,hb⟩ := hp.hits (j i) v ((cardinal d ha v).trans hv)
    exact ⟨e.val,(mem_filter.mp he).2,(live d i e).trans hb⟩
  · intro v hv
    have hx : (restrict d D Q v).Nonempty :=
      card_pos.mp ((card_pos.mpr hv).trans_eq (cardinal d ha v).symm)
    simp only [mass,flag_live]
    exact (j.sum_comp (fun k => if flag (restrict d D Q v) ((encoding d D).row p k)
      then weight p k else 0)).trans (hp.frequencies v hx)
  intro e he
  let y : Live d D := ⟨e,he⟩
  have hr (i) : d.row (extend G D p) i e = (encoding d D).row p (j i) y := live d i y
  simp only [hr,mass]
  exact (j.sum_comp (fun k => if (encoding d D).row p k y then weight p k else 0)).trans
    (hp.accounts.marginal y)

theorem correct [Fintype V] {R : Table}
    (h : Requests d R Q) (ha : ∀ v, ∀ e ∈ Q v, (d.idx e).val ∉ D)
    (hl : ∀ e : Live d D, a e.val ≠ b e.val)
    (hs : Bundle (restrict d D Q) (fun e => a e.val) (fun e => b e.val))
    (hb : noBridge (fun e : Live d D => a e.val) (fun e => b e.val)) :
    Spec d D Q (run ((G,R),D)) :=
  transfer ha ((requests h ha).bundle hl hs hb)

end Poly.Outer.Pruned
