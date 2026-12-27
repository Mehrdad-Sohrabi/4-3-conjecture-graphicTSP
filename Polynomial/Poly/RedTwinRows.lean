import Poly.RedTwinNames

/-! # Every member of the certified lottery appears in the recorded menu -/
namespace Poly.Unlock.RedTwin
open GraphicTSP Finset Poly.Outer Poly.Coupling.Source Poly.Unlock.Seam
open Gap Gap.Links Gap.Labelled Gap.Separation Gap.Terminal Gap.Shore Gap.Slots
open Poly.Unlock.Order
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {L : Ends V E} {J : MGraph} {s t : V}
    (d : Encoding L.a L.b J) {n : ℕ} (e : Fin n ≃ V) {W : Trim.Rows}

theorem certified (h : Basis G L s t) :
    let a := A d s t
    let b := B d s t
    let R := fun i => decide ((exits a (a i)).card = 1)
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (C : I → E → Bool) (D : I → Bool) (M : I → Row),
      Ledger G s t a b R I w C D ∧ (∀ i, M i ∈ all (base d s t)) ∧
      ∀ i, decoded d (M i) = matrix a b (copies R (C i)) := by
  let a := A d s t
  let b := B d s t
  let r := base d s t
  have ho := orient d h
  obtain ⟨z,P,hz,hp,hc,ha⟩ := lottery d h ho
  let p := Outer.joint (query (r,z))
  let M := fun i : Kernel.Idx p => draft r (p.cells.get i).value
  refine ⟨_,_,_,_,_,M,ho.ledger d hp hc ha,?_,?_⟩
  · intro i
    exact List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨_,p.cells.get_mem i,rfl⟩⟩
  intro i
  have he (m : E → ℕ) : matrix L.a L.b m = matrix a b m := by
    funext u v
    apply sum_congr rfl
    intro j _
    rcases ho.ends j with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [hx,hy]
    rw [hx,hy,add_comm]
  unfold decoded
  rw [he]
  exact congrArg (matrix a b) (gen_mult_aux (s:=s) (t:=t) d (p.cells.get i).value)

theorem available (hW : Trim.Codes W (G.comap e)) (hg : ConnectedOn G univ 2) (hd : Subcubic G)
    (hst : s ≠ t) (hs : (neigh G s).card = 3) :
    let L := lift e G
    let E := (ofSimpleGraph (G.comap e)).Edge
    ∃ (a b : E → V) (f : V → ℕ) (R : E → Bool) (I : Type) (_ : Fintype I)
      (w : I → ℝ) (C : I → E → Bool) (D : I → Bool) (M : I → Trim.Rows),
      Rotor G L s t f a b R ∧ Ledger G s t a b R I w C D ∧
      (∀ i, M i ∈ initial (W,coords e s,coords e t)) ∧
      ∀ i, back e (M i) = matrix a b (copies R (C i)) := by
  have hb := basis e G hg hd hst hs
  obtain ⟨I,i,w,C,D,M,hh,hm,hr⟩ := certified (address e G) hb
  refine ⟨_,_,_,_,I,i,w,C,D,fun j => Basic.convertRows (ofSimpleGraph (G.comap e)) (M j),
    orient (address e G) hb,hh,?_,fun j => (read_row e G (M j)).trans (hr j)⟩
  intro j
  unfold initial Basic.query
  simp only [Unlock.graph_eq hW]
  exact List.mem_map.mpr ⟨_,hm j,rfl⟩

end Poly.Unlock.RedTwin
