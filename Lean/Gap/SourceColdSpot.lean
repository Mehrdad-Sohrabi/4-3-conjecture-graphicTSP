import Gap.SourceCold

/-! Residual structure when the order with one inactive replacement
fails. Every minimal shore away from both outlets must be inactive. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}

open Adaptive Shore
variable {q : V} {F : Finset V} {e : D} {act : V → Prop}

structure Obstacle (G : SimpleGraph V) (act : V → Prop) (p q : V) : Prop where
  core : ∃ Z, p ∉ Z ∧ q ∉ Z ∧ Quiet G act Z ∧ ¬ Start G act Z p q
  fixed : ¬ Removable G q
  high : ∀ i, Inner p q i → act i → (neigh G i).card = 3 ∧ ¬ Removable G i
  quiet : ∀ Z, p ∉ Z → q ∉ Z → MinimalShore G Z → ∀ v ∈ Z, ¬act v

theorem obstacle (hd : Subcubic G)
    (pair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ F, ∃ k ∈ F, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (active : ∀ i ∈ F, (neigh G i).card = 2 → act i)
    (dq : (neigh G q).card = 3) (hp : p ∉ Z) (hq : q ∉ Z) (hz : Quiet G act Z)
    (hn : ¬Start G act Z p q) : Obstacle G act p q := by
  obtain ⟨x,_⟩ := hz.terms
  have hb := hz.shore.base
  refine ⟨⟨Z,hp,hq,hz,hn⟩,fun hr => hn (Start.removable hz.shore ⟨_,x.property⟩ hd
    hp hq dq hr pair),?_,?_⟩

  · intro i hi he
    have hlo := hb {i} i (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (by simp [hi.1.symm])
    rw [Shore.singleton] at hlo
    have hhi : (neigh G i).card ≤ 3 := hd i
    have hi' : i ∉ Z := fun hh => hz.inactive _ hh he
    have h₂ : (neigh G i).card ≠ 2 := fun hh => hn (Start.low hb hi.1 hh he hi')
    have h₃ : (neigh G i).card = 3 := by omega
    exact ⟨h₃,fun hr => hn (Start.off hb hi.1 h₃ he hi' hr)⟩
  intro T ht _ hm i hi he
  obtain ⟨H,hh,hb,c,hc,h₂,he⟩ :=
    hm.localize hd (fun j _ => pair j) (fun j _ => active j) ⟨_,hi,he⟩
  exact hn ⟨H,hh.1,hb,c,h₂,ne_of_mem_of_not_mem hc ht,fun _ => he,
    fun h => (hz.inactive c h he).elim⟩

end Gap.Source
