import Poly.WeaveTerminal

/-! # Suppression-aware terminal tables

Both tables can be offered without deciding their kernel hypotheses.
The local filter discards invalid offers, including any defaults.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling.Physical Gap.Labelled
variable {H : MGraph} {x : List ℕ} {σ : Type} {T : σ → ℕ → ℕ} {w : Witness σ}
open Poly.Coupling Poly.Coupling.Source Poly.Coupling.Stack.Bits

abbrev Station := Suppress.Triple × (ℕ × ℕ) × Rows
abbrev ES := encPair Suppress.encTriple (encPair (encPair encUnary encUnary) ER)

def tables (u : Station) : Rows :=
  let a := (Suppress.duo (u.1.1,u.1.2.1,u.1.2.2.1)).getD ((false,[]),(true,[]))
  let b := (Suppress.three u.1).getD ((0,[]),(1,[]),(2,[]))
  a.1.2 :: a.2.2 :: b.1.2 :: b.2.1.2 :: b.2.2.2 :: u.2.2

theorem tables_time : ComputableInPolyTime tables ES ER := by
  have z := fst Suppress.encTriple (encPair (encPair encUnary encUnary) ER)
  have a := optionGetDWithInput (Suppress.duo_time.comp
    (z.fst'.prod (z.snd'.fst'.prod z.snd'.snd'.fst'))) (const ((false,[]),(true,[])))
  have b := optionGetDWithInput (Suppress.three_time.comp z)
    (const ((0,[]),(1,[]),(2,[])))
  have tail := (snd Suppress.encTriple (encPair (encPair encUnary encUnary) ER)).snd'
  exact cons' a.fst'.snd' (cons' a.snd'.snd' (cons' b.fst'.snd'
    (cons' b.snd'.fst'.snd' (cons' b.snd'.snd'.snd' tail))))

variable {u : Station} {X : Finset ℕ}

abbrev duoKernel (u : Station) :=
  addEdge (Suppress.core u.1.1 [u.1.2.1,u.1.2.2.1]) u.1.2.1 u.1.2.2.1

abbrev trioKernel (u : Station) :=
  star (Suppress.core u.1.1 [u.1.2.1,u.1.2.2.1,u.1.2.2.2]) (Suppress.fresh u.1.1)
    u.1.2.1 u.1.2.2.1 u.1.2.2.2

abbrev twoNeed (u : Station) := fun i => terminals i u.1.2.1 u.1.2.2.1
abbrev threeNeed (u : Station) := trioT u.1.2.1 u.1.2.2.1 u.1.2.2.2

theorem two_table (hw : u.1.1.WF) (hc : u.1.1.IsConnected)
    (hJ : Cut.Kernel (duoKernel u)) (hb : Cut.Block (duoKernel u) X) :
    ∃ W : Bool → List ℕ,
      (∀ i, W i ∈ tables u) ∧ (∀ i, Accept u.1.1 (twoNeed u) (i,W i)) ∧
      (W false).sum + 2*(W true).sum + 6 ≤ 4*u.1.1.card := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩,he,hi,hj,ha,hb,hc⟩ := Suppress.duo_computed hw hc hJ hb
  change i = false at hi
  change j = true at hj
  subst i j
  refine ⟨fun z => if z then b else a,?_,?_,hc⟩
  · intro z; cases z <;> simp [tables,he]
  intro z; cases z
  · exact ha
  exact hb

theorem three_table (hw : u.1.1.WF) (hc : u.1.1.IsConnected)
    (hJ : Cut.Kernel (trioKernel u)) (hb : Cut.Block (trioKernel u) X) :
    ∃ W : Fin 3 → List ℕ,
      (∀ i, W i ∈ tables u) ∧ (∀ i, Accept u.1.1 (threeNeed u) (i,W i)) ∧
      (W 0).sum + (W 1).sum + (W 2).sum + 6 ≤ 4*u.1.1.card := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩,⟨k,c⟩,he,hi,hj,hk,ha,hb,hc,ht⟩ := Suppress.three_computed hw hc hJ hb
  change i = 0 at hi
  change j = 1 at hj
  change k = 2 at hk
  subst i j k
  refine ⟨![a,b,c],?_,?_,ht⟩
  · intro z; fin_cases z <;> simp [tables,he]
  intro z; fin_cases z
  · exact ha
  · exact hb
  exact hc

end Poly.Weave
