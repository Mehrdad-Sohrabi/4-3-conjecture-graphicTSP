import Poly.SuppressPrice

/-! # Terminal compression with no positional input -/
namespace Poly.Suppress
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Coupling Coupling.Stack Coupling.Stack.Bits Coupling.Source Coupling.Physical

abbrev Triple := MGraph × ℕ × ℕ × ℕ
abbrev encTriple := encPair encMGraph (encPair encUnary (encPair encUnary encUnary))

def fresh (G : MGraph) := (encMGraph G).length + 1

theorem fresh_out (G : MGraph) : fresh G ∉ G.verts :=
  fun h => Nat.not_succ_le_self _ (le_length_of_mem_verts h)

def three (a : Triple) := trio (a.1,(fresh a.1,a.2.1),a.2.2)

theorem three_time : ComputableInPolyTime three encTriple (encHub encThree) := by
  have hg := fst encMGraph (encPair encUnary (encPair encUnary encUnary))
  have hp := snd encMGraph (encPair encUnary (encPair encUnary encUnary))
  have hv := unary_add' ((encoding_length encMGraph).comp hg) (const 1)
  exact trio_time.comp (hg.prod ((hv.prod hp.fst').prod hp.snd'))

theorem three_machine : RunsInPolyTime encTriple (encHub encThree) three :=
  runsInPolyTime_of_computableInPolyTime three_time

variable {G : MGraph} {p q t : ℕ} {X : Finset ℕ}

def core (G : MGraph) (T : List ℕ) := (reduce (G,T)).1

theorem duo_computed (hG : G.WF) (hc : G.IsConnected)
    (hJ : Cut.Kernel (addEdge (core G [p,q]) p q))
    (hb : Cut.Block (addEdge (core G [p,q]) p q) X) :
    ∃ a b, duo (G,p,q) = some (a,b) ∧ a.1 = false ∧ b.1 = true ∧
      Accept G (fun i => terminals i p q) a ∧ Accept G (fun i => terminals i p q) b ∧
      a.2.sum + 2*b.2.sum + 6 ≤ 4*G.card :=
  price_two hG hc (trace hG [p,q]) hJ hb

theorem three_computed (hG : G.WF) (hc : G.IsConnected)
    (hJ : Cut.Kernel (Source.star (core G [p,q,t]) (fresh G) p q t))
    (hb : Cut.Block (Source.star (core G [p,q,t]) (fresh G) p q t) X) :
    ∃ a b c, three (G,p,q,t) = some (a,b,c) ∧ a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧
      Accept G (trioT p q t) a ∧ Accept G (trioT p q t) b ∧ Accept G (trioT p q t) c ∧
      a.2.sum + b.2.sum + c.2.sum + 6 ≤ 4*G.card :=
  price_three hG hc (trace hG [p,q,t]) hJ hb

end Poly.Suppress
