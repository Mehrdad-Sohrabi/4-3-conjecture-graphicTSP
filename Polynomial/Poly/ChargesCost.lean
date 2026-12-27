import Poly.Charges

namespace Poly.Charges
open GraphicTSP Poly.Affine
variable {G : MGraph} {t : Table}

theorem identities (hf : fits G t) (b : List Bool) :
    actual t b = base t + G.wsum (pricesFor G t) (G.bits b) ∧
    budget t = 3 * base t + 2 * G.wsum (pricesFor G t) (fun _ => true) := by
  induction t with
  | nil => simp [actual,base,budget,MGraph.wsum,pricesFor,change]
  | cons p t ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun x hx => hf x (by simp [hx]))
    have hp := hf p List.mem_cons_self
    rw [wsum_cons p hp,wsum_cons p hp]
    have ha : actual (p::t) b = (if b.getD p.1 false then p.2.2 else p.2.1) + actual t b := by
      simp [actual]
    have hb : base (p::t) = p.2.1 + base t := by simp [base]
    have hc : budget (p::t) = (p.2.1 + 2*p.2.2) + budget t := by simp [budget]
    rw [ha,hb,hc,h₁,h₂]
    simp only [show G.bits b ⟨p.1,hp⟩ = b.getD p.1 false from rfl,ite_true]
    constructor
    · cases he : b.getD p.1 false <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring
    · ring

theorem select_spec (hw : G.WF) (hn : G.NoBridge) {D : List ℕ}
    (hd : ∀ v ∈ D, G.deg v = 3) (hf : fits G t) :
    let b := select (G,D,t)
    G.EvenOn D (G.bits b) ∧ 3 * actual t b ≤ budget t := by
  unfold select
  rw [build_eq]
  let b := chooseEven (G,D,List.ofFn (pricesFor G t))
  obtain ⟨h₁,h₂⟩ := chooseEven_spec hw hn (pricesFor G t) hd
  refine ⟨h₁,?_⟩
  rw [(identities hf b).1,(identities hf b).2]
  linarith

theorem append (s t : Table) (b : List Bool) :
    actual (s++t) b = actual s b + actual t b ∧ budget (s++t) = budget s + budget t := by
  simp [actual,budget]

def reserved (i : ℕ) : Item := (i,2,1)
def free (i : ℕ) : Item := (i,0,1)
def gate (i : ℕ) (a b : ℚ) : Item := (i,a,b)
def hub (i j k : ℕ) (ab ac bc : ℚ) : Table := [(i,bc,0),(j,ac,0),(k,ab,0)]

theorem local_budgets (i j k : ℕ) (a b c : ℚ) :
    budget [reserved i] = 4 ∧ budget [free i] = 2 ∧
    budget [gate i a b] = a + 2*b ∧ budget (hub i j k a b c) = a+b+c := by
  norm_num [budget,reserved,free,gate,hub]
  ring

end Poly.Charges
