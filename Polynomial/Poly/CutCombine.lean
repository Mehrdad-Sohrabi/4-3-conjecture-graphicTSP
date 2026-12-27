import Poly.CutTiny

/-! # Threading the physical splice identities through the list machine -/
namespace Poly.Cut
open GraphicTSP Finset Poly.Coupling Poly.Coupling.Source
open Poly.Coupling.Stack Poly.Coupling.Stack.Bits
variable {G : MGraph} {S : Ids} {n : ℕ}

def HubRule :=
  ∀ {G S b x}, Kernel G → Split G S → ¬pair G S → DegreeTwo (child G S b) x →
    read (List.range (front G S)) x = pairBits (omission (0,1) x)

def SpliceRule :=
  ∀ {G S x y}, Kernel G → Split G S → DegreeTwo (child G S true) x →
    DegreeTwo (child G S false) y →
    read (wire G S).1.2 x = read (wire G S).2 y →
    x.length = (child G S true).edges.length →
    let z := (op (wire G S)).splice (x,y)
    DegreeTwo G z ∧ cycles G z + (if pair G S then (if bit 0 x then 1 else 0) else 1) =
      cycles (child G S true) x + cycles (child G S false) y

structure Induction (G : MGraph) (a : Program) (k : ℕ) : Prop where
  bill : Charged (render a) G.edges.length G.card (cycles G) (2 * (k:ℚ))
  rows : ∀ z ∈ (run a).cells, DegreeTwo G z.value

variable {a b : Program} {u v : ℕ}

theorem hub_bits (hubRule : HubRule) (h : Kernel G) (hs : Split G S) (hn : ¬pair G S)
    {c : Bool} (hp : Induction (child G S c) a u) :
    Hub (run a) (child G S c).edges.length (List.range (front G S)) (omission (0,1)) := by
  refine ⟨⟨fun i => i.val,?_,?_⟩,fun z hz => hubRule h hs hn (hp.rows z hz)⟩
  · have hh : front G S = 3 := by
      simp only [Split,good,decide_eq_true_eq] at hs
      simp [pair] at hn
      simp [front,pair,hn]
      omega
    rw [hh];rfl
  intro i
  have h₁ := i.isLt
  have hh : front G S = 3 := by
    simp only [Split,good,decide_eq_true_eq] at hs
    simp [pair] at hn
    simp [front,pair,hn]
    omega
  rw [child_edges,hh]
  dsimp
  omega

theorem combine (hubRule : HubRule) (spliceRule : SpliceRule)
    (h : Kernel G) (hs : Split G S)
    (hl : Induction (child G S true) a u) (hr : Induction (child G S false) b v) :
    Induction G (Source.join a b (wire G S)) (u+v) := by
  obtain ⟨hl₀,_⟩ := hl.bill.sound
  obtain ⟨hr₀,_⟩ := hr.bill.sound
  have hL := (certified hl₀).2.1
  have hR := (certified hr₀).2.1
  obtain ⟨hw,hw',_,_⟩ := wire_ok hs
  let j := wire G S
  have hI : Interface j (run a) (run b) (child G S true).edges.length
      (child G S false).edges.length := by
    by_cases hp : pair G S
    · have hf : front G S = 1 := by simp [front,hp]
      exact .pair 0 0 (by rw [child_edges,hf];omega) (by rw [child_edges,hf];omega)
        (by simp [j,wire,hf]) (by simp [j,wire,hf])
    exact .triple _ _ (hub_bits hubRule h hs hp hl) (hub_bits hubRule h hs hp hr)
  have hb := hI.same hL hR
  have hh (z) (hz : z ∈ (terms j (run a) (run b)).cells) :
      DegreeTwo G ((op j).splice z.value) ∧
      cycles G ((op j).splice z.value) + (if pair G S then (if bit 0 z.value.1 then 1 else 0) else 1) =
        cycles (child G S true) z.value.1 + cycles (child G S false) z.value.2 := by
    obtain ⟨⟨p,hp,he⟩,⟨q,hq,hf⟩,hg⟩ := (correct hL.valid hR.valid hb).compatible z hz
    exact spliceRule h hs (he ▸ hl.rows p hp) (hf ▸ hr.rows q hq) (key_eq.mp hg)
      (he ▸ hL.width p hp)
  constructor
  · rw [render_join,Nat.cast_add,mul_add,← hw]
    by_cases hp : pair G S
    · have hf : front G S = 1 := by simp [front,hp]
      have ht := hs.shape
      have he : G.card = (child G S true).card + (child G S false).card := by omega
      rw [he]
      refine Charged.pair j hl.bill hr.bill (i:=0) (k:=0)
        (by rw [child_edges,hf];omega) (by rw [child_edges,hf];omega)
        (by simp [j,wire,hf]) (by simp [j,wire,hf]) hw' ?_
      intro z hz
      simpa only [hp,ite_true] using (hh z hz).2
    have hn : front G S = 3 := by
      have ht := hs
      simp only [Split,good,decide_eq_true_eq] at ht
      simp [pair] at hp
      simp [front,pair,hp]
      omega
    have ht := hs.shape
    refine Charged.triple j hl.bill hr.bill (by omega) (hub_bits hubRule h hs hp hl)
      (hub_bits hubRule h hs hp hr) hw' ?_
    intro z hz
    simpa only [hp,Bool.false_eq_true,ite_false,ite_true] using (hh z hz).2
  intro z hz
  change z ∈ (Bits.evaluate (render (Source.join a b j))).cells at hz
  rw [render_join,evaluate_concat hl₀ hr₀ hb] at hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  exact (hh y hy).1

end Poly.Cut
