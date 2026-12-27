import Poly.RedManyMenu
import Poly.InsideState

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Gap.Accounts Gap.Circle Gap.Missing
noncomputable section
private def mFlag (X : Wiring C.packing G) (k : C.Piece) (B : X.Wire → Bool) (x : Fin n) :=
  flag (X.insideAt k x) B

private theorem mFlag_true (B : X.Wire → Bool) (x : Fin n) :
    mFlag X k B x = true ↔ Odd (Accounts.marks X.a X.b (fiber k) B x) := by
  simp only [mFlag,flag,Accounts.marks,Wiring.insideAt,decide_eq_true_eq]

private theorem mFlag_law {I : Type} [Fintype I] {p : I → ℝ} {B : I → X.Wire → Bool}
    (h : Equipped (X.requestAt k) (fiber k) p B) {x} (hx : x ∈ activeVertices X k) :
    Circle.Marginal p (fun i => mFlag X k (B i) x) (2/3) := by
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  have hg := h.2 x hm
  unfold Wiring.requestAt at hg
  simp only [ite_eq_left he] at hg
  apply hg
  obtain ⟨e,_,_,_,hh,_⟩ := he
  exact ⟨_,of_decide_eq_true hh⟩

private theorem mFlag_sat {x y z : Fin n}
    (B : X.Wire → Bool) (hb : ∀ y, Even (Gap.Source.chosen X.a X.b B y))
    (hs : activeVertices X k = {x,y,z}) (hx : x ≠ y) (hz : x ≠ z) (hy : y ≠ z) :
    Saturated (mFlag X k B x) (mFlag X k B y) (mFlag X k B z) ∨
    (mFlag X k B x = false ∧ mFlag X k B y = false ∧ mFlag X k B z = false) := by
  have he : Even (Accounts.marks X.a X.b (fiber k) B x +
      (Accounts.marks X.a X.b (fiber k) B y + Accounts.marks X.a X.b (fiber k) B z)) := by
    apply tri_even _ hx hz hy (even_total (fun e => (X.physical e).ne))
    intro v hva hvb hvc
    apply X.quiet _ hb
    intro hv h
    have hi : v ∈ activeVertices X k := mem_filter.mpr ⟨hv,h⟩
    rw [hs,mem_insert,mem_insert,mem_singleton] at hi
    grind
  rw [Nat.even_add,Nat.even_add] at he
  have hh (v) := mFlag_true (k:=k) B v
  simp only [← Nat.not_even_iff_odd] at hh
  unfold Circle.Saturated
  cases ha : mFlag X k B x <;> cases hb' : mFlag X k B y <;> cases hc : mFlag X k B z <;>
    first | decide | (have := hh x;have := hh y;have := hh z;grind)

private theorem mFlag_odd {x y z : Fin n}
    (B : X.Wire → Bool) (hb : ∀ y, Even (Gap.Source.chosen X.a X.b B y))
    (hs : activeVertices X k = {x,y,z}) (t : Fin n) :
    Odd (Accounts.marks X.a X.b (fiber k) B t) ↔
      (t = x ∧ mFlag X k B x) ∨ (t = y ∧ mFlag X k B y) ∨ (t = z ∧ mFlag X k B z) := by
  simp_rw [mFlag_true]
  by_cases h : t ∈ activeVertices X k
  · rw [hs,mem_insert,mem_insert,mem_singleton] at h
    grind
  have hx : Even (Accounts.marks X.a X.b (fiber k) B t) :=
    X.quiet B hb _ (fun ht ha => h (mem_filter.mpr ⟨ht,ha⟩))
  rw [hs,mem_insert,mem_insert,mem_singleton] at h
  rw [← Nat.not_even_iff_odd]
  tauto

theorem many_three_inputs (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hs : (activeVertices X k).card = 3) (v : Fin n) :
    ∃ (a b c : Fin n) (s : Idx l → Fin 3),
      a ∈ activeVertices X k ∧ b ∈ activeVertices X k ∧ c ∈ activeVertices X k ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ j, (∑ i, if s i = j then weight l i else 0) = 1/3) ∧
      ∀ i, ∀ y ∈ fiber k, Even (threeNeed
        (install (graphInput G,d) w (name d C k) (a.val,b.val,c.val))
        (s i) y.val + Weave.exitsAt (rowAt G d w v l i).2.2 y.val) := by
  let B := (encoding h hw).row l
  have hb : Accounts.Law X.a X.b (weight l) B := (order_independent X).symm.law hz.accounts
  have he : Equipped (X.requestAt k) (fiber k) (weight l) B := by
    constructor
    · intro i y hy
      rw [← hi y hy]
      exact hz.hits i y
    intro y hy
    rw [← hi y hy]
    exact hz.frequencies y
  have hp (i : Idx l) : 0 < weight l i := by
    have h₁ := hz.bitLaw.valid.positive _ (l.cells.get_mem i)
    have h₂ := hz.bitLaw.valid.den_pos
    unfold weight
    positivity
  obtain ⟨x,y,z,hx,hz',hy,hh⟩ := card_eq_three.mp hs
  have mx : x ∈ activeVertices X k := by rw [hh];simp
  have my : y ∈ activeVertices X k := by rw [hh];simp
  have mz : z ∈ activeVertices X k := by rw [hh];simp
  obtain ⟨hsat,hm⟩ := three_saturated hp hb.prob
    (mFlag_law he mx) (mFlag_law he my) (mFlag_law he mz)
    (fun i => mFlag_sat (B i) (hb.even i) hh hx hz' hy)
  refine ⟨x,y,z,(fun i => omitted (mFlag X k (B i) x) (mFlag X k (B i) y)),
    mx,my,mz,hx,hz',hy,hm,?_⟩
  intro i t ht
  have ht' : Tracks X (fun e => B i (.inr e)) (rowAt G d w v l i).2.2 :=
    (addressed h hw ho).tracks (state l i)
  have hm' := ht'.marked (B:=B i) (fun _ => rfl) t ht (hb.even i t)
  refine Nat.even_add.mpr (Iff.trans ?_ (Nat.even_add.mp hm'))
  rw [← Nat.not_odd_iff_even,← Nat.not_odd_iff_even]
  exact not_congr ((trio_odd x y z t hx hz' hy _ _ _ (hsat i)).trans
    (mFlag_odd (B i) (hb.even i) hh t).symm)

end
end Poly.Layout.Physical
