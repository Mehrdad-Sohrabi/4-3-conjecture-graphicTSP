import Poly.WideCore

/-! # Common-law local prices for direct, switched and terminal members -/
namespace Poly.Weave.Wide
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts

variable {I : Type} [Fintype I] {p : I → ℝ} {x : I → List Bool} {v : Fin n}
  {U tags : List ℕ} {A : Outer.Table} {q : ℝ}

def Price (f : Desk → Station) (X : Wiring C.packing G) (v : Fin n) (d : Record) (w : Solution)
    (U tags : List ℕ) (k : C.Piece) (p : I → ℝ) (x : I → List Bool)
    (B : I → X.Wire → Bool) (q : ℝ) :=
  if name d C k ∈ tags then
    Earns G (fiber k) v X.level (fun i => Hybrid.shared ((graphInput G,d),v.val) w (x i))
      p (f (((graphInput G,d),w),name d C k)) q
  else Hybrid.DirectPrice X v d U k p B q

theorem local_price (f : Desk → Station) (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Accounts.Law X.a X.b p (Hybrid.flags h hw x))
    (he : (f (((graphInput G,d),w),name d C k)).1.1.verts = vertices d (name d C k))
    (hr : Price f X v d w U tags k p x (Hybrid.flags h hw x) q) :
    Hybrid.Priced X v k p (fun i => Hybrid.shared ((graphInput G,d),v.val) w (x i))
      (vertices d (name d C k)) (fun i => entry f ((graphInput G,d),v.val) w
        ((graph (graphInput G,d) w.1,A),U) tags (x i) (name d C k)) q := by
  unfold Price at hr
  by_cases hk : name d C k ∈ tags
  · rw [ite_eq_left hk] at hr
    obtain ⟨hs,hf⟩ := vertex_spec h k
    simp only [entry,List.contains_iff_mem,hk,ite_true,order_eq h]
    rw [← he]
    apply Hybrid.price_table hz.pos _ hr
    intro i
    rw [he]
    refine ⟨hs,hf,rfl,ranks_eq h hw,?_⟩
    intro a ha b hb
    unfold Wiring.level
    rw [mem_fiber.mp ha,mem_fiber.mp hb]
  rw [ite_eq_right hk] at hr
  obtain ⟨R,hR,M,hl,hp,hc⟩ := hr
  refine ⟨M,?_,?_,hc⟩
  · intro i
    exact feasible_of_local ((addressed h hw ho).tracks (x i)) (vertex_spec h k).2
      (fun _ => rfl) (fun a _ => hz.even i a) hR (hl i)
  intro i a b
  simp only [entry,compile,List.contains_iff_mem,hk,ite_false]
  rw [Hybrid.read_copies h hw ho]
  exact hp i a b

theorem mixed_rows (f : Desk → Station) (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hz : Accounts.Law X.a X.b p (Hybrid.flags h hw x)) (fee : C.Piece → ℝ)
    (he : ∀ k, (f (((graphInput G,d),w),name d C k)).1.1.verts = vertices d (name d C k))
    (ht : ∀ k, Price f X v d w U tags k p x (Hybrid.flags h hw x) (fee k))
    (hc : ∑ k, fee k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect) {Y : Masks}
    (hm : ∀ i, output f ((graphInput G,d),v.val) w ((graph (graphInput G,d) w.1,A),U)
      tags (x i) ∈ Y) : Bounds C Y := by
  let j : Job := ((graphInput G,d),v.val)
  let s : Script := ((graph (graphInput G,d) w.1,A),U)
  refine Hybrid.price_sum (X:=X) (v:=v) (u:=fun i => Hybrid.shared j w (x i))
    (f:=fun i => entry f j w s tags (x i)) (cost:=fee)
    h hz.pos hz.prob (fun i => ((addressed h hw ho).tracks (x i)).1) ?_
    (fun k => local_price (A:=A) f h hw ho hz (he k) (ht k)) hc
  intro i
  have hi := hm i
  unfold output at hi
  rw [mgraphOfInput_graphInput] at hi
  exact hi

theorem of_modes (f : Desk → Station) (h : Recorded d C) (hw : Written d C X w) (v : Fin n)
    (U tags : List ℕ) {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
    (hz : Outer.Bundled (encoding h hw) P l) (fee : C.Piece → ℝ)
    (ht : ∀ k, if name d C k ∈ tags then
      Earns G (fiber k) v X.level (fun i => Hybrid.shared ((graphInput G,d),v.val) w (Hybrid.state l i))
        (weight l) (f (((graphInput G,d),w),name d C k)) (fee k)
      else ∃ R ⊆ ({v} : Finset (Fin n)), Mode d U X k R (fee k) P) :
    ∀ k, Price f X v d w U tags k (weight l) (Hybrid.state l) (Hybrid.flags h hw (Hybrid.state l)) (fee k) := by
  intro k
  specialize ht k
  unfold Price
  split
  next he => rw [ite_eq_left he] at ht; exact ht
  next he =>
    rw [ite_eq_right he] at ht
    obtain ⟨R,hR,hM⟩ := ht
    exact ⟨R,hR,hM.valid (weight l) ((encoding h hw).row l)
      ((order_independent X).symm.law hz.accounts) hz.positive (hz.equipped (fiber k))⟩

theorem bounds (f : Desk → Station) (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (v : Fin n) {l : Coupling.Law (List Bool)} (U tags : List ℕ) {P : Fin n → Finset X.Wire}
    (hz : Outer.Bundled (encoding h hw) P l)
    (fee : C.Piece → ℝ)
    (ht : ∀ k, if name d C k ∈ tags then
            Earns G (fiber k) v X.level (fun i => Hybrid.shared ((graphInput G,d),v.val) w (Hybrid.state l i))
              (weight l) (f (((graphInput G,d),w),name d C k)) (fee k)
          else ∃ R ⊆ ({v} : Finset (Fin n)), Mode d U X k R (fee k) P)
    (hc : ∑ k, fee k ≤ 4 * ((n:ℝ) - 1) + 2 * C.defect)
    (he : ∀ k, (f (((graphInput G,d),w),name d C k)).1.1.verts = vertices d (name d C k)) :
    Bounds C (run f ((graphInput G,d),v.val) w l U tags) := by
  have ha : Accounts.Law X.a X.b (weight l) (Hybrid.flags h hw (Hybrid.state l)) :=
    (order_independent X).symm.law hz.accounts
  have hp := of_modes f h hw v U tags hz fee ht
  refine mixed_rows (A:=[]) f h hw ho ha fee he hp hc ?_
  exact fun i => List.mem_map.mpr ⟨_,l.cells.get_mem i,rfl⟩

end Poly.Weave.Wide
