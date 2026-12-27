import Poly.CycleRunSpoke
/-! # Applying the computed trio table before adding any additional pair rows -/
namespace Poly.CycleRun
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Poly.Weave Poly.Weave.Hybrid
variable {I : Type} [Fintype I] {μ : I → ℝ} {z : I → Common} {F : Fin n → ℕ}
  {S : Finset (Fin n)} {p : Layout.Input} {v : Fin n} {i : ℕ} {t : Trio} {q : ℝ}


theorem enlarge_rows (u : Station) (B : Trim.Pair) :
    tables u ⊆ tables (Unlock.Register.register u B) := by
  intro x h
  simp only [tables,Unlock.Register.register,List.mem_cons] at *
  rcases h with a|a|a|a|a|a
  · exact Or.inl a
  · exact Or.inr (.inl a)
  · exact Or.inr (.inr (.inl a))
  · exact Or.inr (.inr (.inr (.inl a)))
  · exact Or.inr (.inr (.inr (.inr (.inl a))))
  exact Or.inr (.inr (.inr (.inr (.inr (.inr (.inr a))))))

theorem accepted (ht : t ∈ trials (vertices p.2 i))
    (hx : Earns G S v F z μ (install p w i t) q) :
    Earns G S v F z μ (station p w i) q := by
  exact Earns.registered (p:=p) (w:=w) (i:=i) (t:=t) ht (Earns.enlarge (v:=prep p w i t) hx rfl rfl
    (enlarge_rows (install p w i t) (Unlock.Seam.whole (Unlock.Register.question (packing p.2,install p w i t)))))

theorem installed_kernel {a b c : ↥(fiber k)} (h : Recorded d C) (ho : C.Ordinary k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let J := trioKernel (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))
    Cut.Kernel J ∧ Cut.Block J {a.val.val,b.val.val,c.val.val} := by
  exact three_hub (H:=cell d C k) (room_inside h k).wf (cell_strong h ho) (cell_degree h ho)
    ((mem_cell h k _).mpr (mem_fiber.mp a.property))
    ((mem_cell h k _).mpr (mem_fiber.mp b.property))
    ((mem_cell h k _).mpr (mem_fiber.mp c.property))
    (fun e => ab (Subtype.ext (Fin.ext e))) (fun e => ac (Subtype.ext (Fin.ext e)))
    (fun e => bc (Subtype.ext (Fin.ext e)))

variable {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)} {a b c : ↥(fiber k)}
set_option maxHeartbeats 400000 in
theorem trio_invoice_at (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l) (ord : C.Ordinary k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s : Idx l → Fin 3) (ht : ∀ j, (∑ i, if s i = j then weight l i else 0) = 1/3)
    (hp : ∀ i, ∀ y ∈ fiber k, Even (threeNeed
      (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))
      (s i) y.val + Weave.exitsAt (rowAt G d w v l i).2.2 y.val))
    {fee : ℝ}
    (hf : ∑ i, weight l i * (3 * ((pay (rowAt G d w v l i)
      (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))).length : ℝ)) ≤ fee) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 6 + fee) := by
  let t : Trio := (a.val.val,b.val.val,c.val.val)
  let u := install (graphInput G,d) w (name d C k) t
  obtain ⟨hu,_⟩ := released h hw ho he hz t
  have hc : u.1.1.IsConnected :=
    (cell_strong h ord).connected (room_inside h k).wf (B:=∅) (by simp) (by simp)
  obtain ⟨hJ,hB⟩ := installed_kernel (w:=w) h ord ab ac bc
  have hi : t ∈ trials (vertices d (name d C k)) := installed
    ((mem_cell h k _).mpr (mem_fiber.mp a.property))
    ((mem_cell h k _).mpr (mem_fiber.mp b.property))
    ((mem_cell h k _).mpr (mem_fiber.mp c.property))
  have hcell : u.1.1.card = (fiber k).card := cell_size h k
  have hx := Earns.trio (u:=u) (r:=rowAt G d w v l) (weight:=weight l) hu hz.accounts.prob hc hJ hB s ht hp hf
  rw [hcell] at hx
  exact accepted (p:=(graphInput G,d)) (i:=name d C k) (w:=w) (t:=t) hi hx

theorem trio_invoice (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l) (ord : C.Ordinary k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s : Idx l → Fin 3) (ht : ∀ j, (∑ i, if s i = j then weight l i else 0) = 1/3)
    (hp : ∀ i, ∀ y ∈ fiber k, Even (threeNeed
      (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))
      (s i) y.val + Weave.exitsAt (rowAt G d w v l i).2.2 y.val)) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (4 * ((fiber k).card : ℝ) - 6 + toll X P v k) :=
  trio_invoice_at h hw ho he hz ord ab ac bc s ht hp
    (released h hw ho he hz (a.val.val,b.val.val,c.val.val)).2

theorem trio_invoice_only (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (he : v ∉ fiber k → X.Outlet k)
    (hz : Outer.Bundled (encoding h hw) P l) (ord : C.Ordinary k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s : Idx l → Fin 3) (ht : ∀ j, (∑ i, if s i = j then weight l i else 0) = 1/3)
    (hp : ∀ i, ∀ y ∈ fiber k, Even (threeNeed
      (install (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))
      (s i) y.val + Weave.exitsAt (rowAt G d w v l i).2.2 y.val))
    (hx : X.OnlyOut k) (h₃ : (X.outs k).card = 3) :
    Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
      (station (graphInput G,d) w (name d C k))
      (Wiring.base k) := by
  simpa only [sub_add_cancel,Wiring.base] using
    trio_invoice_at h hw ho he hz ord ab ac bc s ht hp
      (three_paid (v:=v) h hw ho hz hx h₃ (a.val.val,b.val.val,c.val.val))

end Poly.CycleRun
