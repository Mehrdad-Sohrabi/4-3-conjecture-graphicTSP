import Poly.OuterDirectCircuit
import Poly.OuterDirectLayout
import Poly.OuterDirectSites
import Poly.OuterDirectPoints

/-! # The local certificate for a prescribed set of ordinary circuits

A script gives only an oriented edge list, bundle requests, and the names
of the switched members. The tape routine computes the internal labels,
performs each switch on the actual sampled row, and reads all physical
parities. All numerical budgets and reservations are proof data.
-/
namespace Poly.Outer.Direct
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Assembly Gap.Accounts Poly.Block Poly.Block.Matrix Poly.Repair
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
    {d : Trim.Record} {s : Script} {U : List ℕ} {k : C.Piece}

theorem family_off (h : Layout.name d C k ∉ U) (e : X.Wire) (he : X.a e ∈ fiber k) :
    family d X U e = ∅ := by
  have hk : C.owner (X.a e) = k := mem_fiber.mp he
  simp [family,hk,h]

theorem family_on (h : Layout.name d C k ∈ U) :
    SwitchAt X.a X.b (fiber k) (family d X U) := by
  intro e he
  have hk : C.owner (X.a e) = k := mem_fiber.mp he
  simp only [family,hk,h,true_and,mem_fiber]
  rfl

def Circuit (X : Wiring C.packing G) (k : C.Piece) (R : Finset (Fin n))
    (c : ℝ) (P : Fin n → Finset X.Wire) : Prop :=
  X.Down k ∧ (∀ v ∈ fiber k, (X.insideAt k v).card = 2) ∧ 4 ≤ (fiber k).card ∧
    ∃ r : X.Wire → Bool, (Disjoint (fiber k) R → Escape X.a X.b (fiber k) P r) ∧
    4 * (((fiber k).card : ℝ) - 1) + ∑ e ∈ X.outs k, Labelled.price r e ≤ c

def Mode (d : Trim.Record) (U : List ℕ) (X : Wiring C.packing G) (k : C.Piece)
    (R : Finset (Fin n)) (c : ℝ) (P : Fin n → Finset X.Wire) : Prop :=
  if Layout.name d C k ∈ U then Circuit X k R c P else Rule G X.a X.b (fiber k) R X.level c P

theorem Mode.valid {R : Finset (Fin n)} {c : ℝ} {P : Fin n → Finset X.Wire}
    (h : Mode d U X k R c P) :
    Modified G X.a X.b (fiber k) R X.level c P (swap (family d X U)) := by
  unfold Mode at h
  split at h
  · rename_i hm
    obtain ⟨ho,hi,hn,r,he,hl⟩ := h
    exact Modified.mono (circuit (family_on hm) ho hi hn r he) hl
  rename_i hh
  exact h.keep (family_off hh)

def Installed (C : Cover G) (d : Trim.Record) (s : Script) : Prop :=
  ∃ (X : Wiring C.packing G) (z : Outer.Encoding X.a X.b s.1.1) (P : Fin n → Finset X.Wire)
    (v : Fin n) (roots : C.Piece → Finset (Fin n)) (budget : C.Piece → ℝ),
    (∀ i, z.name i = i.val) ∧ Outer.Requests z s.1.2 P ∧ Bundle P X.a X.b ∧
    (∀ k, roots k ⊆ {v}) ∧ (∀ k, Mode d s.2 X k (roots k) (budget k) P) ∧
    ∑ k, budget k ≤ 4 * ((n : ℝ) - 1) + 2 * C.defect

theorem Installed.mixed (h : Installed C d s) (hd : Trim.Recorded d C) :
    Mixed C (compile d s) := by
  obtain ⟨X,z,P,v,roots,c,hz,hr,hp,hv,hm,hcost⟩ := h
  exact ⟨X,z,P,family d X s.2,v,roots,c,hz,hr,hp,table_descent hd hz s.2,
    hv,fun k => (hm k).valid,hcost⟩

theorem Installed.bounds (h : Installed C d s) (hd : Trim.Recorded d C) :
    Bounds C (switched (ofSimpleGraph G) (compile d s)) := (h.mixed hd).bounds

def Presents (f : Instance → List Script) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
    ∀ C : Cover G, ∀ d, Trim.Recorded d C → ∃ s ∈ f (graphInput G,d), Installed C d s

theorem Presents.provides {f : Instance → List Script} (h : Presents f) :
    Provides (plans f) := by
  intro n G hg hn C d hd
  obtain ⟨s,hs,hh⟩ := h hg hn C d hd
  exact ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,hh.mixed hd⟩

theorem script_supplies {f : Instance → List Script} (h : Presents f) :
    Supplies (choices (plans f)) := mixed_supplies h.provides

theorem script_solve {f : Instance → List Script}
    (hf : ComputableInPolyTime f encInstance (encList encScript)) (h : Presents f) :
    Solves (tour (Matrix.select (solver (choices (plans f))))) :=
  mixed_solve (plans_time hf) h.provides

end Poly.Outer.Direct
