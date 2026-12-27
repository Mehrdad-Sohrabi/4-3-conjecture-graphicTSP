import Poly.DispatchNames
import Poly.DispatchOrdinary
import Poly.PlainCharge

/-! # Recording the optional new contact and transferring its credit -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP Finset Gap.Ear Gap.Ear.Wiring
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o x : C.Piece} {s : List ℕ} {b : Bank} {p : State} {z : Pair}
  {g : C.Piece → C.Piece} {side : Edge C.packing G → Bool}
  {q : ↥(partSet d C (center p))} {w : Plain.Output}
  {A : Course C.exterior (partSet d C (parcel p)) (partSet d C (center p)) side q}

theorem empty_register (p : State) (b : Bank) : register p (0,0) b = b := by
  simp [register]

theorem singleton_sites (h : Recorded d C) {u : C.Piece}
    (hq : w.1 = name d C u + 2) (hr : w.2.2.1 = []) :
    partSet d C (emit d w).1 = {u} := by
  ext i
  rw [partSet,in_decode]
  change name d C i ∈ sites w ↔ _
  simp [sites,hr,hq,(name_inj h).eq_iff]

theorem ordinary_outcome (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (ha : Active d C o s)
    (hp : p = task (job d C o) s)
    (hf : Framed z d C o x s (stage z p)) (hz : z = ask d b (parcel p))
    (hm : (marks (stage z p)).isEmpty = true)
    (hw : Plain.Answer z d C (stage z p) w) :
    Outcome d C o s b (emit d w) := by
  obtain ⟨g,hb,_⟩ := hf.center
  have h₀ : p.1 = (graphInput G,d) := by rw [hp];rfl
  have ht : parcel p ⊆ pieces d := by
    rw [hp]
    exact List.Subset.trans component_sub ha.1
  have ho : Ordinary C o (partSet d C s) (partSet d C (parcel p)) (partSet d C (center p)) g := by
    refine ⟨hf.privateSet,hb,mt in_decode.mp ha.2.1,ha.2.2.1,ha.2.2.2,?_⟩
    intro i hi hr
    have hm' := (mark_idx h hf (Layer.node ⟨i,hi⟩)).mpr ⟨⟨i,hi⟩,rfl,hr⟩
    rw [List.isEmpty_iff.mp hm] at hm'
    exact List.not_mem_nil hm'
  have he : book d C b (partSet d C (parcel p)) = divide z d G C (parcel p) := by
    rw [book_get h,hz]
  unfold Outcome
  dsimp only
  rw [← hp]
  rcases hw with ⟨u,R,hq,hl,hc⟩|⟨u,B,hk,hd,h3,hf',hi,hc,hr,hq,he',h0,hB⟩
  · obtain ⟨hu,hc'⟩ := Plain.charge (p:=p) (A:=R) h hg hn h₀ ht hb b hc
    refine ⟨R.labels,run_labels (A:=R) (w:=w) hl,?_⟩
    rw [run_sites (A:=R) (w:=w) h hq hl]
    exact ho.course he R hu hc' (run_rank (A:=R) (w:=w) h hq hl)
  refine ⟨B,?_,?_⟩
  · simpa only [emit,he',List.append_nil] using hB
  rw [singleton_sites (w:=w) h hq he',← hk]
  have hnew : register p (emit d w).2.2.2 b = b := by
    change register p w.2.2.2 b = b
    rw [h0,empty_register]
  rw [hnew]
  exact ho.spokes he hk hd h3 hf' hi hc hr _

end Poly.Layout.Dispatch
