import Poly.SuppressMenu
/-! # The polynomial subcubic tour bound -/
namespace Poly.Suppress
open GraphicTSP GraphicTSP.MGraph GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime
open Coupling Coupling.Machine Coupling.Stack Coupling.Stack.Bits Coupling.Physical
open Finset

variable {G H : MGraph} {r : List ℕ}

theorem cost_on_core (hw : G.WF) (hc : G.IsConnected) (h : Trace G (H,r))
    (hk : Cut.Kernel H) :
    let p := Source.evaluate H
    3 * p.mean (fun z => ((G.tourOfCover (Bits.read r z)).sum : ℚ)) + 2 +
      potential H.card p (Source.cycles H) = 4*G.card := by
  let p := Source.evaluate H
  have hu := Cut.induction_spec hk
  have hp : BitLaw p H.edges.length := (certified hu.bill.sound.1).2.1
  have hn : 1 ≤ G.card := (show 1 ≤ 2 by decide).trans (hk.order.trans h.card)
  have he : p.mean (fun z => ((G.tourOfCover (Bits.read r z)).sum : ℚ) +
      singles G (Bits.read r z) + 2) =
      p.mean (fun z => (Source.cycles H z : ℚ) + Source.cycles H z + G.card + G.card) := by
    apply Law.mean_congr
    intro z hz
    have hr := h.rank _ (hp.width z hz)
    have hs : singles H z.value = H.card := Cubic.size_factor hk.wf (hu.rows _ hz)
    have hh := cost_formula hw hc hn (true,Bits.read r z.value)
    change (G.tourOfCover (Bits.read r z.value)).sum + 2 = singles G (Bits.read r z.value) +
      2 * Source.components G (Bits.read r z.value) at hh
    dsimp only [rankSum] at hr
    change singles G (Bits.read r z.value) + Source.components G (Bits.read r z.value) + H.card =
      singles H z.value + Source.cycles H z.value + G.card at hr
    norm_cast
    omega
  have hm := mean_singles G hp (r:=r) h.width h.address
  simp only [Law.mean_add,hp.valid.mean_const,hm] at he
  have hd : (G.edges.length : ℚ) + H.card = H.edges.length + (G.card : ℚ) :=
    by exact_mod_cast (show G.edges.length + H.card = H.edges.length + G.card from h.diff)
  have hu' : (H.card : ℚ)*3 = 2*H.edges.length := by exact_mod_cast hk.edges
  dsimp only
  unfold p at he
  unfold potential
  linarith

theorem simple_large (hk : Cut.Kernel H) (hs : H.IsSimple) : 4 ≤ H.card := by
  have ho := hk.order
  have hh := hk.edges
  by_contra! hn
  have hc : H.verts.toFinset.card = 2 := by
    rw [List.toFinset_card_of_nodup hk.wf.nodup]
    change H.card = 2
    omega
  have hd := Cut.two_internal hs hc
  simp only [List.mem_toFinset,hk.wf.fst_mem,hk.wf.snd_mem,and_self,
    Finset.filter_true,card_univ,Fintype.card_fin] at hd
  omega

theorem above_mean (hw : G.WF) (hc : G.IsConnected) (hk : Cut.Kernel (core G [])) :
    3 * ((best G).sum : ℚ) + 2 +
      potential (core G []).card (Source.evaluate (core G [])) (Source.cycles (core G [])) ≤
      4 * G.card := by
  have h : Trace G (core G [],routes G) := trace hw []
  let H := core G []
  let p := Source.evaluate H
  have hp := (certified (Cut.induction_spec hk).bill.sound.1).2.1
  have ha : ((best G).sum : ℚ) ≤ p.mean (fun z => ((G.tourOfCover (Bits.read (routes G) z)).sum : ℚ)) := by
    rw [← hp.valid.mean_const ((best G).sum : ℚ)]
    apply Law.mean_mono
    intro z hz
    apply Nat.cast_le.mpr
    apply (pick_spec hw hc (menu G)).2
    apply List.mem_cons_of_mem
    apply List.mem_filter.mpr
    exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩),
      (isTourB_iff hw _).mpr (admissible hw hc h hk z hz)⟩
  have hx := cost_on_core hw hc h hk
  dsimp only at hx
  unfold p H at ha
  linarith

theorem estimate (hw : G.WF) (hb : G.IsBridgeless) (hd : ∀ v ∈ G.verts, G.deg v ≤ 3)
    (hn : 4 ≤ G.card) :
    G.IsTour (G.mult (best G)) ∧ 3 * (best G).sum + 2 ≤ 4 * G.card ∧
    ((core G []).IsSimple ∨ ¬ (∃ v ∈ G.verts, G.deg v = 3) →
      3 * (best G).sum + 4 ≤ 4 * G.card) := by
  refine ⟨(pick_spec hw hb.1 (menu G)).1,?_⟩
  by_cases hx : ∃ v ∈ G.verts, G.deg v = 3
  · have hk := cubic_core hw hb hd hx
    have hh := above_mean hw hb.1 hk
    have hl := Cut.evaluate_spec Cut.hub_rule Cut.splice_rule hk
    have hp := hl.2.2.2
    have hx' : (0:ℚ) ≤ Cut.largeCount (Cut.tree (core G [])) := by positivity
    constructor
    · exact_mod_cast (show 3 * ((best G).sum : ℚ) + 2 ≤ 4 * G.card by linarith)
    intro h
    have hs := h.resolve_right (not_not.mpr hx)
    have hi := Cut.simple_credit hk hs (simple_large hk hs)
    exact_mod_cast (show 3 * ((best G).sum : ℚ) + 4 ≤ 4 * G.card by linarith)
  have hg : Body G := ⟨hw,Cut.from_bridgeless hb,hd,by omega⟩
  have hi := by_cycle hw hb.1 (fun v hv => by
    have h₁ := hg.low hv
    have h₂ := hd v hv
    have h₃ : G.deg v ≠ 3 := fun he => hx ⟨v,hv,he⟩
    omega)
  exact ⟨by omega,fun _ => by omega⟩

end Poly.Suppress
