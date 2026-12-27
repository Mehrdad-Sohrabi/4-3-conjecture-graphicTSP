import Poly.SortedAutomatic
import Poly.MarkOutcomes

/-! # Constructive pricing on the circuit and order branches -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


def served (j : Job) := recipe j (layout j)
def schedules (p : Input) := (pieces p.2).map fun r => served (p,r)
def directRows := Outer.Direct.choices (plans schedules)

theorem directRows_time : ComputableInPolyTime directRows EI encMasks :=
  choices_time (plans_time (mapWithInput (f:=fun p r => served (p,r)) (pieces_time (snd _ _))
    (recipe_time.comp (id'.prod layout_time))))

def Resolved (C : Cover G) (d : Record) :=
  ∃ r : C.Piece, ∀ k, ¬ Leaves d C (layout (job d C r)) r k

theorem regular (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hr : ∃ r, Regular C r) : Resolved C d := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨X,hw,hx⟩ := layout_grouped h hg hn r
  exact ⟨r,regular_empty hg (show Normal X r from hx) h hw hr⟩

theorem supplied (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hs : Resolved C d) : Bounds C (directRows (graphInput G,d)) := by
  obtain ⟨r,hs⟩ := hs
  obtain ⟨X,hw,hx⟩ := layout_grouped h hg hn r
  have hm : Normal X r := hx
  have ho := down hm.1 hm.2.1
  obtain ⟨P,hq,hp⟩ := local_plan h hw r
  obtain ⟨v,hv,hv'⟩ := anchored hg hm h hw hp
  choose R hr hmode using fun k => (hv' k).resolve_left (hs k)
  have ha := paid (s:=served (job d C r)) h (encoding h hw) (fun _ => rfl) hq
    (hp.safe ho (hm.plain_prices hg)) hr hmode (total_limit r)
  refine more ha ?_
  intro y hy
  unfold directRows Outer.Direct.choices
  simp only [mgraphOfInput_graphInput]
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,name_mem h r,rfl⟩,rfl⟩,hy⟩

end Poly.Layout.Physical
