import Poly.RedTwinReserve

/-! # Testing all pairs of incidence slots at the cubic source -/
namespace Poly.Unlock.RedTwin
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Coupling Poly.Coupling.Source Poly.Coupling.Stack Poly.Coupling.Machine
open Poly.Unlock.Seam Poly.Unlock.Order

abbrev Slots := ℕ × ℕ
abbrev ES := encPair encUnary encUnary
abbrev Request := Duo × Slots
abbrev EQ := encPair encDuo ES

def requests (x : ℕ) (j : Slots) : Outer.Table :=
  (List.range (x+1)).map fun v => if v = x then [j.1, j.2] else []

def query (r : Request) : Outer.Input := (host r.1,requests r.1.2.1 r.2)
def draw (r : Request) := (Outer.joint (query r)).cells.map fun z => draft r.1 z.value
def pairs (r : Duo) := (List.range (host r).edges.length).flatMap fun i =>
  (List.range (host r).edges.length).map fun j => (i,j)
def all (r : Duo) := (pairs r).flatMap fun j => draw (r,j)
def initial (r : Route) := (all (Basic.query r)).map (Basic.convertRows (Basic.query r).1)
def menus := Patches.via initial
def run (r : Route) := Patches.solve (r,menus r)

theorem query_time : ComputableInPolyTime query EQ Outer.encInput := by
  refine (host_time.comp (fst _ _)).prod ?_
  unfold requests ES encDuo Outer.encTable Bits.I
  polytime

theorem draw_by {p : Request → Law Bits.Vector} (hp : ComputableInPolyTime p EQ (Machine.encLaw Bits.E)) :
    ComputableInPolyTime (fun r : Request => (p r).cells.map fun z => draft r.1 z.value) EQ Order.EL := by
  refine mapWithInput (f:=fun (r : Request) (z : Cell Bits.Vector) => draft r.1 z.value)
    (cells_time hp) ?_
  exact draft_time.comp ((fst EQ (Machine.encCell Bits.E)).fst'.prod (value_time (snd _ _)))

theorem draw_time : ComputableInPolyTime draw EQ Order.EL :=
  draw_by (Outer.joint_time.comp query_time)

theorem pairs_time : ComputableInPolyTime pairs encDuo (encList ES) := by
  unfold pairs host addEdge encDuo ES
  polytime

theorem all_time : ComputableInPolyTime all encDuo Order.EL :=
  flatMapWithInput (f:=fun r j => draw (r,j)) pairs_time draw_time

theorem initial_time : ComputableInPolyTime initial ERoute (encList Trim.ER) :=
  (Patches.rows_by_time all_time).comp Basic.query_time

theorem menus_time : ComputableInPolyTime menus ERoute (encList Trim.ER) :=
  Patches.menus_by_time (g:=initial) initial_time

theorem run_time : ComputableInPolyTime run ERoute Trim.EP :=
  Patches.solve_time.comp (id'.prod menus_time)

end Poly.Unlock.RedTwin
