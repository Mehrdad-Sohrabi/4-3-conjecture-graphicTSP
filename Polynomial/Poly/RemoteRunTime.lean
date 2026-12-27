import Poly.RemoteRunDefs

/-! # Turing machine times for the redirected graph and gate rows -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {α : Type} {e : α ↪ List Bool}
    {D : α → Record} {R T : α → Rows} {S : α → List ℕ} {k x : α → ℕ}
    {H K : α → MGraph} {J : α → Job} {W : α → Solution}

@[fun_prop] theorem sites_time (hd : ComputableInPolyTime D e ERecord)
    (hr : ComputableInPolyTime R e ER) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun u => sites (D u) (R u) (k u)) e EL := by
  unfold sites EL
  fun_prop

@[fun_prop] theorem port_time (hd : ComputableInPolyTime D e ERecord)
    (hr : ComputableInPolyTime R e ER) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun u => port (D u) (R u) (k u)) e encUnary := by
  unfold port
  fun_prop

@[fun_prop] theorem otherPort_time (hd : ComputableInPolyTime D e ERecord)
    (hr : ComputableInPolyTime R e ER) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun u => otherPort (D u) (R u) (k u)) e encUnary := by
  unfold otherPort
  fun_prop

@[fun_prop] theorem slot_time (hr : ComputableInPolyTime R e ER)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun u => slot (R u) (x u)) e encUnary := by
  unfold slot
  fun_prop

@[fun_prop] theorem move_time (hd : ComputableInPolyTime D e ERecord)
    (hr : ComputableInPolyTime R e ER) (hs : ComputableInPolyTime S e EL)
    (hk : ComputableInPolyTime k e encUnary) (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun u => move (D u) (R u) (S u) (k u) (x u)) e encUnary := by
  unfold move
  fun_prop

@[fun_prop] theorem redirect_time (hd : ComputableInPolyTime D e ERecord)
    (hr : ComputableInPolyTime R e ER) (hs : ComputableInPolyTime S e EL)
    (hh : ComputableInPolyTime H e encMGraph) :
    ComputableInPolyTime (fun u => redirect (D u) (R u) (S u) (H u)) e encMGraph := by
  unfold redirect Outer.indices
  apply GraphicTSP.Matching.mk' <;> fun_prop

@[fun_prop] theorem replace_time (hd : ComputableInPolyTime D e ERecord)
    (hr : ComputableInPolyTime R e ER) (hs : ComputableInPolyTime S e EL)
    (hh : ComputableInPolyTime H e encMGraph) (hk : ComputableInPolyTime K e encMGraph)
    (ht : ComputableInPolyTime T e ER) :
    ComputableInPolyTime (fun u => replace (D u) (R u) (S u) (H u) (K u) (T u)) e ER := by
  unfold replace ER EL
  fun_prop

@[fun_prop] theorem drop_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) :
    ComputableInPolyTime (fun u => dropTable (J u) (W u)) e ER :=
  ramps_time (graph_time.comp (hj.fst'.prod hw.fst')) (ranks_time hj.fst'.snd' hw)

@[fun_prop] theorem graphOn_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hs : ComputableInPolyTime S e EL) :
    ComputableInPolyTime (fun u => graphOn (J u) (W u) (S u)) e encMGraph :=
  redirect_time hj.fst'.snd' (drop_time hj hw) hs (graph_time.comp (hj.fst'.prod hw.fst'))

@[fun_prop] theorem rowsOn_time (hj : ComputableInPolyTime J e EJob)
    (hw : ComputableInPolyTime W e ESol) (hs : ComputableInPolyTime S e EL)
    (ht : ComputableInPolyTime T e ER) :
    ComputableInPolyTime (fun u => rowsOn (J u) (W u) (S u) (T u)) e ER :=
  replace_time hj.fst'.snd' (drop_time hj hw) hs (graph_time.comp (hj.fst'.prod hw.fst'))
    (graphOn_time hj hw hs) ht

end Poly.Layout.Physical.Remote
