import Gap.CircleLift
import Gap.CircleChord
import Gap.CirclePorts
import Gap.CircleReplace
import Gap.CircleStem
import Gap.CirclePrices

/-!
# Local circle results for Sections 5–7

* `Gap.Circle.network` gives the BSS ordinary circle law at a replaced
  vertex, with positive cuts, parity at each site and mean cost.
* `Gap.Circle.Stem.split_bridgeless` and `Gap.Circle.Stem.project` certify
  a safe split and its parity after contracting the stem.
* `one_exit`, `same_site`, `third_site`, `two_stems`, `short_law` and
  `close_law` bound charges under the stated local bit conditions.
* `chordGate_spec` and `chordGate_mean` handle a chord between arc interiors.
* `disconnected_ports`, `single_center` and `double_center` give the
  port classification and the final local charges for ear centers.
* `body_parity` and `descending` transfer local parity and routes into
  the physical graph notation of the assembly.

The graph-wide choice of ears and simultaneous replacements remains a
separate task. These results specify and prove the local rules only.
-/
