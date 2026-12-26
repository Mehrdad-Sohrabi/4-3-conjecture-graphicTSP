# Checking the graphic TSP integrality proof

[FourThirds.lean](Gap/FourThirds.lean) contains the final theorems. The result establishes the existence of a tour and the exact integrality ratio. It makes no running-time claim.

| Theorem in the namespace `Gap` | Statement |
| --- | --- |
| [graphic_tsp_tour](Gap/FourThirds.lean#L45-L51) | Every feasible point $x$ on at least four vertices admits a tour of length at most $4(x(E)-1)/3$. |
| [graphic_tsp_floor](Gap/FourThirds.lean#L53-L57) | The same bound holds at the LP optimum, rounded down. |
| [Theta.optima and Theta.approach](Gap/AdaptiveRatio.lean#L14-L25) | Three equal paths give ratios arbitrarily close to $4/3$. |
| [all_orders_ratio](Gap/FourThirds.lean#L79-L83) | Over finite connected simple graphs with at least two vertices, the supremum is $4/3$ and is never attained. |

The [definitions](Gap/Common.lean#L11-L31) use symmetric matrices supported on the edges of the graph. Each edge contributes twice to the sum of all rows, so both objective functions divide this sum by two. A feasible fractional point has nonnegative entries and weight at least two on every nontrivial cut. A tour has integer multiplicities, even degrees and positive weight on every nontrivial cut. The [two optima](Gap/Ratio.lean#L18-L22) are defined as infima.

## Verification

Install [Git](https://git-scm.com/) and [elan](https://github.com/leanprover/elan). This project pins [Lean 4.37.0-rc1](lean-toolchain) and [Mathlib](lakefile.toml). The first build needs network access. From the repository root run

```bash
cd Lean
lake exe cache get
lake build Gap
lake env lean Check.lean
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env lean --run Replay.lean
```

[Check.lean](Check.lean) prints the definitions, theorem statements and their axiom dependencies. [Audit.lean](Audit.lean) checks a broader set of declarations. [Replay.lean](Replay.lean) starts from the external imports, rejects new project axioms and replays the project declarations in Lean’s kernel. A successful run exits with status zero and prints `Kernel replay passed for` each of the four named results. The last is `Gap.cover_rounding`. Allow several GB of memory.

For a shorter check after fetching the cache, run `lake build Gap.FourThirds` followed by `lake env lean Check.lean` from this directory.

## Recorded checks

The original [build](lake.log), [statement check](check.log), [audit](audit.log), [final module replay](checker.log) and [full kernel replay](replay.log) logs accompany the sources. The archived replay records 15,271 declarations, including 11,731 theorems, with no new axioms. A second local replay using cached modules and rebuilt dependencies checked 15,270 declarations, including 11,730 theorems. Both runs passed all four named checks. The reason for the one-theorem count difference is undetermined. The final results depend only on `propext`, `Classical.choice` and `Quot.sound`. The recorded build used local copies of the dependencies. The [manifest](lake-manifest.json) pins their Git revisions for a fresh checkout.

See the [source notes](NOTICE.md) and [Apache 2.0 license](LICENSE-BSS) for the code adapted from Buhai, Steurer and Svensson.
