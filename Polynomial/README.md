# A polynomial-time four-thirds bound for graphic TSP in Lean

Start with **Poly/Uniform.lean**. The main statement is `Poly.Uniform.solves : Poly.Solves Poly.Uniform.algorithm`. The predicate is in **Poly/Finish.lean**. The same algorithm handles all connected simple input graphs in the stated range. No degree bound, LP solution, chosen cover, advice string or per-instance certificate is an input.

## Guarantees

Write L for the minimum of the sum of nonnegative undirected edge weights with weight at least two across each nontrivial cut. In the symmetric matrix formulation in Gap/Common.lean, the objective is half the sum of the matrix entries. There are no degree equations. A tour here is a closed spanning walk using graph edges, with repetitions allowed. Its length is the number of traversals, including the closing edge.

| Declaration in Poly.Uniform | What it proves |
| --- | --- |
| `polynomial` | A single binary multitape Turing machine computes the vertex list in polynomial time and space. |
| `sharp` | For every connected graph on at least four vertices, the output is a tour of length at most ⌊4(L−1)/3⌋. |
| `ratio` | For every connected graph on at least two vertices the output is a tour of length at most 4L/3. |
| `approximation` | For the same inputs, the length is at most four thirds of the optimum tour length. |
| `uniform` | The existential machine statement and the sharp guarantee, with the quantifiers visible. |

The separate theorem `Gap.graphic_tsp_integrality_ratio` proves that the supremum is exactly 4/3. The new proof constructs a polynomial-time algorithm for the upper bound. These claims concern unweighted graphs and the graphic cut relaxation. The proof does not establish a four-thirds theorem for general weighted metrics.

The graph encoding uses the number of vertices and upper-triangular adjacency bits in lexicographic order. Vertices have type `Fin n`. The polynomial bound is existential in the constants and exponent. The distribution in the proof is used to bound the cost of a deterministic choice. The archive contains a formal machine construction and proof. It does not include a standalone command-line solver.

## Inspect the result

For a short check against any feasible fractional point, open **CheckRounding.lean**. The theorem `graphic_rounding_from_graph` puts the algorithm before the graph and the point in the quantifier order. The algorithm sees only the graph. Feasibility implies connectivity.

In the built project, these commands show the definition, theorem types and their transitive axioms.

```lean
import Poly.Uniform
#print Poly.Solves
#print Poly.Uniform.algorithm
#check Poly.Uniform.uniform
#check Poly.Uniform.ratio
#print axioms Poly.Uniform.solves
#print axioms Poly.Uniform.ratio
#print axioms Gap.graphic_tsp_integrality_ratio
```

## Reproduce the checks

Install elan and use the version in lean-toolchain. Run the following from the directory that contains lakefile.toml.

```sh
lake exe cache get
lake build Poly Gap
lake env lean CheckRounding.lean
lake env lean AuditPolynomial.lean
lake env lean AuditAll.lean
lake env lean --run Replay.lean
```

The build needs substantial disk space. The archive includes the pinned Git manifest and omits downloaded dependencies, toolchains and object files. Local verification used the matching dependencies already present in the workspace. A clean network download of those dependencies has not been tested.

The project-wide audit covers 20,825 theorem declarations, including 10,984 in Poly. It rejects new axioms in the two project libraries and checks each theorem for dependencies beyond propext, Classical.choice and Quot.sound. The selected audit lists 289 results. The kernel replay starts from the external imports and checks declarations from Poly and Gap again. See the logs and SHA256SUMS at the archive root.

**NOTICE.md** identifies the reused source and licenses.
