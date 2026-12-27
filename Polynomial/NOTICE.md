# Source and license notes

## Integrality theorem

Gap/Common.lean uses the symmetric matrix presentation used in the [Metric-TSP project](https://github.com/Mehrdad-Sohrabi/Metric-TSP/blob/main/Lean/Reservations/Ratio/ExplicitClaim.lean). The graphic relaxation imposes cut lower bounds, nonnegativity and host support. It has no degree equations.

## BSS

Background and GraphicTSP contain selected, unmodified files from Rares-Darius Buhai, David Steurer and Ola Svensson, [A (4/3 − ε)-approximation for graphic TSP](https://github.com/epfl-thl2/graph-tsp-lean/tree/985ec2aad844e6b41a39bfee8ccf5b7095d03243), commit 985ec2aad844e6b41a39bfee8ccf5b7095d03243. This restores their original Model, Encodings and Spec files. See LICENSE-BSS.txt.

The reused layer includes the multitape graph input and walk output, graph operations, block decomposition, bounded exact solver, weighted matching, minimum joins, quotient forests and Euler traversal. Adaptations of short arguments are identified in the sources, including Poly/PruneTime.lean, Rational.lean, Affine.lean and CouplePhysical.lean. The approximation factor against optimal TSP from the BSS paper is never used to infer an LP-relative bound.

## Rational LP

The five PaperLib source files come from [Mehrdad-Sohrabi/Metric-TSP](https://github.com/Mehrdad-Sohrabi/Metric-TSP/tree/main/Lean/Reservations/Algorithm/PaperLib), in the snapshot retrieved for this project. See LICENSE-Metric.txt and LICENSE-PaperLib.txt. RationalEllipsoid.lean and RationalEllipsoidRun.lean have small compatibility edits for the selected Lean and Mathlib versions. The metric approximation theorem is not a premise.

The package uses Lean 4.37.0-rc1 and the Mathlib and cslib-frontier revisions specified by the BSS project. Other dependencies are retrieved by Lake under their own licenses.
