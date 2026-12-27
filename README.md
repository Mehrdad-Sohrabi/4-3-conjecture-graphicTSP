# The $4/3$ conjecture for graphic TSP

[Integrality proof](Lean/Gap/FourThirds.lean) · [Polynomial-time algorithm](Polynomial/Poly/Uniform.lean) · [LP and tour definitions](Lean/Gap/Common.lean#L11-L31) · [Sharpness](Lean/Gap/AdaptiveRatio.lean#L14-L25) · [Verification](#verification)

The [integrality ratio of the graphic subtour LP](Lean/Gap/FourThirds.lean#L79-L83) is **exactly $4/3$**.

Given only a connected simple graph $G$ with at least two vertices, the [deterministic polynomial-time algorithm](Polynomial/Poly/Uniform.lean#L16-L35) returns a tour of length at most **$\frac{4}{3}\mathrm{LP}(G)$**.

## The conjecture

The integrality ratio of the subtour elimination LP is the supremum, over instances with positive LP value, of the cost of an optimal tour divided by the LP optimum. The **$4/3$ conjecture**, stated by [Goemans in 1995](https://math.mit.edu/~goemans/PAPERS/Goemans-1995-WorstCaseComparisonOfValidInequalitiesForTheTSP.pdf#page=4), asserts that this ratio is $4/3$ for metric TSP.

Graphic TSP is the special case in which distances are shortest-path distances in a connected, unweighted graph $G=(V,E)$. Write $\mathrm{tsp}(G)$ for the length of a shortest closed walk visiting every vertex. The subtour LP on the metric completion has [the same optimum](https://arxiv.org/pdf/2611.13585#page=1) as the following relaxation on the edges of $G$.

$$
\mathrm{LP}(G) = \min \bigl\lbrace x(E) \mid x \ge 0,\quad x(\delta(S)) \ge 2 \quad \forall \varnothing \ne S \subsetneq V \bigr\rbrace.
$$

The [classical lower bound](https://www.or.uni-bonn.de/tspbook/book.pdf#page=49) on the integrality ratio is **$4/3$ for both graphic and general metric TSP**. To see why, join two vertices by [three internally disjoint paths](Lean/Gap/Theta.lean) of length $k$ each, where $k\geq 2$. For [this family](Lean/Gap/AdaptiveRatio.lean#L14-L25), the LP optimum is $3k$ and the shortest tour has length $4k-2$. Hence $\mathrm{tsp}(G)/\mathrm{LP}(G)=4/3-2/(3k)$ approaches $4/3$ as $k$ grows.

## Progress

In the 1970s, Christofides and Serdyukov independently gave a $3/2$-approximation for metric TSP. [Wolsey and Cunningham](https://arxiv.org/pdf/2611.13585#page=1) independently showed that the resulting tour costs at most $3/2$ times the subtour LP optimum. This gave an upper bound of $3/2$ on the integrality ratio in both settings.

### Graphic TSP

In 2011, [Oveis Gharan, Saberi and Singh](https://www2.isye.gatech.edu/~msingh94/publications/tsp.pdf) proved the first bound strictly below $3/2$ for graphic TSP. That same year, [Mömke and Svensson](https://arxiv.org/abs/1104.3090) obtained $1.461$ by allowing parity correction to delete edges as well as double them. [Mucha](https://arxiv.org/abs/1108.1130) sharpened their analysis to $13/9$. In 2012, [Sebő and Vygen](https://arxiv.org/abs/1201.1870) used ear decompositions to obtain $7/5$. This bound stood for fourteen years, until our [work on b-matchings](https://arxiv.org/abs/2611.13585) improved it to $89/64$.

[Buhai, Steurer and Svensson](https://hexagonmath.org/2612.01946v3) subsequently gave a polynomial-time algorithm that returns a tour of length at most $(4/3-\varepsilon)\mathrm{tsp}(G)$ for an absolute constant $\varepsilon>0$. Their benchmark is the length of an optimal tour. The three-path examples rule out any factor below $4/3$ when the benchmark is $\mathrm{LP}(G)$.

[The Lean proof in this repository](Lean/Gap/FourThirds.lean#L45-L57) gives the matching upper bound on the integrality ratio. More precisely, for every finite connected simple graph $G$ on at least four vertices,

$$
\mathrm{tsp}(G)\leq\left\lfloor\frac{4(\mathrm{LP}(G)-1)}{3}\right\rfloor.
$$

The three-path graphs attain this finite bound for every $k\geq 2$. Thus the [supremum](Lean/Gap/FourThirds.lean#L79-L83) is exactly $4/3$, although no finite graph with positive LP value attains it.

The authors are working on a human-readable exposition of this proof. An accompanying Lean proof shows that one can find a tour satisfying the displayed bound in deterministic polynomial time.

### General metric TSP

For general metrics, the $3/2$ bound held for more than four decades. In 2021, [Karlin, Klein and Oveis Gharan](https://arxiv.org/abs/2007.01409) obtained the first constant improvement over $3/2$ for the approximation ratio, building on the maximum-entropy spanning trees used for graphic TSP. They subsequently [bounded the integrality ratio](https://arxiv.org/abs/2105.10043) by $3/2-\varepsilon$ for some $\varepsilon>10^{-36}$. [Gurvits, Klein and Leake](https://doi.org/10.4230/LIPIcs.ICALP.2024.79) and [Song](https://arxiv.org/abs/2609.34600) sharpened the analysis.

In our [recent work on metric TSP](https://github.com/Mehrdad-Sohrabi/Metric-TSP), we give a new [deterministic polynomial-time algorithm](https://github.com/Mehrdad-Sohrabi/Metric-TSP/blob/main/Lean/Reservations/Algorithm/CloudPolynomialFinal.lean#L11-L28) that achieves a ratio of $1.499899562692$ relative to the subtour LP. The $4/3$ conjecture remains open for general metrics.

## Verification

The two Lean projects can be checked independently.

- [Verify the integrality ratio](Lean/README.md#verification) in `Lean/`.
- [Verify the algorithm’s running time and tour guarantee](Polynomial/README.md#reproduce-the-checks) in `Polynomial/`.

## Contributions

The authors provided two unpublished research notes, the work of [Buhai, Steurer and Svensson](https://hexagonmath.org/2612.01946v3), and their own work on [graphic TSP by $b$-matchings](https://arxiv.org/abs/2611.13585) and [reservations for metric TSP](https://github.com/Mehrdad-Sohrabi/Metric-TSP) to GPT-6.3. After six hours, GPT-6.3 claimed to have proved that the integrality ratio of the graphic subtour LP is $4/3$.

The first note explores how to obtain the $4/3$ bound for special classes of graphs by eliminating the additional cost associated with DFS leaves. The second develops a method for preserving connectivity under edge deletions in an arbitrary spanning tree, which the present proof adapts to assemble the pieces of a half-integral cover.

GPT-6.3 found the proofs presented in this repository.
