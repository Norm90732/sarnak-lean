# Ordinary Chowla correlations of all orders from Dirichlet GRH

For every nonempty fixed finite set $S$ of distinct nonnegative integers, the main Lean theorem gives

$$
\lim_{N\to\infty}\frac1N\sum_{n=1}^{N}\prod_{h\in S}\lambda(n+h)=0
$$

under the primitive Dirichlet GRH statement specified below. The limit runs through **all positive integer cutoffs**. Here $\lambda(n)=(-1)^{\Omega(n)}$, where $\Omega(n)$ counts prime factors with multiplicity.

The [paper](paper/chowla.pdf) gives the mathematical argument, with local uniformity in Appendix A. The [Challenge](Challenge.lean) states the three correlation results and two local results in Mathlib notation. The [Solution](Solution.lean) applies the proof assembled in [Chowla.lean](Chowla.lean).

The [literature discussion on page 2](paper/chowla.pdf#page=2) places the result alongside the logarithmic and almost-all-scale theorems of Tao and Tao–Teräväinen. Here the average is ordinary and the limit holds through all cutoffs. Chowla’s Problem 57 also concerns higher-degree polynomials. We treat products of linear factors.

## What the theorems say

* **`OrdinaryChowla.shifts`** is the limit above. A finite set enforces distinctness. It can contain zero and has no upper bound on its size. The empty product would have mean one.
* **`OrdinaryChowla.patterns`** counts starts $1\le n\le N$ at which $\lambda(n+h)=\varepsilon_h$ for every $h\in S$. For each assignment of signs the count divided by $N$ tends to $2^{-|S|}$. The proof expands the pattern indicator and uses the first result on every nonempty subset.
* **`OrdinaryChowla.affine`** replaces $n+h$ by $k\ge1$ fixed forms $a_i n+b_i$ with $a_i$ a positive integer and $b_i$ any integer. Their rational roots must be pairwise distinct. At each form one chooses either $\lambda$ or an odd positive power of the Möbius function $\mu$. One can multiply by any number of additional positive even powers of $\mu$ on positive-slope integral affine forms and by a fixed periodic complex function of $n$ with a positive integer period. The additional forms can coincide with each other or with the original forms. The resulting ordinary mean tends to zero.

In the affine statement, applying `Int.toNat` sends nonpositive arguments to zero. Both arithmetic functions vanish at zero, so the corresponding terms contribute zero. This is the omission convention of Theorem 1. Every parameter other than the cutoff is fixed. No rate of convergence or uniformity over a growing set of shifts is asserted.

The [real-cutoff corollary](Chowla/Paper/RealCutoffs.lean) divides by $x$ and sums up to $\lfloor x\rfloor$ for real $x$, using periodic weights on the integers. The [progression corollary](Chowla/Paper/Patterns.lean) allows signed shifts and divides the sign count by the actual number of starts in a prescribed residue class. These follow from the shift theorem.

### Appendix on local uniformity

* **`OrdinaryChowla.localCriterion`** proves an unconditional equivalence. The ordinary shift assertion for every nonempty finite set of nonnegative shifts is equivalent to local Gowers uniformity at every fixed integer order $s\ge 2$. Given an error and an order, take $H$ sufficiently large. Then, for all sufficiently large $X$ depending on $H$, the mean of the interval norms on $[n,n+H)$ over $X\le n<2X$ is smaller than the error.
* **`OrdinaryChowla.localUniformity`** takes Dirichlet GRH and proves that this average tends to zero for every choice of integer lengths $H(X)\to\infty$ with $H(X)\le X$ eventually.

Both local results use integer scales $X$ and lengths $H$. The [equivalence with the affine statement](Chowla/Paper/Criterion.lean), `Chowla.localUniformity_iff_paperMain`, also includes the mixed Möbius products, periodic weights and real cutoffs, with no GRH premise.

The [public interval norm](Chowla/Paper/Interval.lean) takes all ordered tuples of integer steps and a base point whose $2^s$ vertices lie in $[0,H)$. Negative steps and repeated vertices count. Average the products of the translated signs over **exactly these cubes**, then take the $2^s$-th root. [The normalization proof](Chowla/Paper/IntervalComparison.lean) identifies this real expression with the complex Gowers norm used internally.

## Exact hypothesis

Four declarations take a proof of [`Chowla.DirichletGRH`](Chowla/GRH/Statement.lean). For **every positive modulus** $q$ and every primitive Dirichlet character $\chi$ modulo $q$, a zero of the continued complex $L$-function outside the indicated set of trivial zeros must have real part $1/2$.

| Character | Excluded integers |
| --- | --- |
| Modulus one | $-2,-4,-6,\ldots$ |
| Odd, modulus greater than one | $-1,-3,-5,\ldots$ |
| Even, modulus greater than one | $0,-2,-4,\ldots$ |

The type is definitionally equal to the statement of [`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) and the corresponding [OpenAI challenge](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean).

The paper cites the Dirichlet case of Corollary 1.2 of [The extended Riemann hypothesis for Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf). The formalization takes this result as a hypothesis. [The bridge](Chowla/GRH/Bridge.lean) proves the needed nonvanishing for all characters to the right of the critical line, away from the principal pole. It passes to the primitive character and checks the extra Euler factors. [The explicit-formula guide](ErdosGRH/lean-grh.md) traces the subsequent uses.

The local criterion is unconditional. Comparator checks the definitions used in all five statements, including the GRH premise and the interval norm. The [Comparator policy](comparator.json) permits just `propext`, `Classical.choice` and `Quot.sound`. The five deliberate `sorry` proofs in the standalone Challenge specify the comparison targets. The proof library and Solution are independent of that module.

## Reading the Lean argument

The [proof guide](PROOF.md) follows the argument from ordinary averages to the estimates on polynomial nilsequences and back. Lean uses finite estimates at a cutoff and ultrafilter limits to implement the limiting law of the manuscript. The formalization treats fixed families of tests. Stronger auxiliary bounds in the paper for varying families are outside its scope. For $k$ distinct shifts the Lean proof takes order $\max(k,2)$. The sharper single-order consequence $k\le s+1$ in Theorem 2 is outside the comparison. The nilsequence corollary in [the appendix code](Chowla/Paper/Lengths.lean) uses the specified rational models and complexity convention.

## Reproducing the checks

The project pins Lean 4.35.0 and Mathlib in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). With the pinned Lean toolchain available, run

```sh
lake exe cache get
lake build Challenge Solution
python3 scripts/check-axioms.py
```

The last command checks the transitive axiom reports for the five definitions and five solution theorems. A Linux host with the sandbox requirements for Lake can run the comparison with

```sh
lake comparator --config comparator.json
```

## Sources, authorship and review

Vlado Vojdanovski directed the investigation and selected the sources and scope. OpenAI Codex agents developed the argument, wrote the manuscript and documentation, adapted the dependencies and formalized the proofs. The agents compared the statements with the manuscript and checked the axiom dependencies. Independent human review and priority have not been established.

The [project record](formalization.yaml) gives the source relationships and scope. The project uses the [Apache 2.0 license](LICENSE). [OAI](OAI) contains a port of the relevant parts of the OpenAI arithmetic progressions development, with its [license](THIRD_PARTY/OAI/LICENSE). [ErdosGRH](ErdosGRH) contains adapted analytic lemmas from Rahil Banthia’s GRH bridge. Its [notice](ErdosGRH/NOTICE) records earlier contributions. The trivial-zero definition and GRH statement adapt the Formal Conjectures material in the OpenAI release.
