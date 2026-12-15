# Guide to the formal proof

Start at [`Chowla.shift_chowla`](Chowla.lean) and [`Minimax.ordinary_of_native`](Chowla/Minimax/Endpoint.lean). Here **native** refers to a polynomial orbit in the rational filtered nilmanifold model implemented in [OAI](OAI/Combinatorics/Progressions). The key uniformity requirement is that a single family of tests, chosen at a fixed order and tolerance, works at every interval length. A second inverse theorem application may use higher orders and a changing tolerance.

## 1. Keeping the ordinary cutoff

Fix an ultrafilter $u$ on the natural numbers refining the filter at infinity. In [`Law.Basic`](Chowla/Law/Basic.lean), a bounded observation $f$ may depend on both $X$ and $n$. Its ordinary average on the prefix of length $bX$ is

$$
I_u(b,f)=\lim_{X\to u}\frac1X\sum_{n=1}^{bX} f(X,n).
$$

The denominator is always $X$. When $b=1$ and $f$ is a shifted Liouville product, this is the correlation to be ruled out. A fixed translation changes only a bounded number of terms, so we can move the smallest shift to zero. The argument works for **every** such $u$. [`Law.shifted_of_recovery_detection`](Chowla/Law/Deduction.lean) uses the ultrafilter characterization of convergence to recover the full limit.

There are two estimates at the interface in [`Law.Reduction`](Chowla/Law/Reduction.lean).

* **Recovery.** Given an error $\eta>0$ and an arbitrary lower cutoff for $P$, choose one prime band $\mathcal P=[P,2P)\cap\mathbb P$, a bounded predictor $g$ and a bounded observation $C$. The predictor uses exterior data, excluding the sign at the origin. Its squared loss on the prefix of length $2X$ is within $\eta^2$ of the best such loss. Averaged over $p\in\mathcal P$, the quantity $I_u(2,|g(X,n)-C(X,pn)|)$ is at most $\eta$. Every length-$P$ word of $C$ belongs to one finite dictionary $D$ with $\log |D|\le\eta|\mathcal P|$.
* **Detection.** At fixed correlation tolerance, all sufficiently large $P$ admit tests of length $P$ that detect the unmarked progression average and have small averaged maximal pairing with Liouville carrying the mean prime mark. The multiplier in the detection inequality is fixed before the small pairing tolerance is chosen.

The order of the choices allows the recovery band to satisfy the detection estimate. In [`Law.Band`](Chowla/Law/Band.lean), division by a prime changes the cutoff. The factor $\mathbf 1_{n\le pX}P/p$ records that change. The prime mark is $p\mathbf 1_{p\mid n}$. Removing its fluctuation uses the small dictionary, with the estimates in [Erase](Chowla/Erase). [`Prefix.ordinary_recovery`](Chowla/Prefix/Ordinary.lean) builds the common observation using the sampling, pooling and sliding-word estimates.

For a putative nonzero correlation $c$, [`Law.correlation_eq_zero`](Chowla/Law/Deduction.lean) sets $\varepsilon=|c|/4$, takes the detection multiplier $K$, and then chooses

$$
B=5|S|+18K+2,\qquad \eta=\varepsilon/B.
$$

The bound at the selected band is $|c|\le 2\varepsilon+B\eta=3\varepsilon$, a contradiction. After translation to include zero, this works for every nonempty $S$ of either parity.

The treatment of prime steps differs slightly from the paper. [The block sieve](Chowla/Sieve/Model.lean) and [the sampling bound](Chowla/Sieve/Sample.lean) control prime-weighted progression averages. [The interval comparison](Chowla/Sieve/Window.lean) transfers the estimate to the intrinsic cube norm on the starting word. In [`Sieve.shifted_of_recovery_waves`](Chowla/Sieve/Endpoint.lean) the chosen order is $j=\max(|S|,2)$. Since the main theorem supplies estimates at every fixed order, this choice covers all finite sets. The sharper fixed-order implication for $k\le s+1$ in Theorem 2 of the paper is outside the submitted claim.

## 2. Fixing the test family

[The interval inverse theorem](OAI/Combinatorics/Progressions/Lattices/NativeIntegerIntervalInverse.lean) uses the normalized average over all ordered cubes contained in the interval, with repeated vertices allowed. A correlation on $M$ sites has denominator $M$, even when the test is cut down to a subinterval.

Fix $s\ge1$ and a threshold $\delta>0$. Put $p=\max(2,-\log\delta)$. Inversion in order $s+1$ gives a test of complexity at most $r=(p+C)^C$ and absolute correlation at least $\exp(-r)$. [`Direct.Models`](Chowla/Direct/Models.lean) places these words on a finite list of rational models. In [`Direct.source_of_native`](Chowla/Direct/Builder.lean) one chooses a net of observables on each model, of radius $\exp(-r)/2$, keeping the polynomial orbits free. This leaves an inverse threshold $\kappa=\exp(-r)/2$ for the resulting source. The list of models and the chosen observables are independent of $M$.

The direct estimate bounds the interval Gowers norm from below when a bounded function correlates with an orbit test. [`Direct.Padding`](Chowla/Direct/Padding.lean) connects the interval normalization to cyclic detection by padding with zeros. The source also has uniform finite nets on intervals, used to control maxima over tests. [`Direct.exists_source`](Chowla/Direct/Main.lean) packages these requirements together.

## 3. Passing to longer intervals

An approximation by the original tests must preserve the cost of the representation. [`Minimax.Separation`](Chowla/Minimax/Separation.lean) handles a quantifier problem. If the prime average lies too far from the unit hull of the original tests, the inverse witness against the residual may depend on the candidate in the hull. Repeated projections produce one average of witnesses that separates the prime average from **every** candidate. At gap $\tau$, taking $m\tau^2\ge4$ suffices to retain gap $\tau/2$.

The witnesses are put on a product space. Only the original source factor needs to be lifted, so the kernel dimension in [`LocalLift.comparison`](Chowla/LocalLift/Theorem.lean) stays bounded independently of the number of witnesses. [`Direct.Comparison`](Chowla/Direct/Comparison.lean) converts this geometric statement into a comparison of the actual pairings. The good residues and the exceptional residues together cost less than the separation gap. This proves the approximation in [`Minimax.Approximation`](Chowla/Minimax/Approximation.lean).

To use the approximation on many blocks, [an exponential potential](Chowla/Raising/Empirical.lean) gives a deterministic choice of a finite average of atoms from a net. [The resulting dictionary](Chowla/Raising/Net.lean) approximates the convex hull in every coordinate. After conditioning, [one approximant per label](Chowla/Raising/Conditional.lean) works for all samples with that label. The [full raising step](Chowla/Raising/Single.lean) changes block length from $h$ to $Bh$ and center from $X$ to $BX$. It allows representation cost $2K$ for an input of cost $K$. The minimax approximation itself preserves the cost of the rows supplied to it.

[`Minimax.Schedule`](Chowla/Minimax/Schedule.lean) applies this argument twice. The auxiliary change of length is at fixed accuracy. The main iteration requires shrinking errors along many successive lengths. [`Wave.controls`](Chowla/Waves/Analytic.lean) uses one common exponent and combines the initial estimates with the terminal estimate below. [`Wave.Controls.decay`](Chowla/Waves/Conclusion.lean) then gives the marked decay used for detection.

## 4. Ruling out terminal correlations

Write $R(x)=\log\log x$. [`Ladder.Marked`](Chowla/Ladder/Marked.lean) asks for a bound $xh/R(x)$ for the sum over starts in $[x,2x)$ of the length-$h$ correlation envelopes. The prime bands, masses and range of lengths are specified in `TerminalWindow`. During dimension descent, [`Terminal.rate`](Chowla/Terminal/Rate.lean) allows losses of size $\exp((\log R(x))^k)$ with a fixed integer $k$. Uniform bounds on the new degree and exponent are essential because the model may vary with $x$.

* [Vertical reduction](Chowla/Vertical/Reduction.lean) leads to a scalar problem, an immediate decrease of dimension, or a graph of comparisons with a nontrivial central frequency. The [abelian argument](Chowla/Abelian/Assembly.lean) rules out the scalar case.
* For the graph case, [subgroup factorization](Chowla/StepDrop/Native.lean) applied to a biased product orbit gives a controlled rational Lie subalgebra. The subalgebra avoids central translations acting on the observable by a nontrivial scalar. [Pair comparison](Chowla/Pair/Comparison.lean) implements this on a single edge.
* A deficient projection can force a common horizontal obstruction. Otherwise [the graph selection](Chowla/Terminal/Clean.lean) retains enough edges with linked projections. For those edges [the two-step quotient](Chowla/Subdirect/Linked.lean), [the central polynomial lift](Chowla/CentralLift/Polynomial.lean) and [the prime-sum argument](Chowla/PrimeTwist/README.md) yield a common nonzero integral horizontal form on many vertices.
* [Horizontal elimination](Chowla/Horizontal/Elimination.lean) converts this obstruction into a genuine dimension drop. [`Terminal.Inputs.descent`](Chowla/Terminal/Induction.lean) bounds the degree and exponent in all branches. [`Descent.exclude`](Chowla/Terminal/Descent.lean) uses strong induction on dimension with these two parameters free.

The [terminal estimate](Chowla/Terminal/Proof.lean) applies the resulting exclusion to each model in the finite family. Dirichlet GRH supplies the prime estimates through [`DirichletGRH.nonvanishing`](Chowla/GRH/Bridge.lean), including the [prime-counting bound](Chowla/Ladder/ThetaGRH.lean) used during the changes of length.

## 5. From shifts to the other conclusions

[The target lemmas](Chowla/Targets.lean) use the shift theorem as their sole analytic input. The proof first passes to periodic tests and affine forms. The arithmetic identities relating $\mu$ to $\lambda$ and the squarefree indicator allow the odd and even Möbius powers. [The integer-intercept argument](Chowla/Mobius/Integer.lean) discards only a finite initial segment. The sign densities come from expanding finite products of sign indicators.

## Appendix. Local estimates

[`ShiftChowla.localUniformity`](Chowla/Reverse/Local.lean) goes from ordinary correlations to an iterated local Gowers limit. At a fixed window length there are only finitely many cubes. If all their vertices are distinct, averaging over starts produces a shifted Liouville correlation. The proportion of cubes with collisions tends to zero as the length increases.

For the reverse direction, [the local criterion](Chowla/Paper/Criterion.lean) uses [the passage to unweighted decay](Chowla/Paper/Plain.lean), the auxiliary comparison, and [the marked estimate](Chowla/Paper/Pigeonhole/Exit.lean). There is freedom in the dilation ratio. Divide dyadic intervals into a fixed finite number of narrow strips and use the elementary prime count to select a dense strip. Among sufficiently many dyadic dilates, two repeat the same strip position. Their ratio can be made as large as required. A second pigeonhole argument in [the schedule](Chowla/Paper/Pigeonhole/Schedule.lean) selects a common pair on slots carrying enough harmonic weight. This gives the marked estimate needed for detection directly from the local hypothesis. The equivalence is independent of Dirichlet GRH and of the terminal dimension descent.

[The length comparison](Chowla/Paper/Lengths.lean) passes to a simultaneous bound for $K\le H\le X$ with $K$ depending on the order and error. Here is the [quantitative comparison](Chowla/Paper/Lengths/Box/Upgrade.lean) behind the passage. Let $A_j(X,H)$ be the mean over $X\le n<2X$ of the order-$j$ interval norm on $[n,n+H)$. For $j\ge2$ choose a short length $h=jr$ with $r$ a positive integer. If $h\le H\le X$ and $A_j(X,h),A_j(2X,h)<\delta$, then

$$
\frac{A_j(X,H)^{2^j}}{(2j)^j 2^{2^j}}\le 3\delta+\frac hH.
$$

This follows by repeated Cauchy–Schwarz with short steps. The term $h/H$ accounts for the boundary. Choose $h$ after the error tolerance, then let $H$ be sufficiently large compared with $h$. The proof of this comparison does not require the inverse theorem.

The appendix also treats cut nilsequence correlations. The normalization is by the entire length $H$, while the cut and the test may be chosen separately at each start. The exact family is specified in [`NilLengths`](Chowla/Paper/Lengths/Nil.lean) and [`NativeWord`](Chowla/Direct/Geometry.lean).
