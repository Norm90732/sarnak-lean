# Prime sums, labelled expansion and the two-step obstruction

The endpoint for dimension reduction is `Chowla.PrimeTwist.Spectrum.projection`
in [SceneObstruction.lean](SceneObstruction.lean). It takes Dirichlet
nonvanishing to the right of the critical line as an explicit input.
[Bridge.lean](../GRH/Bridge.lean) derives this input from the
primitive-character formulation in the challenge.

This note explains the finite argument used in the formalization at the end
of the central lift. In particular, one can prove the quantitative central
obstruction using polynomial interpolation and a single family of incidence
estimates. No limiting differential equation is needed.

## Arithmetic input

Write $P=\{p\text{ prime}:Q\le p<2Q\}$ and $N=|P|$. For any character
$\chi$ of positive modulus $b$, [PrimeSum.lean](PrimeSum.lean) gives
the sharp-cutoff bound, for $Q\ge 2$,

$$
\left|\sum_{p\in P}\chi(p)p^{it}\right|
\le {\bf 1}_{\chi=1}\frac{12 Q}{\log Q(1+|t|)}
+144000\sqrt Q\log^3\!\big(4b(1+|t|)(2Q+6)\big).
$$

For each fixed $C\ge 0$, [Expansion.lean](Expansion.lean) gives a bound
$96{\bf 1}_{\chi=1}N/(1+|t|)+576000N^{2/3}$ simultaneously for all
$b,|t|\le Y^C$ and $(\log Y)^{44}\le Q\le Y$, for large enough $Y$.
[Majorant.lean](Majorant.lean) provides the quadratic-form comparison for
paths. [Labels.lean](Labels.lean) treats the congruence restrictions on
label pairs used in the lifting argument. The incidence estimate below uses
only modulus one.

## A strip with arbitrary vertex marks

Consider one-separated positions $x_i\in[Y,2Y]$. An edge $(i,j,p,q)$
has $p,q\in P$ and $|p x_i-q x_j|\le Q/10$. Put

$$
\Delta=Y\log\frac{q x_j}{p x_i}.
$$

Then $|\Delta|\le 1/10$. Each distinct ordered label pair counts once,
even when its endpoints also carry other labels.

Fix $W\in\mathbb R^r$, $K\ge1$, and let $a,\ell$ satisfy
$\max(|a|,\|\ell\|_\infty)=1$. On the edges to be counted suppose there
are representatives $v$ with

$$
\|v\|_\infty\le K,\quad v+W\Delta\in\mathbb Z^r,\qquad
|b_i-c_j+a\Delta-\ell\cdot v|\le\tau .
$$

The marks $b_i,c_j$ are arbitrary real numbers. Choose positive integers
$J$ and $B\ge32(r+1)K$, and take $R=B^rJ$ with $R\tau\le 1/32$.
Assume the finite gap condition

$$
0<\|m\|_\infty\le2R+2,\quad m\in\mathbb Z^r
\quad\Longrightarrow\quad |m\cdot W|\ge2R+1.
$$

Under the prime-sum bound in the required frequency range,
[StripEdges.lean](StripEdges.lean) proves

$$
\frac{\#\{\text{such edges from }S\text{ to }T\}}{N^2}
\ll N^{-2/3}\sqrt{|S||T|}+\frac{|S||T|}{YJ}.
$$

Here is where the saving in $J$ enters.

1. Partition the fractional parts of $n\ell$ for $0\le n<B^rJ$ into
   $B^r$ cubes. Subtract one anchor from a cube containing at least $J$
   points. This gives distinct integer multipliers $h$ and vectors $k_h$
   with $|h|\le R$ and $\|h\ell-k_h\|_\infty\le1/B$.
2. For every such multiplier, the phase
   $h(b_i-c_j)+(ha+k_h\cdot W)\Delta$ is within $1/16$ of an integer.
   Indeed, subtract $k_h\cdot(v+W\Delta)$ and bound the two residual terms
   by $R\tau$ and $rK/B$.
3. The slopes $ha+k_h\cdot W$ are separated by at least $1/2$.
   Distinct vectors $k_h$ give this by the gap condition. Equal vectors
   force a small $\ell$, so the scalar component supplies separation.
   See [StripFrequencies.lean](StripFrequencies.lean).
4. Multiply the nonnegative Fejér kernel detecting the displacement by
   the squared modulus of the sum of these phases in exponential form.
   On a retained edge this contributes a factor $\gg J^2$ if we keep
   exactly $J$ tests. On expanding the square, only equal auxiliary
   frequencies can contribute the low-frequency principal term of the
   prime bound. This costs $O(J)$ pairs. The $O(J^2)$ pairs in the
   error term are absorbed by the lower bound. The shifted mean-square
   estimate for separated positions is uniform in the vertex marks.
   See [Detection.lean](Detection.lean) and [Strip.lean](Strip.lean).

If $R,r\le Y$, $\|W\|_\infty\le Y^C$ and $Y\ge64$, the frequency
range $|t|\le Y^{C+4}$ suffices.

## From the central equation to two coefficients

The walk relations of the final lift clear the positive-degree right
factors exactly in [ClearOne.lean](ClearOne.lean) through
[ClearEval.lean](ClearEval.lean). Write the remaining central polynomial
as $\beta_i$. Set $t_i(u)=h x_i\exp(u/Y)$ and

$$
Z_i(u)=\beta_i(t_i(u))+u B(W,V_i(t_i(u))),
\qquad L_j=2\sum_k B_{kj}W_k,
$$

where $B$ now denotes the nonzero integral alternating bracket. The identity
$t_j(u-\Delta)=p\,t_i(u)/q$ gives the exact translation between charts.
The group-law computation in [Correction.lean](Correction.lean) gives

$$
Z_i(u)-Z_j(u-\Delta)=b_e+(L\cdot v)u+O(F)
$$

with $v=c_e-W\Delta$ bounded and $c_e$ integral. The constant $b_e$
may depend on the entire labelled edge.

Each chart is a finite sum of terms $(a_n+b_n u)\exp(nu/Y)$. Only
positive indices need coefficient bounds. If those bounds are $Y^A$,
[ExpChart.lean](ExpChart.lean) constructs a polynomial of degree at most
$A+2$ with bounded error for $|u|\le A+3$. The zero-frequency affine
part is exact.

For polynomials $P_i$ of degree at most $d\ge2$ put
$A_i=d[u^d]P_i$ and $U_i=[u^{d-1}]P_i$. Interpolating the edge error at
$0,\ldots,d$ in [ChartEdge.lean](ChartEdge.lean) yields, for
$D=\mathrm{coefficientLoss}(d)F$,

$$
|A_i-A_j|\le D,\qquad
|U_i-U_j+A_j\Delta-{\bf 1}_{d=2}L\cdot v|\le D.
$$

The arbitrary constant $b_e$ disappears in these coefficients.

## Descent and recovery

At degrees above two, count the edges touching a vertex with
$|A_i|>130(R+1)D$. Group the starting vertices by $\lfloor A_i/D\rfloor$.
Within a bin replace $A_j$ by the left endpoint. The error grows to at
most $3D$. Dividing by the size of the resulting normal gives a strip
with $R\tau\le1/32$. Each terminal vertex occurs in at most five enlarged
bins, so summation costs a constant independent of the coefficient range.
This is [StripBins.lean](StripBins.lean).

On the remaining induced graph subtract the top monomial and reduce the
sample range by one. [ChartBound.lean](ChartBound.lean) tracks the error
through every degree. At degree two a large coordinate of $L$ gives the
strip estimate on all remaining edges. For a sufficiently dense graph,
choosing $J$ proportional to the reciprocal density with a degree-dependent
constant then bounds every coordinate of $L$. A nonzero column of $2B$
gives a small nonzero integral form on $W$. If the gap condition failed
earlier, its witness already supplies this form.

[Terminal.lean](Terminal.lean) transfers the form to the entire physical
window at every retained vertex. After undoing horizontal normalization,
[SupportedGeometry.lean](SupportedGeometry.lean) supplies a local
obstruction on any sufficiently dense induced graph. The deletion argument
in [Frequent.lean](Frequent.lean) finds a common form on many vertices.
Finally [ObstructionPull.lean](ObstructionPull.lean) chooses one side of
the cut and pulls the common form back through the corresponding Lie
automorphism. The resulting horizontal character works on the original
orbits, with an individual integral approximant for each selected vertex.

## Quantifiers at the interfaces

[FrequentStatement.lean](FrequentStatement.lean) spells out the uniformity.
At fixed horizontal dimension $r$ and degree $d$ there are $C,c>0$ valid for
all sufficiently large $Y$, every prime scale
$(\log Y)^{1000000}\le Q$ with $Q^3\le Y$, every window
$Q^{20}\le h\le Y$, and every $2\le T\le N^c$. For a balanced graph with
the stated raw comparisons and at least $YN^2/T$ labelled edges, there
is a set of at least $Y/T^C$ vertices with a single nonzero integral form
$m$ and a common positive multiplier $a$, both bounded by $T^C$. At each
of those vertices there is an integral polynomial $D_i$ of degree at most
$d$ such that

$$
|a\,m\cdot V_i(t)-D_i(t)|\le T^C\qquad (|t-hx_i|\le h).
$$

The graph, its finite index type, and the polynomial coefficients may all
depend on the scale. At the scene interface, step $s$ gives degree $2s$.
For graph density exponent $k$ and comparison exponent $l$, the output
rate exponent used in [LinksObstruction.lean](LinksObstruction.lean) is
$109\big(\max(k,120(l+2))+4\big)$.
