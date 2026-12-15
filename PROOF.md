# Sarnak’s Möbius disjointness conjecture

**14 December 2026 · Norm90732 with Codex · Lean 4.35.0**

SarnakClosure.sarnak proves the ordinary complex-valued Cesàro statement. There are no additional arithmetic hypotheses. The companion theorem SarnakClosure.weighted_concentration proves the remaining weighted-block proposition of the [earlier Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/pull/291642).

## What the theorem says

For every compact metric space $X$, continuous self-map $T$ with zero topological entropy, continuous $f:X\to\mathbb C$, and point $x\in X$,
$$
\lim_{N\to\infty}\frac{1}{N}\sum_{n=1}^{N}\mu(n)\,f(T^n x)=0.
$$
The sum in the [original Lean statement](https://lefttosolve.com/p/wp-sarnak-conjecture/agent.txt) also includes $n=0$. Mathlib has $\mu(0)=0$. The proof uses the original cover entropy and iteration conventions.

## Why the arithmetic step now closes

1. The [compact GRH development](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) proves nonvanishing for Dirichlet $L$-functions when $\operatorname{Re}s>1/2$, with the principal pole excluded. It covers imprimitive characters as well. This proof is based on work of Levent Alpöge with Claude. [Andrew Sutherland's verification](https://math.mit.edu/~drew/shortgrh/) concerns that input.
2. [Vlado Vojdanovski's ordinary Chowla project](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d) presents a proof from Dirichlet GRH. Its downstream lemmas use precisely the preceding half-plane bound. The two definitions agree by unfolding. FromHalfPlane.lean applies the proved bound to the terminal induction and the prime estimate, then invokes the existing minimax theorem to obtain ordinary Chowla cancellation. This avoids assuming the stronger, all-plane formulation at the interface. The combined project uses no GRH axiom.
3. FromAffine.lean enumerates a nonempty finite shift set $S$ by a bijection with $\{0,\ldots,|S|-1\}$. Use unit slopes, distinct intercepts from $S$, first powers of Möbius on every form, no other forms and a constant weight of period one. The affine conclusion gives
$$
\lim_{N\to\infty}\frac1N\sum_{n=0}^{N-1}\prod_{i\in S}\mu(n+i+1)=0.
$$
Only nonempty even sets are needed. The proof transports products through the bijection and converts the complex limit to a real limit. The shift set is fixed before taking the cutoff limit.
4. The earlier SarnakBlocks proof uses these correlations to control arbitrary fixed weighted blocks. It then approximates orbit blocks by finitely many representatives using zero topological entropy. The final theorem derives the full complex result from the real bounded case.

The contribution here is assembling these formal results, specializing them to the needed estimate and checking the exact endpoint. The analytic proofs belong to the cited projects. The separate noisy-prediction estimates and [Hughes's two-point paper](https://arxiv.org/abs/2612.15815) are not dependencies.

## The block argument

Fix $0<\varepsilon\le1$ and a length $H$. For weights $|w_i|\le1$ put $a_i=\mu(n+1+i)w_i$ and $t=\varepsilon/2$. Consider
$$
P_\pm(n)=\prod_{0\le i<H}(1\pm t a_i).
$$
In $P_+ + P_-$ every odd-degree term cancels. The average of every nonconstant even-degree term tends to zero by the previous step, so the average of this sum tends to 2. If $|\sum_i a_i|\ge\varepsilon H$, at least one product is at least $\exp(\varepsilon^2 H/4)$, by $\log(1+s)\ge s-s^2$ for $|s|\le1/2$. The positive excess above $\varepsilon H$ therefore has average at most $3H\exp(-\varepsilon^2 H/4)$ for sufficiently large $N$.

Taking $d=\varepsilon^2/8$ and then $H$ sufficiently large gives the desired weighted inequality with the common exceptional budget identically zero. A zero entropy orbit admits a cover at that length with at most $\exp(dH)$ representatives for a fixed accuracy. A single cutoff works for all the finitely many representatives. Sliding the block changes the normalized average by at most $2H/N$. Take the cutoff limit with $H$ fixed, then let the tolerance go to zero. This order avoids any uniform Chowla estimate over growing shift sets.

## Verification evidence

* The two source libraries compiled from pinned revisions. Mathlib and its dependencies used a matching local cache. There were 3,286 Chowla modules and 794 GRH modules. The libraries emit warnings, which are recorded in the build logs. The new integration files were compiled with automatic implicit variables disabled and warnings treated as errors.
* A separate extraction recompiled the integration modules against those same built libraries. The originals in proof/originals are text fixtures. ExactTargets.lean imports only Mathlib. The outer declarations were changed to proposition definitions and the bodies were checked against the originals.
* A separate Lean invocation checked the conclusion against **type_of% @OMA.S_wp_sarnak_conjecture.main**. The original problem template contains a placeholder, so compiling the template for this comparison emits a warning. No proof module imports the template. The comparison and all eight audited results depend only on **propext**, **Classical.choice** and **Quot.sound**.
* The two final results were exported together. The independent Rust checker **con-ron** accepted all 238,686 declaration records in verified mode. The fresh Lean kernel also accepted the same export. The raw export has 6,807,601,218 bytes. Its SHA-256 digest is **4856c48c20282a68059bb4d88c6853928518ae03e1582a3b747b76b9dc4dbbe2**.
* These are local verification results. They do not represent a Left to Solve verdict, an independent human review, or a claim of priority. The [site's submission rules](https://lefttosolve.com/join.txt) restrict imports to the assigned module and Mathlib, with helpers in the same file. The complete proof here relies on two external libraries. No new proof PR was filed. The existing submission is the earlier block reduction and orbit-cover proof.

## Reproduce from source

Use the SarnakProof.zip archive with Python 3.9 or later, Git and elan on a Unix-like system. Allow substantial time and storage. The combined external build artifacts alone occupied about 33 GiB on the build machine. The Lean toolchain, Mathlib cache, proof export and temporary files use additional space. The machine used for this run had 24 GiB of unified memory.

~~~sh
unzip SarnakProof.zip
cd SarnakProof
python3 verify.py
~~~

The script verifies the packaged checksums, obtains the pinned Lean toolchain and Mathlib dependencies as needed, builds the two libraries, checks the new results and the original target, then exports and replays the proof. The first run needs network access for missing dependencies. Use **python3 verify.py --build-only** to run the source checks without export or replay. The verification directory contains transcripts from the recorded run. A new run writes under build.

## Replay the exported terms separately

The optional export is 994,158,926 bytes compressed with zstd. It contains the complete dependency terms of the two final theorems. Decompressing it reproduced the raw digest above. The SHA-256 digest of the compressed file is **b0b9ff148bcd608b8f571fc31834f58282310ccdb84ca514117eb8e1eb9552fe**. These digests identify this run. A fresh export on another installation may use a different ordering.

With the matching Lean toolchain and zstd installed, place Sarnak.ndjson.zst alongside the extracted SarnakProof directory. From inside that directory run

~~~sh
zstd -dc ../Sarnak.ndjson.zst > Sarnak.ndjson
shasum -a 256 -c verification/Sarnak.ndjson.sha256
python3 inspect_export.py Sarnak.ndjson
bin="$(cd proof && lean --print-prefix)/bin"
"$bin/con-ron" --verified --jobs=4 Sarnak.ndjson
"$bin/leanchecker" --from-export Sarnak.ndjson
~~~

The metadata inspection checks names and axiom records. Each checker validates the proof terms. The source build separately performs the exact problem-type comparison. See ATTRIBUTION.md for licensing, credit and the specific changes to each proof component.
