# Sarnak’s Möbius disjointness conjecture in Lean

[**Theorem**](proof/Sarnak.lean) · [Proof outline](PROOF.md) · [Verification logs](verification) · [Source credits](ATTRIBUTION.md) · [Proof export](https://github.com/Norm90732/sarnak-lean/releases/tag/v1.0.0)

For every continuous map $T$ of a compact metric space with zero topological entropy, every continuous complex-valued $f$ and every point $x$, the Lean theorem `SarnakClosure.sarnak` proves

$$
\lim_{N\to\infty}\frac{1}{N}\sum_{n=1}^N\mu(n) f(T^n x)=0.
$$

The [exact Left to Solve target](https://lefttosolve.com/p/wp-sarnak-conjecture/agent.txt) sums from zero, where the Möbius function vanishes. The library also proves `SarnakClosure.weighted_concentration`, the arithmetic hypothesis H2 from [PR #291642](https://github.com/lefttosolve2/open-math-agents/pull/291642).

Norm90732 with Codex combined the [compact GRH formalization](upstream/grh/grh-compact) of work by Levent Alpöge with Claude and [Vlado Vojdanovski’s ordinary Chowla project](upstream/chowla). The [half-plane proof](proof/FromHalfPlane.lean) supplies the nonvanishing estimate needed for ordinary correlations. The [affine specialization](proof/FromAffine.lean) yields even Möbius correlations. A [weighted block argument](proof/SarnakBlocks.lean) then gives the dynamical conclusion. The analytic inputs and all adaptations are [credited separately](ATTRIBUTION.md).

## What has been checked

The [source audit](verification/audit.log) and [target comparison](verification/original-type.log) report only `propext`, `Classical.choice` and `Quot.sound`. The [independent Rust checker](verification/con-ron.log) accepted 238,686 declaration records. A [fresh Lean kernel](verification/kernel.log) also accepted the export. These are local checks. The [standard Left to Solve checker](review) excludes a custom library import. This repository makes the full result available for independent review.

## Replay the released proof

Use Python 3.9+, zstd and an installed Lean 4.35.0 release. Download [Sarnak.ndjson.zst](https://github.com/Norm90732/sarnak-lean/releases/download/v1.0.0/Sarnak.ndjson.zst) into the project root. Allow at least 7 GB of temporary space. From that directory run

```sh
python3 replay.py Sarnak.ndjson.zst --kernel
```

The script checks both SHA-256 digests, inspects the theorem and axiom records, then runs `con-ron --verified` and `leanchecker --from-export`. Omit `--kernel` for just the independent checker. Use `--lean-bin /path/to/bin` for a non-elan toolchain. Replay checks proof terms. The next procedure separately compares the statement with the original.

## Build and compare from source

Use Git and elan on a Unix-like system. The checkout includes both upstream source trees needed by the proof. The manifest pins Mathlib and its dependencies. Expect a substantial first build. The dependency build products alone took about 33 GiB on the original machine with 24 GiB of memory.

```sh
lake exe cache get
LEAN_NUM_THREADS=6 lake build Sarnak:static
python3 compare.py
```

The [Lake library](lakefile.toml) exposes `import Sarnak`. The static archive holds compiled code. Lean checks the theorems through their declarations. The comparison runs in a separate directory with the original problem template and checks the axioms of the exact wrapper `OMA.solution`.

For the original two-project build, export and both kernel checks, use `python3 verify.py` in a fresh checkout instead. See the [proof and reproduction notes](PROOF.md) for details. A new export may order declarations differently.

## License

Apache 2.0. See [LICENSE](LICENSE), [LTS-NOTICE](LTS-NOTICE) and [ATTRIBUTION.md](ATTRIBUTION.md) for sources, changes and notices.
