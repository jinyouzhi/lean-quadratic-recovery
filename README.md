# Quadratic measurements in Lean

**Jin, Youzhi** · [jinyouzhi.lyg@gmail.com](mailto:jinyouzhi.lyg@gmail.com) · Research preprints · 27 December 2026

How much can one infer from quadratic measurements after rounding or losing a reading? These two studies give sharp bounds for specific observation models. Both papers include a guide to the corresponding Lean statements.

| Study | Manuscript | Formal results | 中文说明 |
|---|---|---|---|
| Triangular sums from quantized autocorrelation moments | [PDF](triangular-moments/paper/precision.pdf) · [TeX](triangular-moments/paper/precision.tex) | [Precision law](triangular-moments/TriangleMoments/High/Crossover.lean) · [32-point design](triangular-moments/TriangleMoments/High/Design32.lean) | [观测精度与选阶](triangular-moments/README.md) |
| Three supplementary rows for nonnegative phase retrieval | [PDF](ow04-certificate/paper/recovery.pdf) · [TeX](ow04-certificate/paper/recovery.tex) | [Three-row construction](ow04-certificate/Joint.lean) · [Alternative designs](ow04-certificate/OW04Recovery.lean) | [单次擦除恢复](ow04-certificate/README.md) |

**Review and AI disclosure.** Neither preprint has been peer reviewed. OpenAI Codex contributed substantially to the mathematical reasoning, the Lean proofs, the computational experiments and the manuscript text. Lean checks the formal statements. The link between the exposition and the formal model, the Python implementations and the literature comparisons warrant independent review.

## 1. Which powers should be measured?

For a balanced real signal of length $N$ subject to amplitude, short-window and progression bounds, the target is the sum of products $a_i a_j$ over positive indices with $i+j\le N$. The observations are autocorrelation moments rounded to $b$ binary fractional bits per entry.

- With all powers and lags available, Theorem 1 gives matching bounds up to absolute factors on the **minimax error over arbitrary estimators** for sufficiently large $N$ and $120b\le N$.
- With the first $N-k$ powers at lag $k$, Theorem 7 gives the **optimal affine error** up to absolute factors under $N\ge32$ and $8N\,2^{-b}(2N)^N\le1$.
- Theorem 11 gives a concrete change of powers. For $N=32$ and $b\ge200$, 447 of 528 measurements stay in place. Replacing the other 81 yields a linear estimator whose worst-case absolute error is strictly below $1/256$ of that of each affine estimator on the original table. The comparison concerns worst cases at fixed sample count and precision. Performance on individual inputs can differ.

The [order table](triangular-moments/design32.json), [exact interpolation check](triangular-moments/design32.py) and [worked example](triangular-moments/docs/design32-zh.md) reproduce the finite design.

## 2. What survives one known erasure?

The input is a nonnegative vector of length 171. Each reading is the square of a real linear functional. One reading may be missing, and its location is known.

| Fixed starting table | Supplement | Total rows |
|---|---|---:|
| 181 prescribed sign rows | 3 strictly positive real rows | 184 |
| All 184 sign rows | 2 real rows | 186 |
| All 184 sign rows | 9 binary rows | 193 |

Each design recovers every nonnegative vector. The numbers of added rows are minimal for the stated starting tables and coefficient classes. The [decoder](ow04-certificate/decode.py) uses exact rational and quadratic-field arithmetic. The stability theorem supplies an existence bound for each fixed table.

The original sign-only solution to OW04 is due to **bfvx**. It covers inputs with at least three positive coordinates. The extension also uses OW01 results of **the-little-bee**. The [source notes](ow04-certificate/PROVENANCE.md) identify the reused proofs and their authors.

## Reproducing the checks

Use Linux, Git, Bash, elan and Python 3.10 or later. Install NumPy in the Python environment for the second project. The projects pin Lean 4.36.0 and the same [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run each command from the repository root. Fetching the dependency caches requires network access on a fresh machine. Keep the lockfiles unchanged.

```sh
sha256sum --check --quiet SHA256SUMS
(cd triangular-moments && lake env lean --version && lake exe cache get && bash check.sh)
(cd ow04-certificate && lake env lean --version && lake exe cache get && bash check.sh)
```

Each script rebuilds the project's Lean sources in a new output directory. Set `TRI_JOBS=1` or `OW_JOBS=1` to serialize compilation. To rebuild the manuscripts, run `tectonic precision.tex` or `tectonic recovery.tex` in the corresponding `paper/` directory.

| Project | Lean library modules | Theorems audited for axioms | Other checks |
|---|---:|---:|---|
| [Triangular moments](triangular-moments/docs/verification.json) | 171 | [163](triangular-moments/docs/axioms.txt) | 12 Lean examples, 9 Python tests, 528 interpolation identities |
| [Erasure recovery](ow04-certificate/docs/verification.json) | 69, including 45 upstream | [79](ow04-certificate/lean-audit.txt) | 8 Python tests including 747 erasure positions, 2 integer computations |

The audits allow only `propext`, `Classical.choice` and `Quot.sound`. Four deprecation warnings in the upstream OW01 sources are retained to keep those files byte-identical to their published versions.

## Credits and scope

Amaori posed JT08 and OW04 in the TriangleLogSaving project of [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). The results here concern real signal models. They do not establish any assertion about representations by primes.

See the [moment problem sources](triangular-moments/docs/PROVENANCE.md) and [phase retrieval sources](ow04-certificate/PROVENANCE.md). Please credit the original contributors when referring to their results.

## Citation and rights

Please cite the relevant preprint as **Jin, Youzhi (2026)** with its title and a link to the paper above. When referring to a specific Lean proof, include the Git commit identifier.

The author retains copyright in the preprints. The accompanying proofs and programs are available for local verification. Upstream sources retain their existing licenses. See [rights and third-party materials](RIGHTS.md) for details.
