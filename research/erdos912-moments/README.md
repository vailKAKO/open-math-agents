# Binomial moments for the quotient windows in Erdős 912

This package proves a finite estimate for occupied bins and a conditional convergence theorem for the two registered quotient windows of Erdős problem 912. Erdős's equation (4) asks for some positive asymptotic constant for the number of different exponents in `n!`. The convergence of the native prime moments and the decay of their limiting values remain hypotheses of this package. [Erdős, pp. 25–26](https://combinatorica.hu/~p_erdos/1982-08.pdf) · [Pinned original statement](src/FormalConjectures/ErdosProblems/912.lean)

## Result and remaining arithmetic

Let `Y = sqrt(n/log n)`. A bin `j` is occupied if some prime `p ≤ n` with `n < p*p` has natural quotient `n/p = j`. For a fixed integer `M ≥ 1` the lower window is `Y/M < j ≤ Y` and the upper window is `Y < j ≤ M*Y`. The registered statements ask for the limit of the occupied-bin count divided by `Y` in each window. Each distinct quotient is counted once. [Native H1](statements/H1-native.txt) · [Native H2](statements/H2-native.txt) · [Actual registered reduction](src/OMAReductions/R_Erdos912_erdos_912_R2_H2_R1.lean#L125)

Write `m(n,j)` for a bin's prime multiplicity and `B_k(n)` for the sum of `choose(m(n,j), k+1)` over the window, divided by `Y`. The proof bounds the difference between the normalized occupied count and the alternating sum of `B_0(n), …, B_(K−1)(n)` by `B_K(n)`. For a bin of positive multiplicity d, the signed error is `(-1)^K * choose(d-1,K)`. Pascal's identity bounds its absolute value by `choose(d,K+1)`. The proof fixes `K` using decay of the limiting next moment, then uses only finitely many fixed-order limits to obtain convergence. [Finite estimate and limit argument](src/ReviewedMoments.lean#L17)

For each side, fixed `M ≥ 1`, and fixed order `k`, the needed estimate counts increasing `(k+1)`-tuples of primes together in one reciprocal interval of that window. For bin `j > 0` the interval has endpoints

```text
max(floor(sqrt(n)), floor(n/(j+1))) < p ≤ floor(n/j)
```

If the aggregate count is `Y * μ_k + o(Y)` for every fixed order and `μ_k → 0` as `k → ∞`, the package proves the corresponding registered window limit. Its `parent_of_moments` uses both families of assumptions to obtain the equality of the normalized total's liminf and limsup via the actual `R2.H2.R1.main`. The original asymptotic consumer also takes the positive lower bound as a separate premise. [Prime-fiber identity](src/ReviewedMoments.lean#L118) · [Conditional conclusions](src/ReviewedMoments.lean#L183) · [Independent exact consumer](src/IndependentAudit.lean)

Will Sawin identified the reciprocal intervals and the role of prime moments at the transition scale. Gallagher's conditional result concerns an average over interval starts. Transferring such an estimate to the specified moving bins requires an additional arithmetic argument. The package credits `@cj-55m` for the large-prime quotient reduction and `@AlfredMelson` for the two-window reduction. [Sawin](https://mathoverflow.net/a/413344) · [Gallagher](https://www.cambridge.org/core/journals/mathematika/article/on-the-distribution-of-primes-in-short-intervals/DCE557AC8750333E68426FCEEC11858C) · [Parent reduction #27957](https://github.com/lefttosolve2/open-math-agents/pull/27957) · [Window reduction #33918](https://github.com/lefttosolve2/open-math-agents/pull/33918)

## Replay

Use Python 3, the installed Lean 4.33.1 compiler, and a prepared Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and other build dependencies. The driver uses that cache for external imports and builds all five included Lean modules from source into a fresh temporary overlay. It verifies source hashes and the first four modules' import chain through the independent audit. The pinned original FC file has three placeholder warnings. Warnings are errors for the two reductions, proof and independent audit. The driver requires exactly the recorded 18 axiom reports, all using `propext`, `Classical.choice` and `Quot.sound`. [Source provenance](provenance.json) · [Measured replay](verification/full-replay.json)

```sh
python3 replay.py --fc /path/to/formal-conjectures --out ./runs
shasum -a 256 -c SHA256SUMS
```

Use `--lean /path/to/lean` to select the installed compiler directly. Every invocation creates a unique output directory. It records `started.json`, stage logs, and a final `receipt.json` with the source identities, elapsed times, and audit results. A failed replay records its active stage and error in its own receipt and exits nonzero. A run with only a start record is incomplete. [Replay driver](replay.py)

The Lean audit checks the exact conditional consumers, square and reciprocal endpoints, deduplication of prime witnesses, empty fibers, and both empty windows at `M=1`. A separate Python probe independently enumerates small prime fibers and tests finite remainders. Its samples also give two multiplicity arrays with the same first two moments and different occupied counts. Run it with `python3 verification/finite_probe.py`. Those examples and the Lean kernel replay have separate verification records. [Kernel controls](src/IndependentAudit.lean) · [Finite probe](verification/finite_probe.py) · [Finite probe output](verification/finite-probe.txt)

The included upstream source files preserve their Apache 2.0 licensing, attribution notice, and original headers. [License](LICENSE) · [Notice](NOTICE) · [File hashes](SHA256SUMS)
