# Casas–Alvero in degrees 4pᵏ

Let `K` be any field of characteristic zero and let `P` be a monic polynomial of degree `d = 4 * p ^ k`, where `p` is prime, `p ∉ {3, 5, 7}`, and `k` is a natural number. If `P` shares a nontrivial factor with its Hasse derivative of each order `i < d`, then there exists `a ∈ K` with `P = (X − a)^d`. The Lean theorem `CasasAlveroGoodPrime.four_mul_prime_power` uses the original `CasasAlvero.HasCasasAlveroProp` definition. It includes `k = 0`, `p = 2`, and, for example, degree 44 with `p = 11` and `k = 1`. [Quartic theorem](src/ReviewedQuartic.lean#L510) · [Original definition](src/FormalConjectures/Paper/CasasAlvero.lean#L55)

This is a research formalization of a known family. Mustapha Chellali records the quartic range in the abstract of his paper on degrees `5p^e`. Jan Draisma and Johan P. de Jong corrected their Theorem 7 to exclude 5 in the quartic case and credited Christiaan van de Woestijne for the observation. [Chellali, 2012](https://arxiv.org/abs/1211.2059v1) · [Draisma–de Jong erratum, 2011](https://math-unibe.ch/jdraisma/publications/erratumcasasalvero.pdf)

## What remains for the original theorem

The registered `R2.H2` asks for every degree `d ≥ 4`. The package proves `large_degree_from_complement`, which yields that exact `H2` when supplied with a proof for every `d ≥ 4` outside this family. Applying the registered `R2.main` to recover the full original statement also takes `R2.H1`, its small-degree premise for `d ≤ 3`. Both premises are visible in `IndependentQuartic.originalWithRemainingDegrees`. This package leaves them as hypotheses. Its recorded status is a local research replay. [Registered reduction](src/OMAReductions/R_CasasAlvero_casas_alvero_conjecture_R2.lean#L23) · [Large-degree consumer](src/ReviewedQuartic.lean#L528) · [Application to the pinned original type](src/IndependentQuarticAudit.lean#L12)

## Proof and boundary checks

The proof passes to an algebraic closure, where each derivative has a common root with `P`. The choice of root may depend on the order. Valuation reduction would send a counterexample to a monic polynomial in characteristic `p` with roots 0 and 1. Frobenius and the Hasse derivative relations force its nonzero coefficients onto exponents divisible by `p^k`. Contracting those exponents gives a quartic with the same normalized roots and the required common roots. Quartic coefficient identities exclude it in the allowed characteristics. In characteristic zero the coefficient of degree `d − 1` then recovers the pure-power root as `−P.nextCoeff / d` in `K`. [Contraction and descent](src/ReviewedQuartic.lean#L304) · [Quartic obstruction](src/ReviewedQuartic.lean#L444)

The independent controls construct normalized quartics `X⁴ − X` over `𝔽₃`, `X⁴ − X²` over `𝔽₅`, and `X⁴ + X² + 5X` over `𝔽₇`. These examples explain the residue-characteristic exceptions in the lifting argument. A fourth control rules out such a quartic over `𝔽₂`. All four are statements about the auxiliary finite fields. [Formal controls](src/IndependentQuarticAudit.lean#L81)

## Reproduce the proof

Use Python 3.8 or newer, Lake, Lean `v4.33.1`, and a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its manifest pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. The checkout supplies compiled external libraries, including `FormalConjecturesUtil`. In the package directory, run these commands, replacing the checkout and report paths as appropriate. [Pinned checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
shasum -a 256 -c SHA256SUMS
python3 -B replay.py --fc /path/to/formal-conjectures --report /path/to/quartic-run.json
python3 -B test_reporting.py
```

The driver verifies the five bundled source identities, the retained donor bytes, the specified host file hashes and the Lean compiler commit. It builds the original, reduction, donor, quartic result and independent checks in a fresh temporary directory. It checks that all six bundled imports resolve to objects from this run. The JSON report records the source hashes, Lean output, axiom dependencies, elapsed times and failing stage whenever a check fails. [Replay driver](replay.py) · [Provenance and pinned sources](provenance.json)

The archived all-source replay passed in **33.521 seconds**. The original Formal Conjectures file emitted four warnings for its placeholder theorem declarations. The registered reducer emitted one style warning at line 41. The donor, quartic proof and controls compiled with warnings treated as errors. The six axiom reports in the proof and eleven in the independent checks each list exactly `propext`, `Classical.choice` and `Quot.sound`. The independent check compared the seven reachable donor declarations and their direct dependencies after renaming the private module prefix. [Full replay report](verification/full-replay.json)

## Credits and license

The original source credits the Formal Conjectures Authors. The registered reduction credits `@dogaozden`. The full double-prime-power Lean donor credits `@nitdaman` (PR #1128) and builds on work by Hans-Christian Graf von Bothmer, Oliver Labs, Josef Schicho and Christiaan van de Woestijne. The quartic proof retains the donor's first 11,412 bytes, beginning at byte offset 62 in the new file. Its inherited introductory comment describes the donor result. The adjacent modification notice identifies the quartic additions. [Original statement](src/FormalConjectures/Paper/CasasAlvero.lean) · [Reduction at its upstream commit](https://github.com/lefttosolve2/open-math-agents/blob/f42c87efe34c0c1056e6c9040757b7042920b5ab/reductions/CasasAlvero.casas_alvero_conjecture.R2.lean) · [Published donor](https://github.com/lefttosolve2/open-math-agents/blob/66c6e80b4bf88b32fdb043b3dd98eeebbd29c1eb/proofs/CasasAlvero.casas_alvero.double_prime_power.lean) · [Modular method](https://arxiv.org/abs/math/0605090) · [Modification notice](src/ReviewedQuartic.lean.notice)

The package is licensed under Apache 2.0. Its reporting code adapts the existing Erdős 1070 research driver. Upstream source headers and the Left to Solve notice are included. [License](LICENSE) · [Upstream notice](NOTICE) · [Replay driver source](https://github.com/vailKAKO/open-math-agents/blob/50026e05f115f7981fa0254b8764e95f18cc39a3/research/erdos1070/replay.py)
