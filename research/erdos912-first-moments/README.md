# First prime moments in the Erdős 912 quotient windows

Let `Y = √(n/log n)`. Each prime `p ≤ n < p²` contributes a witness to the integer bin `j = ⌊n/p⌋`. For every fixed natural `M ≥ 1`, the number of prime witnesses divided by `Y` has the following limits. [First-moment theorems](src/FirstMoments.lean#L297)

| Window for `j` | First-moment limit |
| --- | --- |
| `Y/M < j ≤ Y` | `2(M−1)` |
| `Y < j ≤ MY` | `2(1−1/M)` |

The normalized number of unordered pairs of distinct primes sharing a lower-window bin is eventually at least `(2M−1)(M−1)−ε` for each fixed `M ≥ 1` and `ε > 0`. This is a one-sided estimate. At `M=2` it rules out convergence of this pair count to zero. At `M=1` both windows are empty for every `n`, at every order. [Lower pair estimate](src/FirstMoments.lean#L370) · [Checked consequences](src/IndependentAudit.lean#L35)

## Relation to the factorial problem

Erdős 912 asks for a positive asymptotic constant for the number of distinct prime exponents in `n!`. The registered reductions count each *occupied bin* once, including bins shared by several primes. The present first moment counts each of those primes. For example, at `n=14` and `M=2` the actual lower window contains just `j=2`. Its prime witnesses are 5 and 7, giving first moment 2, unordered-pair count 1 and occupied-bin count 1 before normalization. [Original statement](src/FormalConjectures/ErdosProblems/912.lean#L43) · [Registered window statements](src/OMAReductions/R_Erdos912_erdos_912_R2_H2_R1.lean#L126) · [Native collision control](src/IndependentAudit.lean#L59)

In the unchanged moment criterion, Lean index `k` sums `choose(d,k+1)` for bin multiplicity `d`, divided by `Y`. The new limits supply index zero. The independent consumers derive the actual lower and upper window statements when given all remaining fixed positive-order limits and a compatible sequence of coefficients tending to zero as the order grows. Those premises, the occupancy limits and the original factorial asymptotic remain unresolved by this package. [Frozen criterion](src/FrozenWindowMoments.lean#L180) · [Exact conditional consumers](src/IndependentAudit.lean#L16)

## Proof

For `Xₐ = n/(⌊aY⌋+1)`, the first-moment numerator on `aY < j ≤ bY` is the number of primes in `(max(⌊√n⌋,Xᵦ),Xₐ]`. The natural-number difference of the two inclusive prime counts handles reversed and empty intervals as well. The strict square cutoff excludes `p=7` at `n=49`. For fixed `a>0`, `Xₐ` eventually exceeds `√n` and `log Xₐ / log n → 1/2`. The prime number theorem then gives `π(⌊Xₐ⌋)/Y → 2/a`. Subtracting endpoint limits gives the two displayed constants. The pair estimate follows by summing `choose(d,2) ≥ (μ−1/2)d−μ²/2` with `μ=2M` and bounding the number of bins. [Finite identity](src/FirstMoments.lean#L224) · [Endpoint estimate](src/FirstMoments.lean#L127) · [Square-boundary control](src/IndependentAudit.lean#L83)

## Replay

Use Python 3.8 or later, Lake, Lean `v4.33.1` and a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its external libraries include Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and `FormalConjecturesUtil`. From the package directory, run the following with your checkout path. [Pinned checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
shasum -a 256 -c SHA256SUMS
python3 -B replay.py --fc /path/to/formal-conjectures --output ../erdos912-first-moment-runs
python3 -B test_receipts.py
```

Each invocation prints its own receipt path before checking the inputs. It verifies the pinned sources, rebuilds all eight bundled Lean modules in a fresh directory and checks their seven local imports. The receipt records the compiler diagnostics and SHA-256 for each stage log, even if a stage fails. The archived run completed in **83.633 seconds**. The original Formal Conjectures file emitted its three inherited placeholder warnings. The other seven modules passed with warnings treated as errors. All 15 axiom reports list exactly `propext`, `Classical.choice` and `Quot.sound`. [Replay driver](replay.py) · [Archived receipt with stage log paths](verification/full-replay.json) · [Audit output](verification/logs/IndependentAudit.log)

## Prime number theorem provenance

The package uses `OMAPNT.tendsto_primeCounting_div` from the merged Erdős 980 Lean proof by `@Genbox`. Its 61,868-byte Newman–Zagier section is copied byte for byte from lines 4–1195 of the complete 215,592-byte source. The extraction replaces the import header with a Mathlib-only header. The complete donor has SHA-256 `f6c823602d7f9d14ee5669a55399606a6b93ae2d19391c05348405b6d21a44a9`. [Pinned full source](https://github.com/lefttosolve2/open-math-agents/blob/c9fa7b3e6376772822bd048083eaeb5debed11a0/proofs/Erdos980.erdos_980.variants.erdos_two.lean) · [Genbox's merged PR](https://github.com/lefttosolve2/open-math-agents/pull/5619) · [Extraction notice](src/PrimeNumberTheoremDonor.lean.notice) · [Zagier's account](https://doi.org/10.1080/00029890.1997.11990704)

The prior independent review rebuilt the complete donor in 70.884 seconds and compared its elaborated PNT with the extracted module. All 83 reachable donor declarations and all 10,275 direct dependency edges agreed, including generated proof declarations. This package rebuilds the extracted section and compares the resulting graph to that archived full-donor reference. The normalized graph has SHA-256 `87085c1649bbefed68419600317616d28c6c7795254a2e30ccd0964eaa51f805`. [Historical comparison](verification/donor-comparison.json) · [Full-donor dependency graph, compressed JSON](verification/donor-graph.json.gz) · [Fresh graph audit](src/GraphExtracted.lean)

The Formal Conjectures Authors supplied the original statement. `@cj-55m` supplied the large-prime quotient reduction and `@AlfredMelson` the two-window reduction. The proof uses the previous research package's frozen moment criterion. Will Sawin describes the reciprocal intervals and the occupancy question in his discussion of the factorial problem. The first-moment proof credits its endpoint auxiliary, and the independent audit checks the actual native consumers and boundaries. The package preserves the upstream source headers and notice under Apache 2.0. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/27957) · [Window reduction](https://github.com/lefttosolve2/open-math-agents/pull/33918) · [Previous criterion](https://github.com/vailKAKO/open-math-agents/blob/32279986f52b8f9adb7a6b4d9eb0a75842ac5473/research/erdos912-moments/src/ReviewedMoments.lean) · [Sawin's discussion](https://mathoverflow.net/a/413344) · [License](LICENSE) · [Notice](NOTICE)
