# Erdős 101 and the four-partite peeling step

`Erdos101Peeling.exact_counterexample` proves that the registered peeling premise `Erdos101.erdos_101.R37.H2.R2.H2.R1.H1` is false. Its finite configuration of real affine lines satisfies every input condition. Every choice of retained parts and lines fails at least one output condition. The original Erdős 101 problem asks for an asymptotic bound on four-point lines in a set with no five collinear points. The witness contains five collinear points, so the original question remains open here. [Exact counterexample](src/PeelingCounterexample.lean#L361) · [Registered H1](src/OMAReductions/R_Erdos101_erdos_101_R37_H2_R2_H2_R1.lean#L37) · [Original problem](src/FormalConjectures/ErdosProblems/101.lean#L37)

## Why peeling fails

The registered premise allows any finite family of affine subspaces of the real plane. This example uses five bands of 6,400 ordinary affine lines. For band `g` the equations are `y = 100000*g + 100*b + a*x`, with `a,b ∈ {0,…,79}`. In part `i ∈ {0,1,2,3}`, band `i` contributes its line intersections with `x = 100*i+1`. Each other band contributes a grid of 320 points at `x = 100*i`. Separated ordinate ranges ensure every input line hits exactly one point of each part. At the shifted abscissa the ordinate modulo 100 identifies the slope, and its full value identifies the intercept. Thus each line in bands 0 through 3 has a point that lies on no other input line. [Real affine lines](src/PeelingCounterexample.lean#L82) · [Singleton traces](src/PeelingCounterexample.lean#L321) · [Private points](src/PeelingCounterexample.lean#L341)

Take `n = 7680` and `c = 5/9216`. Each part has 7,680 points, the parts are disjoint and the 32,000 lines attain the input requirement `c*n²`. If a proposed `A′` retains a line from the first four bands, the singleton-trace condition forces its private point into the corresponding subset `U i`. Its degree in `A′` is at most one. The required degree `(c/4)*n = 25/24` forces an integer degree of at least two. Therefore `A′` can contain at most the last band's 6,400 lines. It must contain at least `(c/4)*n² = 8000`. This contradiction applies to every allowable `U` and `A′`. [Quantified argument](src/PeelingCounterexample.lean#L128)

## Parent hypotheses and boundary checks

The actual parent assumes strict x-ordering, `NonCollinearFor 5` and a hereditary four-point-line bound. It uses the full intersection of the two secant families and quantifies over all sufficiently large `n`. The counterexample is x-ordered. The scope control shows that its union contains the five distinct points `(0,400000+100k)` for `0 ≤ k < 5`. The registered implication from `H1` and its sibling `H2` to the parent remains valid. [Parent statement](src/OMAReductions/R_Erdos101_erdos_101_R37_H2_R2.lean#L33) · [Use of H1](src/OMAReductions/R_Erdos101_erdos_101_R37_H2_R2_H2_R1.lean#L176) · [Five collinear points](src/ScopeAudit.lean#L11)

At `c = 1/1920` with the same configuration, the required minimum degree equals one. Keeping all 32,000 lines and just their incident points in each part satisfies every conjunct of the peeling conclusion. A separate integer-coordinate enumeration checks all 128,000 line–part intersections and finds that the four incident-point sets have sizes 6,720, 7,036, 7,352 and 7,668. [Lean boundary control](src/BoundaryControl.lean#L11) · [Independent enumeration](check_witness.py) · [Enumeration results](verification/incidences.json)

## Replay

Use Python 3.8 or later, Lake, Lean `v4.33.1` and a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It supplies the external libraries, including Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and `FormalConjecturesUtil`. From the package directory run these commands, replacing the checkout path with your own. [Pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
shasum -a 256 -c SHA256SUMS
python3 -B replay.py --fc /path/to/formal-conjectures --output ../erdos101-peeling-runs
python3 -B test_receipts.py
```

The driver verifies source identities and the coordinate enumeration, then recompiles all seven bundled Lean modules in a fresh directory. It checks that the six bundled imports resolve to objects from the same run. Each invocation prints the path to its own `replay.json` before checking the inputs. The receipt records the source hashes, last stage, compiler output, timings and axiom reports. Earlier runs retain their receipts when a later attempt succeeds or fails. [Driver](replay.py) · [Provenance and source hashes](provenance.json)

The archived replay passed in **39.193 seconds**. The original statement produced its inherited warning at line 47. The other six modules compiled with warnings treated as errors. The five audits in `ScopeAudit` and the independent boundary audit each returned exactly `propext`, `Classical.choice` and `Quot.sound`. At the 2026-11-30 check, the upstream official route for a step disproof was unavailable and the exact desk command returned `not_found_or_solved`. This package records a local research verification. [Fresh replay](verification/full-replay.json) · [Desk response](verification/desk-response.txt)

## Sources and license

The Formal Conjectures Authors supplied the original Lean statement. The Left to Solve sources supply all three registered reductions. `R37` credits `@Hankyone` in its header. The defining reducer and its two ancestors are pinned to `0cf97b59e5dfdbf17d627701f0720c51202aacd7`. [Original source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/101.lean) · [R37](https://github.com/lefttosolve2/open-math-agents/blob/0cf97b59e5dfdbf17d627701f0720c51202aacd7/reductions/Erdos101.erdos_101.R37.lean) · [Parent reducer](https://github.com/lefttosolve2/open-math-agents/blob/0cf97b59e5dfdbf17d627701f0720c51202aacd7/reductions/Erdos101.erdos_101.R37.H2.R2.lean) · [Defining reducer](https://github.com/lefttosolve2/open-math-agents/blob/0cf97b59e5dfdbf17d627701f0720c51202aacd7/reductions/Erdos101.erdos_101.R37.H2.R2.H2.R1.lean)

The geometry proof unit constructed the affine configuration, the quantified contradiction and the collinearity control. A separate contributor supplied the 2,217-byte grid-arithmetic proof fragment retained in the frozen counterexample. An independent verifier supplied the positive degree-one control and direct equation enumeration. The replay driver adapts the hash and module checks used in the fork's earlier research packages. Apache 2.0 and the retained upstream notice apply. [License](LICENSE) · [Upstream notice](NOTICE)
