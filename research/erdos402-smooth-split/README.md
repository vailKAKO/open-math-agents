# Two counterexamples to the smooth-case split for Erdős 402

The registered diagonal hypothesis fails on $A=\{1,2,4,8,16\}$. The registered distinct-pair hypothesis fails on $A=\{1\}$. Both sets satisfy every input restriction and have witnesses to their smooth-case parent and the original Graham inequality. The frozen Lean proof checks both negations against the merged definitions. [Counterexamples](src/Counterexamples.lean) · [Defining reduction](https://github.com/lefttosolve2/open-math-agents/blob/55f5621eee3efb42ad720ce89c0d769dfb5072ec/reductions/Erdos402.erdos_402.R1.H2.R1.lean)

For each nonempty finite set of positive natural numbers with gcd one and $2p<|A|$ for every prime divisor of every member, the parent asks for an ordered pair $a,b\in A$ satisfying $\gcd(a,b)\le a/|A|$. The quotient is rational. In the five-element set every prime divisor equals two, and $4<5$. A diagonal pair would require $a\le a/5$ with $a>0$. The distinct pair $(16,1)$ works. In the singleton there are no prime divisors, and $(1,1)$ works at equality. [Native parent](https://github.com/lefttosolve2/open-math-agents/blob/55f5621eee3efb42ad720ce89c0d769dfb5072ec/reductions/Erdos402.erdos_402.R1.lean) · [Exact diagonal clause](native/diagonal_H1.txt) · [Exact distinct clause](native/distinct_H2.txt)

The corrected case split takes place after $A$ is given. Its formal equivalence is `parent_iff_nontrivialDistinct`. At cardinality one the parent's existing singleton lemma supplies a witness. At cardinality at least two every successful witness is distinct. The independent `least_nonsingleton_size` theorem establishes that five is the least admissible nonsingleton cardinality. The remaining positive Lean obligation is `NontrivialDistinct` for every admissible nonsingleton. [Independent controls and native consumers](src/NativeControls.lean) · [Exact parent clause](native/parent_H2.txt)

Graham's inequality is a published theorem. Balasubramanian and Soundararajan prove the normalized version for $N\ge5$ in Theorem 1.1 and discuss the smaller cardinalities in their introduction. This research artifact proves two negative reduction statements. Its original-source consumer retains the separate parent hypotheses explicitly. Official step-disproof checking, a hosted CI verdict and an upstream submission are unclaimed. [Original formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/402.lean) · [Primary paper, p. 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa75/aa7511.pdf#page=2)

## Reproduce the check

Use Python 3.9 or later and an initialized Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its installed Lean 4.33.1 toolchain and pinned support-library caches. From this package, run

```sh
python3 -I -B replay.py --fc /path/to/formal-conjectures --output /path/to/replay-runs
python3 -I -B verification/test_replay.py
shasum -a 256 -c SHA256SUMS
```

Each replay creates a fresh directory with an atomic receipt and logs. It builds the original, both merged reductions, the frozen proof, independent consumers and audits. Every packaged import resolves to an object built in that directory. The Lean standard library, pinned Lake dependencies and Formal Conjectures utility modules provide external support. The driver checks the full transitive axiom inventory and seven dependency traces, runs the rational arithmetic controls and replays the six post-original modules using Lean's separate kernel checker. The original catalogue supplies three positive `sorryAx` controls. [Pins and source identities](provenance.json) · [Archived fresh receipt](verification/reference-run/receipt.json) · [Independent review](REVIEW.md)
