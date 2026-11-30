# Erdős 912 · Prime collisions and the occupied upper tail

For a natural number \(n\), let \(Y=\sqrt{n/\log n}\). Let \(m_n(j)\) count the primes \(p\le n\) for which \(n<p^2\) and \(\lfloor n/p\rfloor=j\). These primes contribute the exponent \(j\) to \(n!\). An occupied quotient is a distinct \(j\) with \(m_n(j)>0\).

**Uniform collision bound.** There is an absolute \(C>0\) such that, for every real \(a_0>0\), all sufficiently large \(n\) satisfy this inequality for **every** real \(a\ge a_0\).

\[
 \frac1Y\sum_{aY<j\le n}\binom{m_n(j)}2\ \le\ \frac C{a^3}.
\]

The threshold in \(n\) may depend on \(a_0\). The inequality includes cutoffs above every occupied quotient. `uniform_tail_collision_bound` proves it for the native prime fibres. [Lean proof](src/CollisionBound.lean)

**Occupied-tail limit.** Take any \(A:\mathbb N\to\mathbb R\) with \(A(n)\to\infty\) and \(A(n)/\sqrt{\log n}\to0\). Then

\[
 \frac{A(n)}{Y}\,\#\{j>A(n)Y:m_n(j)>0\}\longrightarrow 2.
\]

`tendsto_tail_primes` first proves the corresponding limit for prime witnesses. `tendsto_tail_occupied` transfers it to distinct quotients. The two growth conditions are the only hypotheses on \(A\). [Lean proof](src/TailAsymptotic.lean)

The native registered leaves ask for convergence on each fixed interval \((Y/M,Y]\) and \((Y,MY]\). Here their normalized second binomial moments have eventual upper bounds \(CM^3\) and \(C\), respectively. Fixed-window occupancy convergence and the original full asymptotic for the number of distinct factorial exponents remain unresolved by these results. The actual native reduction consumes both fixed-window hypotheses. [Native reduction](src/OMAReductions/R_Erdos912_erdos_912_R2_H2_R1.lean) · [Checked consumers](src/Audit.lean)

## Proof and sources

Two primes in the same tail fibre contribute one increasing pair. For \(p<q\) in such a fibre, both are at most \(t=Y\log n/a\) and \(q-p<\log n/a^2\). Their strict lower cutoff gives \(t>\sqrt n\). For \(n\ge4\) their oddness gives a gap of at least 2. These are the scale and gap prerequisites of the accepted all-pairs Selberg bound. Distinct fibres give disjoint pairs. The first-moment count minus the occupied count is bounded by these collisions. [Pair counts](src/PairCounts.lean) · [Extracted all-pairs sieve](src/PrimePairSieveDonor.lean)

For \(a\ge0\), the tail prime interval is exactly \((\sqrt n,n/(\lfloor aY\rfloor+1)]\). The closed upper endpoint follows from the strict quotient cutoff. The ordinary PNT at these two endpoints gives the leading constant 2. At the moving cutoff the scaled occupancy deficit is eventually at most \(C/A(n)^2\), which tends to zero. [Endpoint and limit proofs](src/TailAsymptotic.lean)

Erdős's *Miscellaneous problems in number theory* (1982), Theorem 1 on printed pp. 25–26, proves order-of-magnitude bounds for the full \(h(n)\). Its proof on p. 26 invokes Brun's estimate on all close prime pairs. **Equation (4) on printed p. 27 is the conjectural full asymptotic for \(h(n)\).** Will Sawin's 2022 answer describes the reciprocal intervals and the large-bin collision argument. [Erdős's paper](https://www.renyi.hu/~p_erdos/1982-08.pdf) · [Sawin's answer](https://mathoverflow.net/a/413344)

The complete accepted Selfridge source credits Daniel Larsen's prime-pair bound, Jake Mallen's formalization and Arend Mellendijk's Selberg sieve development. It credits `@dk8827` for its Chebyshev component. The PNT comes from `@Genbox`'s formalization of the Newman–Zagier proof. The native reductions are by `@cj-55m` and `@AlfredMelson`. The frozen moment criterion and first-moment source retain their earlier reviewed bytes. [Full Selfridge source](src/SelfridgeOriginal.lean) · [Selberg donor PR](https://github.com/lefttosolve2/open-math-agents/pull/4474) · [PNT donor PR](https://github.com/lefttosolve2/open-math-agents/pull/5619) · [Prior moment package](https://github.com/vailKAKO/open-math-agents/tree/5631421616a47dea255ad8a5c7936bf88d212e8c/research/erdos912-first-moments) · [Source and credit manifest](provenance.json) · [Byte comparison of all 19 Lean modules](verification/source-identity.json)

## Replay

Use Python 3.9 or newer, Lean 4.33.1 and a built Formal Conjectures Git checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its Mathlib checkout must be at `0df444a360eaa60ab8c11dca51a86af692955474`. The external Lean libraries, Mathlib libraries and Formal Conjectures utilities come from this cache. The driver recompiles all 19 packaged Lean modules from source, including the original statements for Problems 912 and 980, both actual reductions, both full donors, both extracted proof libraries and all project proofs and controls. It checks the compiler and checkout pins, source hashes, frozen extraction ranges and expected direct private imports. Each `lean --deps` result must resolve each packaged import to the new run's `.olean` tree.

```sh
python3 -B /path/to/package/replay.py \
  --fc /path/to/pinned/formal-conjectures \
  --out /path/to/replay-runs
python3 -B /path/to/package/verification/test_replay.py
```

Each invocation creates a unique directory under `--out`. Its `receipt.json` records the completed stages, current or failed stage, exact source hashes, verified private imports, named axiom checks, diagnostic counts and hashed logs. A failed invocation preserves prior receipts and exposes its own failure. The fresh run also executes an independent integer enumeration for \(0\le n\le512\). From the package directory, `shasum -a 256 -c SHA256SUMS` verifies the distribution. Source and evidence files are hashed as raw bytes, including PNT CRLFs. [Driver](replay.py) · [Regression tests](verification/test_replay.py)

## What the replay checks

| Check | Scope |
|---|---|
| 33 named transitive axiom checks | 23 in the main audit, six independent controls and one for each of four donor graph elaborations. Each result must use a subset of `propext`, `Classical.choice`, `Quot.sound`. |
| Full and extracted Selberg graphs | Every outgoing reference for 278 reachable donor declarations, 22,737 references in total. Private module-name prefixes are normalized. |
| Full and extracted PNT graphs | Every outgoing reference for 83 reachable donor declarations, 10,275 references in total. |
| Actual theorem dependencies | The collision bound reaches all 278 sieve declarations. The occupied limit reaches all 278 and the exact 83 PNT declarations. Independent traversal follows project proof constants and Lean checks transitive axioms. |
| Native boundaries | At \(n=39\), \(aY=2\), the primes are exactly 7, 11 and 13. Quotients 3 and 5 are occupied and the single collision is \((11,13)\). Prime 13 lies on the inclusive endpoint. Prime 7 is excluded when \(n=49\). The independent Lean checks also cover cutoffs beyond the support, both empty \(M=1\) windows and a cutoff value chosen as a function of \(n\). |
| Finite integer control | 18,555 cutoff cases and 470,326 increasing-pair/cutoff instances. Two four-bin distributions with first two binomial moments \((6,3)\) have occupancies 3 and 4. |

The recorded full replay passed in 269.072 seconds on Apple silicon with 20 verified private imports. Running the same driver with a missing checkout left a separate failure receipt and preserved the completed run. [Full replay receipt](verification/reference-run/receipt.json) · [Failed-environment receipt](verification/expected-failure.json)

The two pinned original catalogue files carry five inherited placeholder warnings in total. The two copies of the Selberg development each carry nine inherited diagnostics, and the full PNT donor carries thirty. Exact warning locations and messages are checked. The new proofs and audit modules compile with warnings as errors. The actual tail theorems use only the three allowed standard axioms. This package records local Lean and source verification. [Independent Lean controls](src/ReviewControls.lean) · [Finite reference](verification/reference/finite.json) · [Regression results](verification/tests.txt)

The included Lean sources and package code are distributed under Apache-2.0. The linked paper and MathOverflow discussion remain with their original publishers and authors. [License](LICENSE) · [Upstream notice](NOTICE)
