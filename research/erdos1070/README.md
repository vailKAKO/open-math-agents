# A quantitative limit for Erdős problem 1070

For a finite point set in the Euclidean plane, join two points whenever their distance is exactly one. Let $f(n)$ be the least possible independence number of this graph over all sets of $n$ distinct points. Lean proves that

$$\lim_{n\to\infty}\frac{f(n)}{n}=L,\qquad 0\le L\le\frac{1000000018}{4000716307}<\frac14.$$

The exact value of $L$ remains unresolved. The registered problem `Erdos1070.erdos_1070.parts.i` asks for that value. This research package proves an upper bound on the original sequence and identifies its limit with the infimum of the independence ratios of all nonempty finite planar configurations. The difference between one quarter and the certified bound is exactly $716235/16002865228$. [Original question, p. 171](https://users.renyi.hu/~p_erdos/1987-27.pdf#page=5) · [Registered definitions](src/FormalConjectures/ErdosProblems/1070.lean) · [Infimum proof](src/Exact1070Consumer.lean)

For each real $c>1000000018/4000716307$ and every sufficiently large $n$, some $n$-point set has independence ratio strictly below $c$. The threshold in $n$ may depend on $c$. The four unconditional declarations in namespace `Unit08.Erdos1070` are `normalized_limit_upper`, `not_tendsto_quarter`, `eventually_lt_of_ratio_lt`, and `eventually_exists_configuration_lt`. [Numerical theorems](src/ExactNumerical1070.lean)

## Proof and credits

The accepted proof by `@iskan-ai` supplies attainment at each size and subadditivity. Fekete's lemma gives convergence of $f(n)/n$. Attainment identifies the limit with the infimum over configurations. The averaging proof adapts `@ysanatomic`'s finite-motion argument to an arbitrary guaranteed density at most one. The resulting inequality bounds this density by the ratio of the certificate's constant term to its singleton coefficient. [Subadditivity source](src/AcceptedSubadditivity1070.lean) · [Matolcsi, Ruzsa, Varga and Zsámboki](https://arxiv.org/abs/2311.10069) · [Accepted averaging proof](https://github.com/lefttosolve2/open-math-agents/pull/5657) · [Transfer proof](src/Transfer1070.lean)

**Ákos Dúcz and Dániel Varga** constructed the 29-point graph and the rational dual certificate. Their Lemma 1 gives a geometric fractional chromatic number greater than 4.0007. The dual solution in their supplement has objective value $4000716307/1000000018$. Its reciprocal gives the independence-density bound. An independent comparison matched all 16,859 nonzero signed rows, including both masks and their order within each row, against the public supplementary data. The source manifest records the archive hash and the identities of the files used in that comparison. [Paper, §4](https://arxiv.org/html/2606.28157v1#S4) · [Authors' supplement](https://users.renyi.hu/~akos/ep1070/) · [Source provenance](provenance.json)

`@Genbox` provided the accepted Lean checker for the finite certificate. The packaged adaptation exposes the two integer coefficients and retains 518,489 bytes of complete lines from the accepted proof. Its inherited header spells the first author's given name “Ágoston.” The correct credit is **Ákos Dúcz**. The archived Lean source preserves the reviewed bytes. The manifest records the original and adapted identities. [Accepted finite checker](https://github.com/lefttosolve2/open-math-agents/pull/8732) · [Packaged certificate](src/SnailCertificate.lean) · [Adaptation history](provenance.json)

## Replay

Use Python 3, Lean 4.33.1, and an existing Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its ordinary Lake dependencies built. Its manifest pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. The driver verifies the compiler revision, package sources and specified host source hashes. [Pinned checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Driver](replay.py)

Run from the package directory, replacing `/path/to/formal-conjectures` with the checkout location.

```sh
python3 replay.py --fc /path/to/formal-conjectures --core-only
python3 replay.py --fc /path/to/formal-conjectures --report full-replay.json
```

The first command checks the graph, the original conjecture module, subadditivity, the conditional certificate transfer, and six boundary controls. The default run rebuilds those nine modules plus the integer certificate, the four unconditional numerical conclusions, and a certificate dependency audit. Each invocation builds into its own temporary directory and reads external dependencies from the supplied checkout. All twelve package modules compile from the included Lean sources. The expensive step is elaborating `SnailCertificate.lean` using two Lean threads. `TMPDIR` may be set to choose the temporary volume.

With `--report`, the driver immediately records a new run ID, mode and current stage. It replaces the JSON atomically as it verifies the environment and compiles each module. A failed prerequisite or unexpected module error records `failed` for the same run, with the completed stages and error. When invocations share a report path, the most recently started invocation owns it. Run `python3 -B verification/test_replay_reporting.py -v` for three reporting controls. [Reporting controls](verification/test_replay_reporting.py)

The original Formal Conjectures catalogue includes its open declarations with placeholders. The driver permits its original compiler warnings and treats warnings in the other modules as errors. It checks that every audited theorem depends on exactly `propext`, `Classical.choice`, and `Quot.sound`. The final dependency audit checks 237 specified declarations among the 1,111 reached by `snailCertificate`, including the motion checks and the entire leaf-and-join tree. [Boundary controls](src/BoundaryChecks.lean) · [Dependency audit](src/CoverageAudit.lean)

The archived arm64 macOS full replay took 983.433 seconds, including 928.270 seconds for the certificate. The largest child process reached 16,120,004,608 bytes of resident memory. That run used driver SHA-256 `ba58c2008ca7f665967e415fca3c8d034611be410c2672b07336ee6f5ccb9466`. The current driver changes run reporting and uses the same compiler commands, provenance and twelve Lean source hashes. Its nine-module core replay took 48.281 seconds. The archived reports include the source hashes, module times and axiom audits. To verify the distributed files, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` from this directory. [Current-driver core replay](verification/core-replay.json) · [Historical full replay](verification/full-replay.json) · [File hashes](SHA256SUMS)

The code is distributed under Apache License 2.0. The package retains the Left to Solve attribution notice, the original Formal Conjectures headers and a dated change notice alongside the adapted certificate. [License](LICENSE) · [Upstream notice](NOTICE) · [Certificate change notice](src/SnailCertificate.lean.notice) · [Provenance](provenance.json)
