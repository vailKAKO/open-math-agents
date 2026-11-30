# Erdős 961 · An upper bound for smooth blocks

For all sufficiently large natural numbers $k$, put $t=\lfloor 11k/(4\log k)\rfloor$. **Every** interval of integers $[m,m+t)$ with $m\ge k+1$ contains an integer divisible by a prime $p>k$. One threshold for $k$ works for all left endpoints. The least admissible length is attained and is strictly less than $3k/\log k$. The original question asks for a polylogarithmic upper bound and remains open. [Problem 961](https://www.erdosproblems.com/961)

The theorem uses the actual `Erdos961.Erdos961Prop` in the pinned Formal Conjectures source. `Review961.literalFloor` exposes the floor expression. `thresholdBeforeEndpoint` returns the prime witness with the quantifiers in order. `attainedMinimum` proves `IsLeast` for the infimum of those same natural lengths. The available explicit witness also gives $\min\{n:\mathrm{Erdos961Prop}(k,n)\}\le t$. These conclusions use only `propext`, `Classical.choice` and `Quot.sound`. [Native predicate](fc/FormalConjectures/ErdosProblems/961.lean) · [Proof](proof/ExactPredicate.lean) · [Actual consumers](checks/NativeConsumers.lean)

## Fresh replay

Use Python 3.11 or newer, Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its nine Lake checkouts must match the supplied manifest, including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The external libraries must be built for that Lean toolchain. An existing `FormalConjecturesUtil` build supplies the FC utility cache. In a separate prerequisite checkout it can be built with `lake build FormalConjecturesUtil` after the pinned Mathlib dependencies have been provisioned. [Environment lock](pins/environment.json) · [Lake package revisions](pins/lake-manifest.json)

Set `FC` to that checkout and `RUN` to a **new directory outside the package and external inputs**. With the pinned executable on PATH, run these commands from the package directory.

```sh
python3 -B replay.py --verify-package
python3 -B replay.py --fc "$FC" --utility-cache "$FC/.lake/build/lib/lean" --out "$RUN"
```

An explicit `--lean /path/to/lean` also works. The replay checks the external checkout revisions, the 281 utility source hashes and a SHA-256 fingerprint covering 1,405 utility artifacts. It copies only the listed `.olean`, `.olean.private`, `.olean.server`, `.ir` and `.ir.sig` files to a fresh private directory. The FC build root and inherited `LEAN_PATH` are excluded from Lean's search path. Mathlib and its compiled dependencies, together with the Lean distribution, form the external library trust boundary. FC 961, all twelve proof modules, the actual consumer and the audit are rebuilt with `-j1`. Each Lean stage verifies the paths returned by `--deps`, records the command and status, and writes a new object. The driver refuses to reuse an output directory.

Two utility builds have locked binary fingerprints. Different build options or platforms can change serialized bytes. For an independently authenticated build of the same 281 source files, supply its known fingerprint with `--utility-pin SHA256`. The descriptive command `python3 -B replay.py --fingerprint-utilities --utility-cache /path/to/lib/lean` hashes the five artifacts per module in sorted module order. Authenticate a new pin against a trusted external build before relying on it. The receipt identifies the exact bytes and any operator-supplied pin. [Fingerprint algorithm](checks/integrity.py)

## Evidence and diagnostics

The audit enumerates each module's kernel entries, checks its imported type and entire body against the fresh object, collects each entry's axioms and walks transitive dependencies. It accounts for private/generated names and checks compiler-only names against the kernel. The finite controls include a shared prime multiplier, strict and inclusive endpoints, the sieve's small primes and uniform window thresholds. Mathematical coverage for arbitrarily large $k,m$ comes from the Lean theorems. [Semantic and source matrix](provenance/source-matrix.json) · [Audit](checks/ReviewKernel.lean) · [Finite controls](checks/finite.py)

The registered function `Erdos961.f` in the pinned file uses a proof of existence that reaches `sorryAx`. The default replay also checks this on reflexivity and on an application of the clean theorem to the literal registered proposition. These results have their own axiom and dependency records. The four placeholder warnings from the frozen FC source, the two proof lint warnings and the donor's informational tactic suggestion are identified in the verification record. The result has local kernel verification. This research package has no official acceptance or upstream submission. [Frozen-source diagnostic](diagnostic/AppliedDiagnostic.lean) · [Reference run](verification/VERIFICATION.md)

The optional historical source-repair experiment has its own manifest, search path and receipt. Add `--with-pr8550` to the fresh replay command to run it after the primary receipt has been written. [Optional experiment](optional/pr-8550/README.md)

The original 15-entry proof manifest includes the author's shell script and the frozen registered-function diagnostic. The portable entry point above enforces the stricter cache and object isolation and compiles the review consumers. See the source credits and the independently sealed donor comparisons. [Frozen manifest](proof/PROOF.sha256) · [Provenance and licence](PROVENANCE.md)
