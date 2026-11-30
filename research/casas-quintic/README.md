# Casas–Alvero in degrees 5 pᵏ

This Lean formalization verifies a published theorem of Mustapha Chellali and Alain Salinier. Let $K$ be any field of characteristic zero. Let $P$ be monic of degree $n=5p^k$, where $k$ is a nonnegative integer and $p$ is a prime outside **{2, 3, 7, 11, 131, 193, 599, 3541, 8009}**. If $P$ shares a nonconstant factor with its Hasse derivative of every order $0\le i<n$, then $P=(X-a)^n$ for some $a\in K$. **The family includes $p=5$ and $k=0$.** The formal statement is `CasasAlveroQuintic.five_mul_prime_power`. [Chellali–Salinier, version 1, Proposition 2.2](https://arxiv.org/pdf/1211.2059v1#page=3) · [Lean proof](src/CasasAlveroGoodQuintic.lean)

## Mathematical checks

The Hasse derivative of order $i$ is the coefficient of $T^i$ in $P(X+T)$. Different orders may use different common factors or roots. The proof translates by a common fourth-derivative root and splits according to whether the translated third-derivative witness is zero. A nonzero witness can be scaled to 1. The first two witnesses are each zero, one or outside both, giving nine pairs. The independent symbolic check recomputes their integer obstructions, the five resultants and three determinants in the paper's coordinates, and the residue-field witnesses. In the last pair the raw resultant is −24,608,273,485,824, or −256 times the Lean certificate 96,126,068,304. [Symbolic calculation](symbolic.py) · [Exact evaluations and factorizations](verification/symbolic.json)

The nine excluded primes give actual finite-field counterexamples for normalized quintics with roots 0 and 1. The independent Lean controls check the canonical common-factor predicate and rule out pure powers for every example. They also prove the normalized common-factor equivalence over prime fields. In characteristic five, contraction would give a monic linear polynomial with roots 0 and 1. [Boundary audit](src/QuinticBoundaryAudit.lean) · [Independent controls](src/BoundaryControls.lean)

| Prime | Check against the printed example in version 1 |
|---|---|
| 3, p. 3 | For `X⁵ + X⁴`, the fourth Hasse derivative is `2X + 1`. Its root 1 gives `P(1) = 2`. The replacement `X⁵ − X³` has common roots `(0,0,1,0)` in orders 1 through 4. |
| 11, p. 7 | The displayed expansion fails at orders 2 and 3. The printed factorization expands to `X⁵ − 2X³ − X²` modulo 11 and gives common roots `(0,−3,−3,0)`. |
| 131 and 193, pp. 5–6 | The displayed polynomials work with the respective witness tuples `(0,49,49,1)` and `(0,161,1,1)`. |

Reduction uses a valuation normalization preserving roots 0 and 1, followed by prime-power contraction. In characteristic zero the root descends to the original field by the next coefficient. Draisma–de Jong's Proposition 9 applies to $p>5$ for base degree five. Chellali–Salinier's Proposition 1.1 and Graf von Bothmer, Labs, Schicho and van de Woestijne's Propositions 2.2 and 2.6 cover the general lifting argument. The Chellali–Salinier byline is taken from the versioned PDF. The three publication hashes and the first paper's versioned TeX identity are recorded with their references. [Draisma–de Jong, EMS Newsletter 80, pp. 29–33](https://ems.press/content/serial-issue-files/13698) · [Graf von Bothmer et al., version 2](https://arxiv.org/pdf/math/0605090v2) · [Chellali–Salinier, version 1](https://arxiv.org/pdf/1211.2059v1) · [Source identities](provenance.json)

## Registered statements and the remaining premise

The registered reducer `OMA.R_CasasAlvero_casas_alvero_conjecture_R2.main` takes H1 (degrees at most three) and H2 (degrees at least four). @dogaozden's R2 and H1 were merged. H1 PR #71190 merged into main on 29 November 2026 at 11:58:40 UTC. Its 4,894-byte file has blob `be3c3e2eb6cfd0cb2ad6d379dfc9fbcfea4ddcc7` at the merge commit, the package's pinned main snapshot and the observed main commit. The H1 registry entry was marked solved. [Merged H1](https://github.com/lefttosolve2/open-math-agents/pull/71190) · [Exact H1 on observed main](https://github.com/lefttosolve2/open-math-agents/blob/4fa3a714fd1cceb2729f0464231a019075486488/proofs/CasasAlvero.casas_alvero_conjecture.R2.H1.lean) · [Merged R2](https://github.com/lefttosolve2/open-math-agents/pull/71189)

`QuinticReview.nativeFromComplement` supplies the actual H1 proof and the quintic family to this reducer. Its target is the exact universe-polymorphic type of `CasasAlvero.casas_alvero_conjecture`. **Its sole premise concerns the degrees left over.** For each characteristic-zero field in `Type 0` and monic $P$ of degree $n\ge4$ with the common-factor property, the premise requires the same pure-power conclusion whenever $n$ has no representation $5p^k$ with an allowed prime. Degree 10 is in that complement. The native consumer and the degree-65 and characteristic-zero $5\cdot5^k$ specializations are checked locally. As of 30 November 2026 at 13:45 UTC the H2 registry was unsolved and related PR #131765 remained open. The complete import list is in the replay receipt. [Consumer](src/NativeConsumer.lean) · [Registry and readback evidence](review/upstream.json) · [H2 proposal](https://github.com/lefttosolve2/open-math-agents/pull/131765)

## Replay

Use Python 3.10 or later, Elan with Lean 4.33.1, and a checkout or extracted source tree of Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its Lake manifest pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` and the other dependency revisions. The compiler commit is `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. [Formal Conjectures tree](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Mathlib tree](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) · [Lean compiler](https://github.com/leanprover/lean4/commit/819816b2e0a3bf405af45ae5c7af2491d8f5bee6)

Set these paths for your machine. Use an output directory outside the package to keep its inventory verifiable.

```sh
PKG="/path/to/quintic package"
FC="/path/to/pinned formal-conjectures"
OUT="/path/to/replay receipts"
python3 -B "$PKG/verify_inventory.py"
python3 -B "$PKG/test_replay.py"
```

If the FC checkout needs its ordinary utility cache, run the following in that checkout once. Elan selects the toolchain from its pinned `lean-toolchain` file.

```sh
(cd "$FC" && lake exe cache get && lake build FormalConjecturesUtil)
python3 -B "$PKG/replay.py" --fc "$FC" --out "$OUT"
```

The Lean replay needs only the Python standard library. To add the independent exact algebra and finite-field checks, install the two pinned Python packages into a virtual environment outside the package.

```sh
VENV="/path/to/quintic symbolic venv"
python3 -m venv "$VENV"
"$VENV/bin/python" -m pip install -r "$PKG/requirements-symbolic.txt"
"$VENV/bin/python" -B "$PKG/replay.py" --fc "$FC" --out "$OUT" --symbolic
```

Each invocation creates `OUT/<run-id>/receipt.json` and atomically replaces that invocation's receipt as the run progresses. A failed run has its own identifier, exit status and failing phase. A successful symbolic run also records the digest of its sibling `symbolic.json`. All seven packaged Lean modules compile from source into a new private temporary directory. Each direct import reported by `lean --deps` must resolve to the expected private object, the compiler's `Init`, or the ordinary FC utility cache. The proof and the audit compile as separate modules because the audit contains the entire proof.

The replay checks the pinned toolchain file, Lake manifest, 282 relevant FC source hashes and the top-level Mathlib source hash. It uses existing FC utility, Mathlib and transitive library objects from that checkout. The receipt identifies the external utility and Mathlib objects used. The four upstream FC statement placeholders produce expected warnings. All 32 named queries in the release run report exactly `propext`, `Classical.choice` and `Quot.sound`. The checker tests each named report for containment in that set. [FC source hash list](fc-sources.json) · [Release receipt](verification/receipt.json) · [Failure and path regressions](verification/regressions.json)

To repeat the preservation test, supply the path printed by a successful invocation. It tries a missing checkout, one-byte edits to the proof and the external FC utility source, and a clean Python environment missing the optional symbolic libraries. It checks the earlier receipt and symbolic file after each failure.

```sh
python3 -B "$PKG/test_failure_receipts.py" --fc "$FC" --receipt "$OUT/<run-id>/receipt.json"
```

## Source and licensing

The 34,136-byte quintic proof and 41,037-byte audit retain their reviewed source bytes. The audit begins with the full proof. The first 18,838 bytes of the proof match the previously reviewed quartic source. At offset 62 it retains the first 11,412 bytes of @nitdaman's 20,380-byte valuation proof, originally merged in PR #1128. The donor blob is `5aa92dd76a56f97efa3e0b8f9f5170d2ea679ad5`. Original attribution and the Apache 2.0 license and notices accompany the package. [@nitdaman's pinned source](https://github.com/lefttosolve2/open-math-agents/blob/66c6e80b4bf88b32fdb043b3dd98eeebbd29c1eb/proofs/CasasAlvero.casas_alvero.double_prime_power.lean) · [Original PR #1128](https://github.com/lefttosolve2/open-math-agents/pull/1128) · [Source notice](src/CasasAlveroGoodQuintic.lean.notice) · [License](LICENSE) · [Upstream notice](NOTICE)

A prior independent review rebuilt the 282 reachable FC sources and compared the quartic and quintic environments. From `lift_good_degree` it found 27,445 matching reachable declarations and 25,960 structurally equal bodies, including ten named local results and six generated helpers. The package preserves that comparison record, its source identity and the separate proof-body axiom traces. The historical quartic notice describes the contents of the quartic distribution. The portable quintic replay performs the seven-module build described above. [Quartic source](https://github.com/vailKAKO/open-math-agents/blob/8b79fcfd6ee6badecc5a7c7d2d6752d0e059ff20/research/casas-quartic/src/ReviewedQuartic.lean) · [Prior comparison record](review/lifting.json) · [Prior axiom traces](review/kernel-closures.log)
