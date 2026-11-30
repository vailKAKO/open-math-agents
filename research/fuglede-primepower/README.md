# A common tiling complement in cyclic groups of prime-power order

For every prime $p$, natural exponent $n$, and finite frequency set $K\subseteq\mathbb Z/p^n\mathbb Z$, there is one finite complement $C$ that tiles with every eligible set $W$. Eligibility means that $W$ has positive cardinality, $|W|=|K|$, and the characters in $K$ are pairwise orthogonal on $W$. Tiling means that every residue has exactly one ordered representation $w+c$, with $w\in W$ and $c\in C$. The theorem chooses $C$ using the spectrum before it quantifies over $W$. The case $n=0$ gives the group of order one. [Mathematical source](src/FugledePrimePower.lean)

The main declaration is `FugledePrimePower.exists_complement_primePow`. Its corollaries `commonAt_primePow` and `individualAt_primePow` cover the prime-power instances of the following registered declarations.

| Registered statement | Verified instance |
|---|---|
| `Fuglede.FugledeConjecture.variants.dim_1.R1.H4.R1.H2` | A single complement for a finite family with common spectrum |
| `Fuglede.FugledeConjecture.variants.dim_1.R1.H4.R1.H2.R1.H1` | A complement for one finite set with spectrum |

The registrations agree definitionally with their all-modulus formulations. The review proves that each unrestricted registered statement is equivalent to its remaining instances at positive mixed-prime moduli. It checks the corresponding parent consumers with their other hypotheses explicit. The spectral/tiling equivalence on the real line still requires further arguments. [Registration bridges](src/FugledePrimePower.lean) · [Remainder equivalences and parent checks](src/ReviewControls.lean)

## Proof

For a nonzero difference of two frequencies in $K$, record the position $j$ for which its additive order is $p^{j+1}$. Let $S$ collect these positions. Orthogonality forces the mask of each eligible $W$ to contain the cyclotomic factors for $S$. Evaluating their product at one shows that $p^{|S|}$ divides $|W|$. The digit set freely supported on $S$ has cardinality $p^{|S|}$ and supports the same orthogonal frequency vectors, so $|K|\le p^{|S|}$. Together with $|K|=|W|>0$, this gives equality.

Choose $C$ to have free base-$p$ digits exactly at the complementary positions. Its mask supplies all remaining nonzero frequency cancellations, and $|W|\,|C|=p^n$. Summing character orthogonality gives exactly one ordered representation of each residue. Both the cardinality and the mask of $C$ are included in the main theorem. The construction also produces a witness when the finite family is empty.

## Replay

Use Python 3 and a Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its ordinary Lake dependencies already built. Its expected Mathlib commit is `0df444a360eaa60ab8c11dca51a86af692955474` and its Lean toolchain is 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The script checks the host source, manifest, project configuration, toolchain file and compiler identity. [Pinned provenance](provenance.json)

With `FORMAL_CONJECTURES_DIR` set to that checkout, run these commands from this package directory.

```sh
python3 replay.py --fc "$FORMAL_CONJECTURES_DIR" --out ../fuglede-replays
python3 -B verification/test_replay.py -v
```

Each invocation prints its new `<output>/<run-id>/receipt.json` before validation. It writes the receipt atomically, records the current stage and preserves completed and failed stage logs. Each run has its own build directory. A new invocation always gets its own receipt. For an interrupted process the receipt can still say `running`. Use the final status and run ID from the invocation being checked.

The replay compiles the archived original, three registered reductions, the 19,317-byte proof and every bundled Lean audit/control from source. It uses the checkout's prebuilt Mathlib and Formal Conjectures utility imports. The original catalogue source has three pre-existing placeholder warnings. The succeeding modules compile with warnings treated as errors. All 37 named axiom checks must print exactly `propext`, `Classical.choice` and `Quot.sound`.

| Evidence | Scope |
|---|---|
| 16 proof audits | Registration equivalences, signed characters, cyclotomic and digit masks, Fourier counting, the complement and both corollaries |
| 11 worker controls | Trivial modulus, empty family, negative phase, singleton spectrum and two distinct modulus-16 tiles sharing a complement |
| 10 reviewer controls | Mixed-modulus remainder, both parent consumers, modulus 6, empty spectrum, odd-modulus phase, two nontranslated tiles and a failed choice of digits |
| Checked dependency traversal | 29 local constants reachable from the principal theorem, including private/generated helpers. Both registered definitions are reached by the appropriate bridges. |
| Independent small enumeration | All 958 spectra at moduli 1, 2, 3, 4, 5, 7, 8 and 9. Each of the 706 eligible ordered spectrum/set pairs tiled at level one. |

The archived local run passed in 63.587 seconds on arm64 macOS. Four replay-report tests separately cover missing environments, changed source bytes, partial compiler failure, and missing, additional or unexpected axiom output. These measurements document a local research replay. Catalogue submission, hosted CI and original-problem resolution are separate evidence stages. [Replay receipt and stage logs](verification/reference-run/receipt.json) · [Report tests](verification/test_replay.py) · [Independent enumeration](verification/exact_small.py)

## Sources and attribution

The digit mask and dimension bound for an individual set follow Malikiosis and Kolountzakis, *Fuglede's conjecture on cyclic groups of order $p^nq$*, §4, especially (4.1). The common-spectrum choice of positions follows Alewawa's 2026-11-28 04:35 UTC note on the registered parent. In the valuation convention used by the note, a difference of valuation $v$ contributes the digit position $n-v-1$. [Paper, version 2](https://arxiv.org/pdf/1612.01328v2#page=8) · [Parent notes](https://lefttosolve.com/p/Fuglede.FugledeConjecture.variants.dim_1.R1.H4)

The mask and rational-coprimality arguments adapt cole-dexter's accepted proof, Git blob `c8db6e4f3a989af0ab914f455675625e1ad6b39b`. The adapted arguments are present in the mathematical source and compile from this package. The five development-fragment hashes in the provenance describe the assembly of that single file. The archived reductions and donor identities are pinned at `6e525e0f8766291a29034c0d1f26918a7ca12c43`. [Accepted donor](https://github.com/lefttosolve2/open-math-agents/blob/6e525e0f8766291a29034c0d1f26918a7ca12c43/proofs/Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1.H1.lean) · [Exact source identities](provenance.json)

The package preserves the source headers and upstream notice. The 2026-11-30 research additions comprise the prime-power proof, consumer controls, replay driver and evidence. The mathematical file has SHA-256 `0126ecee877f7dda49bc77902e8ce12257d3c45be6828e3a1576c5a09d65afaf`. [File checksums](SHA256SUMS) · [Apache License 2.0](LICENSE) · [Upstream notice](NOTICE)
