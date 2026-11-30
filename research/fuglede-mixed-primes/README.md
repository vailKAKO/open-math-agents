# Common cyclic tiling complements after deleting odd prime factors

Fix a positive cardinality $m$ and a modulus $N=p^n\prod_{q\in L}q$. Here $p$ is prime, $n$ is a natural number and $L$ is a list of distinct odd primes different from $p$. Every $q$ in $L$ must satisfy $q\nmid m$. The empty list and the exponent zero are allowed. The retained base prime can be two.

For every finite frequency set $K$ in $\mathbb Z/N\mathbb Z$, the theorem chooses one finite complement $C$ **before any eligible set $W$ or family is supplied**. Whenever $|W|=|K|=m$ and the characters from $K$ are pairwise orthogonal on $W$, every residue has exactly one ordered representation $w+c$ with $w\in W$ and $c\in C$. The same complement serves a whole family, including an empty family. The main declaration is `FugledeMixedPrime.uniformComplement_mixedPrimes`. [Mixed-prime proof](src/MixedPrimeFuglede.lean)

| Registered declaration | Verified consequence on the stated arithmetic domain |
|---|---|
| `Fuglede.FugledeConjecture.variants.dim_1.R1.H4.R1.H2` | `commonFamily_mixedPrimes` supplies a common complement for a finite family. |
| `Fuglede.FugledeConjecture.variants.dim_1.R1.H4.R1.H2.R1.H1` | `individual_mixedPrimes` gives the individual spectral-to-tiling implication. |

The coverage condition belongs to the pair $(N,m)$. At modulus six, for example, it covers size two and excludes size three. Each full registered proposition is equivalent to its remaining instances outside this arithmetic domain. The package also checks both actual parent applications with their respective siblings still assumed. The general finite-cyclic implications and the real-line Fuglede problem require further arguments. [Remainder equivalences and parent uses](src/ReviewControls.lean)

## Why the same complement works

At the prime-power base, positions of the nonzero differences in $K$ determine complementary free base-$p$ digits. For one further prime $q$ and cofactor $H$, first project $K$ under the literal reduction $\pi:\mathbb Z/(qH)\mathbb Z\to\mathbb Z/H\mathbb Z$. Choose a quotient complement $T$ using that projected spectrum and set $C=\pi^{-1}(T)$. No cardinality claim about the image of an arbitrary $K$ is needed to make this choice. [Prime-power base](src/FugledePrimePower.lean)

For each eligible $W$, Liang's coprime prime-step descent proves injectivity on both $W$ and $K$ and spectrality of their actual images. The assumptions here are $q\ge3$ prime, $H>0$, $\gcd(q,H)=1$, and $q\nmid |W|$. The registered phase subtracts signed representatives. The source matches it to the donor's positive standard character before invoking descent. Injectivity gives the required cardinalities in the quotient. Its unique representation lifts using the unique $w\in W$ above its first summand. The second summand is forced to be $x-w$. Induction over $L$ proves the stated result. [Donor statement](src/FugledeAudit/PaperStatements.lean) · [Descent and tiling lift](src/FugledeAudit/ActualTilingLift.lean)

The necessity of retaining the cardinality restriction for this descent can be seen at $N=6$. The three-element set $W=\{0,2,4\}$ has spectrum $K=\{0,1,2\}$. Projection modulo two identifies every point of $W$ when the deleted prime three divides $|W|$. At modulus 24, a separate empty-family control has a two-point spectrum whose image has just one point. These examples test both the injection hypothesis and the order of the witness quantifiers. [Independent Lean controls](src/ReviewControls.lean) · [Worker boundary tests](src/IndependentChecks.lean)

## Provenance and licenses

The 30 sources in `src/FugledeAudit/` are unmodified files from Jiahui Liang's square-free Fuglede formalization at commit `3c043465f7be7e2ab534cd5230852c18d06ab984`. Their total size is 127,810 bytes. The export used here is `FugledeAudit.automatic_prime_step_descent`. Its source has SHA-256 `401034e8cf87c238bd7c2203f6aa27ca016154c452f03fd3132b4295580ba5b8`. Each file has its own SHA-256, Git blob identifier and pinned upstream link in the provenance manifest. These 30 files retain the MIT license and copyright of Jiahui Liang. [Upstream export](https://github.com/LingYi-Liang/squarefree-fuglede-lean/blob/3c043465f7be7e2ab534cd5230852c18d06ab984/FugledeAudit/ActualTilingLift.lean) · [Donor MIT license](LICENSES/FugledeAudit-MIT.txt) · [Manifest](provenance.json)

The prime-power proof is included at SHA-256 `0126ecee877f7dda49bc77902e8ce12257d3c45be6828e3a1576c5a09d65afaf`. Its digit argument follows Malikiosis and Kolountzakis, §4. The common-spectrum choice follows Alewawa's 2026-11-28 04:35 UTC note, and the mask argument adapts cole-dexter's accepted proof. The mixed-prime source has 5,773 bytes and SHA-256 `14694a907c99556ae3f705f78a0dabd49e010c5a96298bbd18d3940227474d7f`. The three registered reductions are pinned at `c9fa7b3e6376772822bd048083eaeb5debed11a0`. The 2026-11-30 package preserves original source headers and the Left to Solve notice. The Apache 2.0 license is included alongside the separate donor MIT license. [Paper, version 2](https://arxiv.org/pdf/1612.01328v2#page=8) · [Common-spectrum note](https://lefttosolve.com/p/Fuglede.FugledeConjecture.variants.dim_1.R1.H4) · [Accepted mask proof](https://github.com/lefttosolve2/open-math-agents/blob/6e525e0f8766291a29034c0d1f26918a7ca12c43/proofs/Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1.H1.lean) · [Apache license](LICENSE) · [Upstream notice](NOTICE)

## Replay

Use Python 3 and a Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its ordinary Lake dependencies built. The pinned Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. Lean 4.33.1 has commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The driver checks the host project inputs and compiler identity. All mathematical inputs from the catalogue and the Liang project are included.

Set `FORMAL_CONJECTURES_DIR` to that checkout and run the following commands from this directory.

```sh
python3 replay.py --fc "$FORMAL_CONJECTURES_DIR" --out ../fuglede-mixed-runs
python3 -B verification/test_replay.py -v
```

Each invocation prints its own `<output>/<run-id>/receipt.json` and uses an empty private build directory. Receipts are written atomically on stage changes. An error records a failed stage. An interrupted process can leave its unique receipt marked `running`. Completed runs retain their original receipts and logs. [Replay driver](replay.py) · [Content checksums](SHA256SUMS)

The full replay builds **all 42 included Lean modules from source**, followed by one independent integer-polynomial enumeration. It uses the prebuilt Mathlib and Formal Conjectures utility cache. The original catalogue source contributes three pre-existing placeholder warnings. Every later Lean stage treats warnings as errors. The axiom checks require the exact declaration names and accept only subsets of `propext`, `Classical.choice` and `Quot.sound`. The equality identifying the concrete modulus-24 projection uses only `propext` and `Quot.sound`.

| Verification | Scope |
|---|---|
| 31 worker axiom reports | Public descent, exact tiling lift, prime-power base, new induction, literal consumers and modulus-24 examples |
| 8 independent reviewer axiom reports | Two residual equivalences, both parent consumers, the size-dependent boundary, a true excluded spectral pair, its collapsed projection and signed phase orientation |
| 5 repeated axiom reports plus dependency traversal | 247 donor constants across all 30 donor modules. The mixed induction reaches 281 tracked constants. The common and individual corollaries reach 283 and 282. All 1,349 recorded root/module/constant triples match the independent proof traversal. [Source and graph identities](verification/source-identity.json) |
| Independent enumeration | 52,613 spectrum/decomposition cases and 15,932 eligible ordered spectrum/set pairs. It checks both injections at every deletion, projected orthogonality, and exactly one representation for every residue. |
| Five driver tests | New failed receipts alongside older results, altered sources, partial compiler failures, legitimate smaller axiom sets, and missing or malformed audit output |

The enumeration covers all permitted positive sizes at moduli 6, 10, 12 and 15, including both choices of retained base at 15. It tests sizes one and two at modulus 30 with two deletions. In 51,193 cases the projected spectrum lost cardinality and no eligible set existed. On arm64 macOS the archived run completed all 43 stages in 153.874 seconds. Its 44 named axiom observations cover 39 distinct declarations. This is research evidence for the specified modulus and cardinality class. [Reference receipt](verification/reference-run/receipt.json) · [Exact enumeration](verification/exact_small.py) · [Driver tests](verification/test_replay.py)
