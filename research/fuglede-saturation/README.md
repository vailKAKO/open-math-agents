# A common tiling complement when one prime-power component is saturated

Let $N=p^a q^b$, where $p,q$ are distinct primes and $a,b$ are nonnegative integers. Fix a frequency set $K$ in $\mathbb Z/N\mathbb Z$. **There is one complement for every spectral partner $W$ of $K$ whose positive size is divisible by $q^b$.** Each residue has exactly one ordered representation $w+c$. The proof chooses the complement after $K$ and before $W$, so the same choice works for every family sharing $K$, including an empty family. When $b=1$, combining saturation with the earlier case $q\nmid |W|$ covers every positive size at modulus $p^a q$. [Core theorem](src/SaturatedFuglede.lean) · [Literal cyclic consumers](src/SaturatedConsumer.lean)

Romanos Diogenes Malikiosis proved the individual implication when one full prime-power component divides the size. His Proposition 6.2 constructs one spectrum for the fibers of a spectral set. This formalization selects its digit positions from the given $K$ before introducing any partner. Corollary 6.3 credits the cyclic $p^a q$ theorem to Malikiosis and Mihail N. Kolountzakis. Here the corollary provides the spectral-to-tiling direction with a common complement. [Malikiosis, Section 6](https://doi.org/10.1017/fms.2022.14) · [Malikiosis and Kolountzakis](https://arxiv.org/abs/1612.01328)

## Native scope

| Registered formula | Checked conclusion |
|---|---|
| Fuglede.FugledeConjecture.variants.dim_1.R1.H4.R1.H2 | For every eligible common spectrum, one complement tiles all sets in the family. |
| Fuglede.FugledeConjecture.variants.dim_1.R1.H4.R1.H2.R1.H1 | Every eligible individual spectral set has a tiling complement. |

The Lean consumers retain the signed difference of frequency representatives in the complex exponential and the unique ordered-pair conclusion. Both domain restrictions are explicit in the types. An inhabited saturated pair forces $|W|\mid N$; an empty family is still allowed when the prescribed size fails to divide $N$. Both zero exponents are checked. The cases with both prime valuations strictly between zero and their full exponents remain outside the two branches, even after exchanging the primes. The unrestricted finite clauses and the original real-line Fuglede conjecture remain unresolved by this work. This package is a research artifact. [Exact registered clauses](base-sources.json) · [Independent boundary proofs](src/SaturationEndpoint.lean)

## Why saturation matters

For each index $j<a$ for which $\Phi_{p^{j+1}}$ divides the mask polynomial of $K$, the digit construction gives a factor of the mask of $E$. Reverse Fourier orthogonality shows that the additive order of each nonzero difference within a right-coordinate fiber occurs among those factors. Thus every fiber has size at most $|E|$. The product of the cyclotomic factors, evaluated at one, gives $|E|\mid |K|$. Since $|K|=|W|$, the hypothesis $q^b\mid |W|$ and coprimality force $q^b|E|\mid |W|$. The sum of the $q^b$ bounded fiber sizes must equal $q^b|E|$. Every fiber therefore has size $|E|$ and spectrum $E$. One prime-power complement for $E$ lifts through the zero right coordinate and tiles all partners of $K$. [Fiber counting and tiling](src/FiberTiling.lean) · [Core proof](src/SaturatedFuglede.lean)

At $N=108$, size 54 gives 27 fibers of size two, and the same lifted complement tiles the even residues and their odd translate. At size 18, divisibility by nine leaves eighteen of those fibers empty. At $N=36$, the consecutive twelve residues and the subgroup of twelve multiples of three are mutual spectra. They have no common complement. Thus even within the saturated regime the choice can depend on $K$. All 7,140 potential three-element complements were checked independently. [Exact finite arithmetic](finite-controls.json) · [Lean witness-order control](src/SaturationBoundary.lean)

## Reproduction

Use Python 3.9 or later and a built Formal Conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and Lean 4.33.1. Lake must be available on PATH or through a standard elan installation. The checkout supplies the compiled Mathlib and Formal Conjectures utility dependencies. From this package directory, substitute paths to that checkout and to an output directory. [Host pins, exact sources and per-name axiom sets](provenance.json)

~~~bash
python3 -B replay.py --fc "/path/to/formal-conjectures" --out "/path/to/replay outputs"
python3 -B verification/test_replay.py
~~~

The driver creates a new directory and receipt for every invocation, validates the frozen evidence, rebuilds all 19 Lean modules into a new private library, and checks the paths returned by Lean for each direct private import. It checks every named axiom set, compares the elaborated proof graph, and reruns the exact finite arithmetic. A failed stage records its own receipt and preserves previous runs. The original catalogue file emits three inherited placeholder warnings. The registration checks use the actual definitions. The dependency audit verifies that the restricted mathematical conclusions are independent of the original catalogue theorems. [Dependency audit](src/SaturationDependency.lean) · [Independent kernel receipt](review-receipt.json)

The 16 frozen sources comprise 202,189 Lean bytes. Three independent verification modules bring the total to 19 modules, 213,384 bytes, 20 direct private imports and 67 distinct named axiom audits. Every theorem export for the saturation and native consumers uses exactly propositional extensionality, classical choice and quotient soundness. Eight finite definitions and checks need the smaller pair of propositional extensionality and quotient soundness. [Portable reference run](verification/reference-run/receipt.json) · [Driver regression tests](verification/reporting-tests.txt)

## Provenance

The original formal statement and three catalogue reduction files retain their pinned bytes. The reused prime-power development credits Alewawa's common-spectrum selection and cole-dexter's mask-divisibility proof. The modular Fourier and nondividing argument come from the earlier two-prime-power research package. Two unchanged MIT-licensed modules by Jiahui Liang supply Fourier symmetry. The remaining proof and verification sources use Apache License 2.0. Per-file origins, credits, Git blobs and hashes are recorded in the source manifest. [Earlier research package](https://github.com/vailKAKO/open-math-agents/tree/f844e52cb04f59d8e7cea7ba28177aa17c2bc980/research/fuglede-two-prime-powers) · [Liang's Fourier proof](https://github.com/LingYi-Liang/squarefree-fuglede-lean/blob/3c043465f7be7e2ab534cd5230852c18d06ab984/FugledeAudit/FiniteFourierBasics.lean) · [Source identities](provenance.json) · [Notices](NOTICE)

The independent review and its JSON receipt are reproduced byte for byte. Their relative links lead to the corresponding source and evidence in this package. The historical worker manifest retains its original staging names. The portable replay reads the corresponding source paths under src from provenance.json. [Sealed review](REVIEW.md) · [Sealed receipt](review-receipt.json) · [Worker's frozen source manifest](worker-source-manifest.json) · [File checksums](SHA256SUMS)
