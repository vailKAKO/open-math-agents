# Erdős 470: the high-exponent H4 branch

[Solution.lean](Solution.lean) proves the registered leaf
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4`
against its actual imported definition. It has no extra hypotheses. The other
branches of the bounded odd-weird-number reduction remain separate.

Write `n = 3^a M` and `S = σ(M)`. Abundance of `n` and deficiency of `n/3`
give `3^(a−1)(3S−4M) < S < 3^a(3S−4M)`. The size bound forces
`20 ≤ a ≤ 22`. The cofactor before the repeated largest prime has at least
four prime factors, all between 5 and 1318. A checked table of 212 primes,
the exact largest-prime quotient in H4, and exhaustive exponent checks rule
out every input. Composite quotients are permitted in the search, so this
relaxation cannot omit a prime input. Arbitrary-input coverage and all
numerical checks are proved inside Lean.

The scheduler visited 291,333 cofactor nodes. Lean verifies 122 complete
first branches and 122 contiguous slices of the remaining 27 branches,
including the lengths needed for coverage. The generator and independent
integer enumeration are supporting checks; the complete kernel proof is the
justification.

The frozen proof is 86,121 bytes, SHA256
`ee7321eb7bf05d9817fbbe20782fc386367b49c8b5b43f2558a59d004393b507`.
Its full exact-target audit passed in 185.15 seconds on the development Mac,
with only `propext`, `Classical.choice`, and `Quot.sound`. The unmodified
Left to Solve official checker also accepted it locally. These measurements
do not establish Linux CI performance. The portable fresh-overlay replay below also
passed in 262.68 seconds, including all prerequisite staging. No upstream PR was opened: the final
publication check found [parton69's exact PR #149992](https://github.com/lefttosolve2/open-math-agents/pull/149992),
created while this independent proof was being completed. This package
preserves the checked alternative without a duplicate submission.

The original bound is known mathematics from Wenjie Fang,
[*Searching on the boundary of abundance for odd weird numbers*](https://arxiv.org/abs/2207.12906),
Theorem 1.1 and Sections 3–4. The defining H4 reduction is by **artnoage**,
[PR #97491](https://github.com/lefttosolve2/open-math-agents/pull/97491).
The proof does not claim a new solution of the original open problem.
The five unchanged prerequisite reductions are included under the upstream
Apache-2.0 license; source headers and credits remain intact.

To replay, prepare the pinned Formal Conjectures checkout and Mathlib cache,
put its Lean/Lake toolchain on `PATH`, and run:

```sh
python3 replay.py --fc /path/to/formal-conjectures
```

[sources.json](sources.json) pins Lean 4.33.1, both repository revisions,
the original source and every delivered reduction/proof hash. The script
rebuilds all six inputs and the entire proof in a fresh temporary overlay.
It reuses the prepared Mathlib cache, changes no checkout files, and checks
the final theorem's axioms. It does not reuse a previously compiled copy of
this proof.
