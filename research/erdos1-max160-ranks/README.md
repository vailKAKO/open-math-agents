# Equal subset sums for nine-element sets with maximum 160

Let A contain nine distinct positive integers, with maximum 160 and second-largest member b between 156 and 159. Remove 160 and b, and sort the remaining seven entries in increasing order. If an entry falls below its corresponding lower bound, Lean proves that A has two different subsets with the same sum. The witnesses may depend on A. [Rank proof](src/Max160Ranks.lean)

| b | 1st | 2nd | 3rd | 4th | 5th | 6th | 7th |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 156 or 157 | 1 | 14 | 33 | 60 | 87 | 117 | 129 |
| 158 or 159 | 1 | 14 | 34 | 61 | 88 | 117 | 129 |

The registered leaf asks for a collision under three additional hypotheses. The entries have squared sum at least 87,381, sum at least 511, and at least two entries at least 96. The rank proof works before these hypotheses are used. The native statement supplies an arbitrary witness at least 156 below 160. Its true second maximum determines b uniquely. [Merged definition and parent](src/OMAReductions/R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.lean)

**The exact H4 remains unproved by this package.** Its conditional consumer takes `RankedRemainder`. This asks for a collision for each of the four possible b, each seven-element tail in [1,b) satisfying all seven lower bounds, and the three numerical hypotheses on the reconstructed A. The established conclusion about nine-element sum-distinct sets in the literature is that their minimum possible maximum is 161. Borwein and Mossinghoff give the computation in §4 and the extremal set in Table 5. [Native consumer](src/ReviewConsumers.lean) · [Primary paper](https://www.cecm.sfu.ca/~pborwein/PAPERS/P170.pdf)

## Finite checks and runtime evidence

The earlier screens kept 4,280 top-four prefixes with distinct subset sums, third entry at least 128 and fourth at least 105. Raising those last two thresholds to 129 and 117 leaves 2,824 prefixes. A prefix fixes four of nine entries. The remaining five vary. Among full inputs satisfying every rank, the set with smallest entries 98, 99, 100 and 101 already has two pairs summing to 199. [Finite checks](finite_checks.py)

For 16 sampled prefixes, choosing the fastest of four evaluators in each stratum yields estimates of 1,954–1,990 seconds for the remaining search. These estimates use five ways of weighting the measured samples. Rank checking and assembly would take additional time. The 1,800-second checker budget was the reason to stop. The worker ran two complete third-entry rows with two evaluators, and recorded a separate 105.20-second run of the rank proof with 25 axiom queries. Whole-file H4 timing and hosted memory use remain unmeasured. [Sample and weights](verification/budget-sample.json)

## Reproduce

Use Python 3.9 or later with the pinned Formal Conjectures checkout, its prebuilt Lake dependencies and FC utilities, and the installed Lean 4.33.1 toolchain. The checkout and dependency revisions are recorded in the provenance. From the package directory, run the following commands. [Source identities](provenance.json)

```sh
python3 -I -B replay.py --fc "/path/to/formal-conjectures" --output "/path/to/replay results"
python3 -I -B finite_checks.py
```

Each Lean run creates a fresh directory and checks the resolved private imports. It rebuilds the original source, four merged reductions, the frozen 75,496-byte proof, boundary controls and native consumers. The audit checks transitive axioms and separates the original catalogue placeholder. The finite command recalculates the prefix counts, example collisions and weighted projections. It enumerates only the listed fixtures and the four-entry prefixes. [Attribution](NOTICE) · [Independent review](REVIEW.md)
