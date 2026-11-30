Checked Catch-Up loss-reflection lemmas (partial research)

LossReflection.lean and OneAnchorBand.lean/TransferObstruction.lean contain our
partial research. NearMaximumPort.lean adapts credited prior work. The nine
CatchUp modules are a dependency subset from Bo Cowgill's Catch-Up research
campaign, pinned at b0853b4e71d240ed539855cbaf91da7855a4685f:
https://github.com/bocowgill-collaborations/catch-up-research/tree/b0853b4e71d240ed539855cbaf91da7855a4685f
Their original copyright notices, LICENSE, NOTICE and CREDITS are retained.

Local adaptations: PairEntranceShadow.lean omits two no-op lines
    simp only at hsum
which fail with 'simp made no progress' under Lean4.33.1. All statements and
other proof steps are unchanged. Every fetched dependency also has one extra
trailing newline. Root compared Git blob hashes with the pinned public source;
upstream-blobs.json records those original identities and manifest.json records
our compiled files. Seven copied game definitions (including valueAux and value)
match pinned Formal Conjectures9097e2f after stripping comments/whitespace.

Root independently rebuilt every dependency from source, then compiled the new
file and audited all six advertised declarations. Only propext,
Classical.choice and Quot.sound occur. The new reflection statement says a
losing deficit reflects through an available counter into a winning deficit,
provided the two deficits differ. Thus two distinct losing deficits cannot
have an available arithmetic midpoint. Conditional consequences constrain the
remaining eight-shadow/two-anchor obstruction. They do NOT eliminate that
obstruction or prove the arbitrary-interval conjecture.

Reproduce from the pinned formal-conjectures checkout (Lean4.33.1, mathlib cached):

catchup_research_dir=/absolute/path/to/research/catchup-reflection
for module in Reference CompletedTurn WinningOpening Classifier Executable ZeroDeficit ExactSumLossObstruction PairEntranceShadow DeficitCrossing; do
  LEAN_PATH="$catchup_research_dir" lake env lean -R "$catchup_research_dir" -o "$catchup_research_dir/CatchUp/$module.olean" "$catchup_research_dir/CatchUp/$module.lean" || exit
 done
LEAN_PATH="$catchup_research_dir" lake env lean "$catchup_research_dir/LossReflection.lean"

One-anchor band and exact transfer obstruction (2026-11-30)

Put F_N={4} union {9,...,N}. Every winning pick q>=23 from (F_N,4)
satisfies q+7<=N. Thus the top seven available tail counters are nonwinning,
without a parity hypothesis. The proof handles every legal turn, including
the exceptional preparation counter4; its original-valueAux corollary is
source_top_seven_reply_nonloss. The tied tail and labels9..22 and23..N-7
remain explicit unproved obligations; N=11 is an exception to the proposed
uniform one-anchor route. Neither original H1/H2 nor the draw conjecture is
claimed solved.

TransferObstruction certifies S={4,16,20,24,36,55,69},q=24,w=36:
the parent and actual shadow both lose, but the restored position wins.
The support has even sum224 and the shadow can catch up (sum144>=36).
This refutes a generic same-support restoration principle on sparse supports,
not the interval conjecture. The finite evaluator is kernel-checked through
its exact Position.value bridge.

NearMaximumPort is a scoped port of prior NearMaximumDefense at the pinned
source revision. The reserve-eight argument extends its all-turn method,
with source credit to ConsecutiveGuardDescent. Root independently reviewed
the new consumers and rebuilt all nine dependency modules from source.
All13 new audit outputs use only the permitted three axioms, with exit0
and no warnings. DeficitCrossing matches the pinned remote source (apart
from the already recorded trailing newline); existing dependencies retain
their published hashes and notices.

After the dependency loop above, compile the new files:
LEAN_PATH="$catchup_research_dir" lake env lean -R "$catchup_research_dir" -o "$catchup_research_dir/NearMaximumPort.olean" "$catchup_research_dir/NearMaximumPort.lean"
LEAN_PATH="$catchup_research_dir" lake env lean "$catchup_research_dir/OneAnchorBand.lean"
LEAN_PATH="$catchup_research_dir" lake env lean "$catchup_research_dir/TransferObstruction.lean"
