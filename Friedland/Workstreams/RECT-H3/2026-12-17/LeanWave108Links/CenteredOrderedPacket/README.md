# Deterministic anchors for CENTERED §1

**Lean-verified.** CenteredDemand127.lean encodes one CENTERED donor
packet with a genuine original donor and successor roster. For a core
evaluation v it takes the first d nonself core positions, using the
explicit ordinal skip formula. For tail h it takes the h earlier tails
and the first d-h cores. In either case all d anchors are distinct and
exclude the evaluation. In the core case every earlier nonself core
position is a selected anchor; in the tail case every earlier tail is
a selected anchor. The complementary b-s positions are constructed
from a finite subtype and have proven disjointness, not assumed rank.
These are the positions that supply the correction columns of the
previously verified finite-plan theorem.

Only this combinatorial ingredient is claimed by this release. No
specific CENTERED triple, PaperInputs.centered, or official H3 is
claimed here. The concurrent work on pair charges and endpoint
witnesses is not included.

Replay using the previous CENTERED release's pinned Lean and Mathlib.
As in that release set H3ROOT (directory containing lean/ and mathlib/)
and H3BASE (flat object directory from the frozen base), and set
H3CENTERED to the flat object directory of the 12 verified prior
CENTERED modules (there is no need to rebuild them). Then run:

    sha256sum -c SHA256SUMS
    bash run.sh CenteredDemand127

Strict build 3.831 s, peak RSS 3,080,372 KiB; leanchecker -v replay
3.109 s and peak 2,659,932 KiB. Only propext, Classical.choice and
Quot.sound occur in the endpoint printed axiom audit.
