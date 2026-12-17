# CENTERED: actual compensated charges from the paper's numbered packet

CenteredDraft128.lean proves: with an OrderedPacket satisfying the
paper's size conditions, every derivative designated by the exact
d-position selector produces an actual Charge for the intended
receiver. The other b-s donor entries are the complement of those
d positions, and all s actual successor labels are included to supply
the raw compensation. The theorem OrderedPacket.corrected is the
exact finite-plan Correction constructor. It has no rank, generic
position, independent slot projections, or random auxiliary witness
among its inputs. It only assumes the receiver's table has recorded
that same exact charge and that the other slot anchors belong to
the same evaluation's permitted list. The proof treats the distinct
signed, tied tail coefficients, including the self coordinate with
zero drift.

Use the 107 release's pinned Mathlib and Lean, and the preceding
CenteredDemand127 object. H3CENTERED is the flat object directory of
the 107 modules. For a separate scratch replay include the verified
127 object alongside the new module in obj/, set the same H3ROOT and
H3BASE as there, then run:

    sha256sum -c SHA256SUMS
    bash run.sh CenteredDraft128

Strict build 3.302s, peak RSS 3,069,996 KiB; Lean kernel replay 2.529s,
peak 2,651,348 KiB. The printed theorem axioms contain only propext,
Classical.choice and Quot.sound. The numeric paper schedule to complete
slot plan is a separate endpoint task, not verified by this release.
