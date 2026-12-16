# CENTERED: real two-donor quotient and split-ladder coefficient blocks

The checked sparse inverse theorem onto_of_pick reads the columns of
an identity minor and writes the individual unit responses into those
columns. No ambient determinant or large finite computation is used.

Core rows are distinct sampled coordinate rows. For a tail, independent
full-map kernel rows are actually chosen by Packet.kernel_assignment.
Their restriction to the designated core coordinates contains an identity,
is disjoint from existing ordinary/pure tail positions, and their
earlier-tail coordinates vanish before restriction. This discharges the
coefficient-list rank conclusion without assuming arbitrary reserved
matrix rows have maximal rank.

Two consecutive calls to Packet.active_step keep the SAME receiving Q
for every slot and create the second full-map quotient from the actual
selected first donor. joined_onto reindexes the full tagged union
bijectively between calls. All row counts, genuine raw kernel
projections and slot caps remain explicit in the statement.

The conditional hypotheses of the two steps still require the actual
paper-specific layout and its normalized leading rows. This file does
not establish the full ambient rank, the roster coverage, or
PaperInputs.centered. It verifies the abstract conditional bridge.
The paper pins and precise input audit are in draftCenteredTwoSteps49.
