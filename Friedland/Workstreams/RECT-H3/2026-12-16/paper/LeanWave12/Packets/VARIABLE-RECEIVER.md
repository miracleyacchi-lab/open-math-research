# Variable-size packet receiver completion

Lean 4.33.1. Build ReceiverCells, ReceiverChart, then ReceiverGluing and
ReceiverRaw; ReceiverMoving needs ReceiverRaw and Wave11 Frames;
ReceiverPatterns needs ReceiverCells, and ReceiverMixed needs
ReceiverPatterns and ReceiverMoving. Prefix Packet on each module name.

Every packet has at least two labels (size M+2). Test one receiver at a
time: reserve a distinct middle axis for every active label, and give each
packet independent third axes. Third axes may repeat across packets.
Ordered edges within packets give distinct product cells. In particular
ordinary diagonal edges and literal plain/filled-star patterns count
separately. Every unused cell can be filled by a distinct ordinary-only
label, provided the exact count of rows is enough. This constructs an
explicit receiver full-rank polynomial chart, rather than postulating
the projected independence.

The condition mixed_moving assumes total active middle count ≤ k, each
packet size ≤ e, and active diagonal-and-crossed rows plus ordinary-only
labels ≥ k*e, and nonempty honest projection-denominator seeds. The
denominator is a product of the two frame determinants. Shared raw label
identities are kept; Wave11 common_original can intersect these charts
and the coefficient charts on overlapping original factors. The generic
actual_receiver lemma takes actual row representatives and kernel
coverage to prove full tangency, with no independent surrogate rows.

PacketPlainNearest + PacketPlainStar realize every derivative in the
selected plain-star pattern from the genuine donor quotient. Within any
packet the order is strictly increasing and the directions/centers agree;
other packet centers are separated. The first leaf is used at the center,
the center at every leaf. A positive donor kernel and the true Spark
quotient suffice. Build Plain{Nearest,Star} at -M3072 in serial.

What is not asserted: filled-star coefficient-to-product isolation
(including the extra suppression of plain outputs), compatible allocation
on every receiver, or a new complete long-axis domain.
