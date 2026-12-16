# FIRST_GAP §1(4) overflow coefficient chart

Lean checks a block polynomial matrix with ordinary rows K × l and f
coefficient rows. Exterior labels have free K middle coordinates and
l+m third coordinates. Each coefficient row is a specified bilinear form
on the middle and the last m (incoming-slot) coordinates. Subject to
n ≥ K*l+f and a specified onto f-column coefficient minor formed by
coordinate pairs, one specialization is block diagonal: K*l independent
ordinary coordinate labels and f incoming-slot coordinate labels. All
other labels are zero. Thus the chart requires no kernel-bundle choice;
an arbitrary coefficient tuple is the preimage of the combined target
(ordinary=0, desired coefficients).

The pullback lemma certifies that a chart stays nonempty after a specified
polynomial surjective projection of raw label coordinates. Fixed full pivot
ownership should be held during the constructed specializations; moving
pivot/quotient charts and gluing to the actual multiple receivers are not
asserted here. This is preparatory geometry for the paper's first-gap
overflow construction, not the full case theorem.

Build with Lean 4.33.1, -j1 -M3072, in order PacketOverflowChart,
PacketOverflowPullback. See both supplied logs and the checksums.

PacketOverflowExterior (after Pullback) proves the actual coordinate
surjectivity for every raw exterior label independently when the pivots
are fixed: use a surjective middle quotient P, a surjective third quotient Q,
and an incoming extractor E satisfying QZ=0, EZ=1 on the matrix Z of incoming
third columns. The two third outputs can be set simultaneously by correcting
inside ker Q using Z. Its raw_demand theorem then gives the literal ordinary
products and requested coefficient products from these raw exterior variables.
This closes the fixed-pivot pullback, not the moving-pivot simultaneous chart
or the perturbative tangent subtraction and limit.
