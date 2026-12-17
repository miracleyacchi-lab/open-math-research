# FORTYEIGHT §2: exact boundary for the first-projective-velocity witness

**Fixed paper path.** 58927f72:fortyeight-and-hall-windows/FORTYEIGHT.md §2
(lines 110–125) → e4a9da05:fixed-axis-and-finite-exception-reduction/OLD_CODE_GROWTH.md §1
→ d6821a71:affine-fiber-and-split-global-ranks/STATIONARY_FOURIER.md (lines 7–110).
See PAPER_INPUTS.sha256 for exact files. This is an interface audit, not a
new Lean proof, and no checked Hessian module was rebuilt in this audit.

**M, data already verified.** MixedContactLocal.true_radical (commit
86cd1d6) puts each pair component of an actual Jacobian relation in
the local restricted Hessian radical. MixedContactProjective.true_survives (5a701866)
then states that an *already first-nonstationary* relation gives a nonzero
element of this radical after quotienting by all marked pair radials.
LeanWave39/LongPencil/Sources/FullActive28.lean at 53cb39ad has
full_active28: failure of SpanAt gives a common open where for each label
some true relation has a nonzero *pair* component modulo all radials.
It does not assert that this component has nonzero first projection.
EveryLabel28.one_active28/every_label28 likewise concern the pair, not
the first factor. The two axes are asymmetric in the singleton-mixing
argument; choose the first, rather than silently exchanging them.

**O, next independent mathematical/formal lemma.** Fix one common
triple placement. Let Q be the quotient of the pair space by the span of
the actual marked radials x_i⊗y_i; let U_i be the image of x_i⊗B in Q.
Establish, on a nonempty principal open of the same marks including the
third factors z_i, injectivity of
    (direct sum_i U_i) -> Q⊗C, (u_i)_i -> sum_i u_i ⊗ z_i.
This is the genuine coded pure-second-arm assertion in STATIONARY_FOURIER,
not mere dimension/budget agreement. The fixed manuscript constructs the
nonzero witnesses by pure arm batches, two conics, cyclic Fourier
propagation, and summing floors of batch capacities. Separate nonzero
minors for batches may be combined only because they are polynomial in
the same pair parameters and use disjoint auxiliary slices of C.

**M, short paper connection after that lemma.** If every first velocity of
a true global relation is radial, project its Jacobian equation to Q⊗C;
terms with third velocity and with first-projective scaling vanish there.
The resulting pure-second equation forces every u_i=0 by injectivity.
Therefore every projected pair component is zero, contrary to any
witness of full_active28. Equivalently a nonzero pair witness implies
that some label of the *same* true relation is first-nonstationary.
At a generic point also choose nonzero first marks, maximum Jacobian
rank, and independent pair radials, so orbit_kernel31 can extend
and symmetrize that witness before MixedContactTriple.triple_select.
The quantitative cost and genuine global Hessian plane span are not
consequences of this connection.

**Search scope.** Pinned 53cb39ad archive and its ResearchVerification
Lean sources were searched for stationary/pure-second/Fourier routes.
Fourier modules for other purposes and pure-second numerical arguments
are not exact end-to-end terminals for the displayed injectivity. No
verified Lean endpoint for STATIONARY_FOURIER was located in this scope;
this does not assert an exhaustive negative on every remote branch.
