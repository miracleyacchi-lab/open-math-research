# Universal two-head cross injectivity without a finite rank certificate

## Result

For every a >= 2, over any field with at least three elements, two independently parametrized head blocks of width 2, each with a pure labels, have a generically injective ordered cross conormal map. A single explicit specialization, given by cyclic neighboring coordinate sums, proves this for all a. No modular matrix elimination, torus period, or stored coefficients are needed for cross blocks. This replaces even the single 52x52 cross witness of the preceding Fourier-core argument. Does not prove the covered-region (local/common-core) condition or the entire square H2.

## Proof

Let I=Z/aZ, let V,W have dimension 2, and write F_i as a bilinear form on V x W for each i in I. In an ordered cross, one arm is evaluated with the first and head-y factors from block b, the other with the first and head-z factors from block c. See HeadCoreFactorPort.crossEq/crossAt, HeadCoreSupport.cross_of_conormal. The two sets of factors are independent because b!=c.

Choose scalars s_i with s_i != s_(i+1) for every i cyclically. Explicitly use 0,1 alternately when a is even; for odd a>=3 use 0,1 alternately up to i=a-2 and set s_(a-1)=2. For arbitrary characteristic with at least three elements, use three distinct field elements instead of the literal 0,1,2 if necessary. For a=2 the two cyclic neighbor sums below happen to coincide; that causes no problem.

In block b use x_i=e_i, y_i=(1,s_i).
In block c use x'_i=e_i+e_(i+1), z'_i=(1,s_i).
The unused head and core factors can be arbitrary; choose nonzero ones if desired.

The first-arm cross equations y_i^T F_i=0 imply
F_i = (-s_i,1)^T (p_i,q_i)
for scalars p_i,q_i. The second-arm equations are
(F_i + F_(i+1)) z'_i=0.
Because the two column vectors (-s_i,1)^T and (-s_(i+1),1)^T are linearly independent, these imply
p_i+s_i q_i=0, and p_(i+1)+s_i q_(i+1)=0.
Applying the second identity at the previous cyclic index gives p_i+s_(i-1)q_i=0. Subtraction yields (s_i-s_(i-1))q_i=0, whence q_i=0, p_i=0. Thus F_i=0 for every i, proving injectivity. The square cross matrix has size 4a x 4a, so its determinant polynomial is nonzero.

On the independent affine pure-factor parameter space of any finite collection of head blocks, each ordered pair determinant is nonzero by the same specialization of its two blocks. The finite product of those polynomials and any independently witnessed covered-region full-column-rank minor is nonzero over C. Therefore a common tuple exists, regardless of whether an explicit covered-region witness satisfies any of the cross conditions. This uses distinct parameter coordinates for each block, not independence of overlapping generic subspaces. It also retains fixed coordinate marks on the core (they do not occur in the ordered cross matrix).

This argument works with arbitrary common-core dimension h: only the two private head coordinates enter the cross restriction. The same proof applies to each retained head-core anchor whose heads are width 2 and carry a independently parametrized pure labels, provided its covered-region condition is established on the same parameter space. No claim for differently sized heads or different point counts.

## Lean route

The sibling CrossKernel.lean is an uncompiled proof candidate for the algebraic core, formulated for a general cyclic-neighbor permutation and scalar coloring, with no finite enumeration. To finish the general geometric interface, supply the cyclic permutation on Fin a and alternating coloring (or simply use distinct complex natural casts), instantiate the literal cross restriction, and reuse polynomial-minor gluing. It should replace the finite crossOK requirement, not attempt to prove that every old fixed integer crossOK boolean is true. Keep the old verification modules unchanged until strict checking of the new route. No Lean executable available in this session; no claim that the candidate compiles, and no official submission.

Sources: ResearchVerification/Friedland/SquareH2/HeadCoreFactorPort.lean; HeadCoreSupport.lean; preceding torus-fourier-core-simplification/PROOF.md, commit 57208a193200da001e62023e3c969e0004e64181.
