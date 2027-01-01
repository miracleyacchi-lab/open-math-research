# Uniform mixed family: quantitative obstruction to a block-locked C specialization
Paper-level route obstruction associated with CP0774. It is not an AOP counterexample and not a Lean proof.

Let k>=2, a=3k-1, c=d=6k+1, L=12k-4, M=a^2 d, and s=18k^3-3k^2-2k. Then cM - s(c+L)=1. Decompose the C factor as a direct sum of one 1-dimensional block and k 6-dimensional blocks. Suppose every one of the s actual pure points has its C-factor vector entirely in one of these blocks. The other factor marks are arbitrary, and the allocation of s points among blocks is arbitrary.

For a C-block of dimension x receiving n_x points, choose for each point all x C-direction tangent replacement columns in that block. The L remaining nonradial replacement directions from the other three factors lie exclusively in the point's C-block. These generate the affine tangents with exactly c+L columns per point, by retaining radial direction once. The total columns in the x-block are x*s+L*n_x and the row dimension is x*M. The actual matrix splits over the C blocks. Writing e_x=x*s+L*n_x-x*M, its rank is bounded above by s(c+L)-sum_x max(0,e_x).

The polynomial identity 6(M-s)=L(18k^2-6k-1)+2 implies e_6 = -2 modulo L for every one of the k six-dimensional blocks. If any e_6>0, it is at least L-2 >= 2k-1. Otherwise each e_6<=-2 and, since sum e_x=s(c+L)-cM=-1, the one-dimensional block has e_1>=2k-1. In either case the total lost columns are at least 2k-1. This proves the universal rank upper bound s(c+L)-(2k-1) for these specializations. Allocation n_6=18k^2-6k-1 at each of k blocks and n_1=3k^2-k attains equality in the numerical excess bound, not necessarily in actual matrix rank.

Consequently the fully block-locked C specialization cannot prove the root critical floor, even if D-factor marks cross multiple slots. The result does not contradict CP0774: its separate local specialized witnesses prove nonempty rank opens on the unrestricted common parameter space, not a simultaneous all-point block-locked witness.

Next obligation: use actual marks mixing different C-blocks and check the induced kernel-to-cokernel map, including radial and ordinary tangent elimination. An abstract arbitrary-matrix perturbation is insufficient. No claim that such mixing necessarily achieves the expected rank.
