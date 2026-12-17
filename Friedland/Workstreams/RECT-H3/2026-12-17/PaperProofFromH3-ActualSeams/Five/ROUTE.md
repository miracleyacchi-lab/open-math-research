# The live FIVE seam uses only chain certificates

**Scope.** Strict official H3, (a=5), (41le b<2600), (cge L+5), (E>2b); the early row already handles (cle L+4) and the small-deficit row handles (Ele2b). This cuts only the dependency on dense FIVE certificates from the LIVE seam, not from any other archived proof. The fixed source is commit `72f08c7bb48c600aeeb26a8b768d110bcc00f6b8`, path `Friedland/Workstreams/RECT-H3/2026-12-16/five-rows-and-third-width`. Other width regimes (small widths and the unlimited tail) are separate.

## M: why the chain is a literal tangent certificate

Let (P=1009), (L=b+3), (f=E-L). In the finite field, write (W) for a basis of the kernel of the (R) pair evaluations (x_iotimes y_i). For the first (c) labels choose (z_i=e_i). A conormal is now exactly a list of (c) slices (Wv_i) with (v_iin K_i=ker C(i)), where (C(i)v) is the list of contractions ((Wv)y_i) and (x_i^T(Wv)). The last labels impose (C(j)sum_i z_{ji}v_i=0). These equations exhaust the three kinds of tangent columns; radial overlap does not change the kernel.

Place slice (i) on the half-open interval ([if,(i+1)f)); for each block (j), choose third factor with entries 1 exactly on the slices intersecting ([jL,(j+1)L)). The range (0<f<L) means there is at most one slice straddling the right boundary, and it is new in that block. The rank inequality (cfle(R-c)L) is equivalent to critical capacity (cEle RL). Thus all block constraints have genuine distinct third labels. When labels remain, giving them any third factors can only reduce the conormal further.

Before a block, preserve a one-to-one parametrization of *all* histories satisfying already used equations. If a slice crosses its left boundary, the carried map to that slice is injective, a fact checked at the preceding block. Append free coordinates in the kernels for exactly the new slices; take the nullspace of the block contraction of the sum. This now parametrizes exactly the histories extended through this block. Restriction to the right-straddling slice preserves those histories faithfully precisely when the projection from the new nullspace to the last slice's coordinates is injective. That is the script's test. At an exact right boundary there is no carry and the program checks that the nullspace is zero. In particular the terminal boundary at (cf) is exact, and the conormal vanishes. No matrices outside the literal conormal system have been treated as extra tangent columns. The modular computation proves a nonzero full minor of the integer-lifted tangent matrix. Its polynomial degree is at most (2abc). Repeated univariate interpolation then gives one common set of bounded integer marks for every complex target.

For any smaller (c') in the same critical-rank interval, an onto linear projection of the third space sends each full tangent span onto the target ambient space. Choose it so none of the finitely many nonzero third factors vanish: the bad projections are a finite union of proper linear conditions inside the open set of full-rank maps. The projected rank gives a new polynomial minor at size (c'), **then** apply the bounded-grid interpolation at size (c'). One must not carry the larger grid bound through the projection.

## C: exactly which endpoints survive this cut

The exact scalar selector partitions cases into prior / mixed / repeated / unresolved. For (E>2b), (2(c-L)<L); indeed (2b(2L+t)<5bL) follows from (E=lfloor5bL/(2L+t)floor>2b). The strict upper bound also follows from (c<L+L/2<4(b-1)) for (bge41). Thus the loop covers the stated window. Within a fixed ((b,R)), retain the greatest still-unresolved (c), not the greatest (c) from an unrelated critical interval. The only three endpoints newly unnecessary in this seam are ((5,45,51),(5,47,53),(5,55,61)); all have (c-L=3). All 26 live endpoints satisfy (0<f<L), and therefore need only the chain above. The mixed and repeated *arithmetic* tests rely on their respective geometric implications from the pinned FIVE §§2–4; counting them is not a rank certificate.

Reproduce:
```sh
node a5-gates.js | diff -u a5-gates.log -
python3 live.py | diff -u live.log -
OPENBLAS_NUM_THREADS=1 python3 live_chain.py | diff -u chain.log -
```
