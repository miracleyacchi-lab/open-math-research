# Two-axis cyclic block reduction and the short seed (9,63,65)

**Status:** general mathematical reduction (M), with an exact finite modular certificate (C) for the literal seed. The reduction, prototype certificate, and composition are **not yet formally checked in Lean** (O). Do not remove this seed from the Lean residual. The prior Lean theorem nine_odd_gap2_iff identifies it as the sole remaining requirement in its parity/gap class.

## General statement

Let A,B,C,I,J,S be positive integers. Use dimensions (A,IB,JC) and R=IJS labels. Choose **shared** exponents u_i,w_k in Z/I and v_i,z_l in Z/J, for first, second-local and third-local indices i,l,k. For each slot s<S, choose integer weights a[s,i], b[s,l], c[s,k]. Construct a prototype with ABC rows indexed by (i,l,k) and S(A+IB+JC) columns. Each slot contributes:
- A[i]: entry b[s,l] c[s,k] in row (i,l,k), zero in other first coordinates;
- B[l,d]: entry a[s,i] c[s,k] when the second coordinate is l and u_i+w_k=d in Z/I, zero otherwise;
- C[k,e]: entry a[s,i] b[s,l] when the third coordinate is k and v_i+z_l=e in Z/J, zero otherwise.

If this prototype has row rank ABC over the complex numbers, the actual R-label affine rank-one tangent sum is surjective, hence GridSpan A (I*B) (J*C) R holds mathematically.

## Proof

Take complex primitive roots xi of order I and eta of order J, including 1 if the order is 1. Index labels by (p,q,s) with p<I, q<J, s<S. The factor coordinates are:
- first: a[s,i] xi^(p u_i) eta^(q v_i);
- second: zero outside block p, and b[s,l] eta^(q z_l) at local index l of block p;
- third: zero outside block q, and c[s,k] xi^(p w_k) at local index k of block q.

For target block (p0,q0) in the second and third axes, the relevant velocity coordinates are exactly:
1. first velocities at labels (p0,q0,s);
2. second velocities in block p0 at labels (p,q0,s) for all p;
3. third velocities in block q0 at labels (p0,q,s) for all q.

These lists are disjoint for distinct target blocks. Each such velocity contributes only to that target block because each other factor with a relevant block index is supported on one block.

Rescale each output coordinate in that block by the inverse of the common nonzero diagonal xi^(p0 (u_i+w_k)) eta^(q0 (v_i+z_l)). For first velocities the remaining factor is b[s,l] c[s,k], up to the scalar xi^(-p0 u_i) eta^(-q0 v_i) absorbed into that first velocity coordinate. For second velocities, additionally rescale the input coordinate l by eta^(q0 z_l). The coefficients are then a[s,i] c[s,k] xi^((p-p0)(u_i+w_k)) in second coordinate l. As p varies, the Vandermonde matrix with nodes 1,xi,...,xi^(I-1) is invertible, so the column span is exactly the span of the B[l,d] columns. The same argument with eta, absorbing xi^(p0 w_k) into the input third velocity, gives C[k,e]. Thus each block has exactly the prototype column span after invertible changes. Shared exponents across slots are essential to common output scaling. Since the prototype spans, we independently realize each output block and sum the velocity choices.

The literal global addition Jacobian now has a nonzero square minor of size A(IB)(JC) as a polynomial with integer coefficients in the factor coordinates. Entries have degree at most two, so the degree in every scalar variable is at most 2A(IB)(JC). A nonzero polynomial of those coordinatewise degrees cannot vanish everywhere on the product of integer grids 0,...,2A(IB)(JC), by induction using the univariate root bound. This supplies bounded grid factors before the target tensor is quantified.

## Specific certificate

For A=9, B=9, C=5, I=7, J=13 and S=3, the format is (9,63,65) and R=273, equal to the critical rank. The literal integer vectors in witness.json and the column types above produce a 405-by-411 prototype. The specified 405 columns have determinant 530 mod 547, so the corresponding integer determinant is nonzero. Arithmetic replay is dependency-free:

    python3 verify_exact.py

The verifier checks common exponents, admissibility, critical rank, the exact modular matrix hash and distinct pivot columns, and computes that determinant independently from the search. Finding inputs was exploratory; the proof depends on the literal data and verifier. An earlier trial with slot-dependent exponents was deliberately rejected: its full prototype rank alone does not prove simultaneous block coverage.
