# Independent audit of the uniform supported core construction

Date: 2026-12-08.

Reviewed proof: ../core/PROOF.md, SHA256
60ed9d92c550902a71b570cc4262597d2244486e5afc1d0923152d78e7702992.

Reviewed computation: ../core/verify.py, ../core/VERIFICATION.json,
../verify_bases.py, ../BASE_VERIFICATION.json, and the literal tangent
assembler and modular elimination imported by the latter verifier.

**Conclusion.** The two-column growth lemma, its common-factor
compatibility, the three-base reduction, and the bounded-cluster
completion are valid. Together with the stated exact bases and the
retained ordinary-cell argument, they give the claimed uniform
three-support witness for every even \(a\ge6\) in
\((a,2a-1,3a)\). This conclusion does not extend to the original single
long cycle or to arbitrary formats in Friedland's conjecture.

## 1. The symbolic growth step

There are \(g\) first-factor planes, hence first dimension \(2g\).
The old system has \(2g\) full points, \(q\) third-arm-only pairs
per plane, and \(E\) first-arm-only pairs. Its support graph must
allow a matching of the \(g\) mixed labels to the \(g\) planes.

Enlarging the second factor by \(F=\langle f_0,f_1\rangle\) adds
an ambient sector of dimension \(12g\). Put all old second factors
in the old summand. The new sector then receives exactly:

* \(4g\) dimensions from the second arms of the \(2g\) old full
  points;
* \(6g\) dimensions from two new third-arm-only pairs per plane;
* \(2g\) dimensions from one new first-arm-only pair shared by all
  first-factor planes.

These are dimensions of available columns before rank is proved,
and sum to the required \(12g\).

The coordinate witness is correct. In a single plane, the two
new third-arm-only pairs have first factors \(u_1\) and
\(-u_0+u_1\), with second factors \(f_0,f_1\). The conormal
therefore has the form
\[
(1,0)\otimes f_0^*\otimes\eta_0+
(1,1)\otimes f_1^*\otimes\eta_1.
\]
The pure second arm at first factor \(u_0\), third factor \(e_0\)
kills the \(e_0\) evaluations of both \(\eta_j\). The single
shared first-arm-only pair
\((f_0+f_1,e_2)\) kills both \(e_2\) evaluations because
\((1,0),(1,1)\) are independent. The matched mixed second arm
at first factor \(u_0+u_1\), third factor \(e_1\) kills the
remaining evaluations, with coefficients \(1,2\). Thus the
conormal is zero over \(\mathbb C\).

The important sharing check is that the last pair is one pair
globally. Its first arm contains both first-coordinate directions
in every plane. No independent copies of its second and third
factors were introduced.

The matching specialization sets other allowed components of a
mixed first factor to zero. This is a point of the closure of the
prescribed support chart and is legitimate for proving a polynomial
minor nonzero.

## 2. Simultaneous old and new minors

The old and new proofs use some of the same full-point first and
third factors. The proof does not falsely require independent
choices of those factors.

All old and new allowed factors form one irreducible affine
parameter space. An old full-rank minor is a nonzero polynomial
in its coordinate ring. The displayed tile supplies a second
nonzero polynomial in the same ring. Their product is nonzero.
At a point in its nonvanishing locus, the old and new second-factor
sectors are direct summands and both have full rank.

The parameter restrictions used in this argument are exactly the
old/new second-factor specialization and the prescribed linear
first-factor supports. They impose no equations that could make
the pullback of the old minor vanish identically. Additional open
requirements, including nonzero components and distinct own first
directions, can be intersected with the same nonvanishing locus.

Consequently
\[
(B_0,q,E)\longmapsto(B_0+2,q+2,E+1)
\]
is an actual supported growth theorem.

## 3. The fixed bases are the required systems

For \(g=3,4,5\), the displayed generator produces exactly:
\[
(\dim A,\dim B,\dim D)=(2g,4g-1,3),\qquad
2g\text{ full points},\qquad g(4g-2)\text{ third-arm pairs}.
\]
There is one pure full label in each plane. Every other own label
is third-arm-only. Mixed label \(\alpha\) uses the three distinct
groups \(\alpha,\alpha+1,\alpha+2\pmod g\), with its one common
second and third factor used in every arm.

Both matrix assemblers retain exactly these columns. In particular,
the zero dummy third factors at auxiliary labels do not discard
their third arms: these depend only on their first and second
factors. No full arm has been retained for an auxiliary label.

The two implementations use modular integer Gaussian elimination,
not floating-point rank. All quantities reduced modulo 1009 or
1013 fit far below the signed 64-bit bound. The pivot product in
the dedicated verifier includes row-swap signs and therefore is
the determinant of its selected full-row square minor.

The recorded full ranks \(198,360,570\), with nonzero selected
minor residues, are exact finite base certificates. A single
nonzero residue proves the corresponding integer minor nonzero
over \(\mathbb C\). The two primes are checks of those fixed
integer tuples, not samples in an unbounded induction.

## 4. Cluster gluing preserves the actual full labels

Every \(s\ge3\) is a sum of 3, 4, and 5. For a cluster of size
\(g\), applying the growth step \(2(s-g)\) times yields
\[
B_0=4s-1,\quad q=4s-2,\quad E=2(s-g).
\]
The number \(E\) is exactly the number of full labels outside that
cluster.

An outside full label contributes its first arm into this cluster;
its other two arms lie in its own cluster. Conversely, a
third-arm-only pair contributes only to its assigned plane.
The original supported system thus splits into the cluster systems
claimed in the proof.

For each cluster the map from global allowed factor variables to
its local variables is surjective. In particular, outside full
labels have unrestricted second and third factors, whatever their
first-factor support may be. A nonzero local minor pulls back
nontrivially. Products of these pullbacks show that all cluster
ranks hold simultaneously despite the shared global labels.

The resulting supports form disjoint cycles of lengths 3, 4, and
5. Every mixed label meets three distinct planes and every plane
has three incident mixed labels. Those are exactly the incidence
properties used by the retained ordinary-cell argument; connectivity
of a single large support cycle is not used there.

The core auxiliary pairs are the original pure labels in the other
third-factor cells. Their first and second factors remain free
shared coordinates. The core minor and the ordinary-cell minors
therefore coexist by the same product argument.

## 5. Sharpness arithmetic and the equality case

For \(a=2s\ge6\), \(b=2a-1\), \(c=3a\), \(r=a^2\), and
\(L=5a-3\), the stated pair conormal formula is
\[
F_2(t;r)=
\begin{cases}
L(2a-t),&t\le b,\\
2a,&t=b+1,\\
0,&t\ge b+2.
\end{cases}
\]
At \(b+2\) the unsaturated formula is \(5-a<0\); monotonicity
then gives the last range. The successive slopes
\(-L,-(3a-3),-2a,0\) are nondecreasing.

For \(0\le k\le s\), convex balancing puts \(k\) planes at \(b\)
pure labels and \(s-k\) planes at \(b+1\). It gives
\[
\delta_{\min}(k)=kL+(s-k)2a=a^2+(3a-3)k.
\]
Since \(k\) mixed long arms supply at most \(kL\) dimensions,
\[
\operatorname{corank}\ge a^2-2ak=2a(s-k)>0
\quad\text{if }k<s.
\]

At \(k=s\), a full witness must attain this minimum. The strict
slope change at \(t=b\), together with mean pure count \(b\),
forces all paired counts to equal \(b\). The retained support
capacity bound is therefore applicable and requires every mixed
label to meet at least three planes. The construction attains both
minimum mixed count \(s\) and minimum support degree three.

This equality argument was added explicitly during review; it
closes the hypothesis check for the final sharpness claim.

## 6. Scope retained after audit

The result is a uniform construction for one family and one class
of first-factor decompositions. Its unbounded step is proved
symbolically and only three fixed bases use exact computation.
It is not evidence that every prescribed support pattern works,
and it is not a proof of the full generic-rank conjecture. The
proof correctly states both limitations.
