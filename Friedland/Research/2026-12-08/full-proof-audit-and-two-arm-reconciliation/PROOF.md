# Sharp range of the rational-density two-arm rank formula

This is an audit and synthesis of the retained 2026-12-03 Euclidean-pole
theorem, not a new proof of Friedland's conjecture. The earlier theorem is
`Friedland/Research/2026-12-03/euclidean-pole-two-arm/PROOF.md`, Sections 1--4.
Its complete count formula already includes the elementary k<=n result in
ELEMENTARY_RANK.md of this audit packet. That result must not be counted as new.

Let E,B,C have dimensions n,p,q, with 1<=u<n and p,q>=1. Put k=(n-u)p.
The actual two-arm span consists of k row pairs x_i tensor y_i tensor C,
and s radial pairs E tensor v_j tensor z_j. Let rho denote its generic
(equivalently maximal) dimension over C, not its value at every tuple.
The candidate formula is

    rho = kq + min(upq, ns).                                (F)

## 1. Exact sharp uniform threshold

Formula (F) holds for every q>=1 and s>=0 if and only if

    up>=n and (n-u)p>=n,

equivalently

    p >= ceil(n/min(u,n-u)).                                (T)

Here "if and only if" concerns uniform validity for all q,s; individual
smaller cases may still satisfy (F).

### Sufficiency from the existing complete theorem

In the old notation set common space A=B (dimension p), U=E (dimension n),
Z=C (dimension q), number of marked pairs P=s, number of dummy pairs Q=k.
Counts s>=pq generically fill E tensor B tensor C, so assume 0<=s<=pq.
Condition (T) implies p>=2, Q=k>=n=dim U, and pn-Q=up>=n.

If s<q, the old low-mark formula gives

    rho = qk+s min(n,pn-k) = qk+ns.

Since up>=n and s<q, ns<=upq, so this is (F).
If s>=q, both counts lie in the old middle regime and its formula gives

    rho = min(npq, ns+qk) = kq+min(upq,ns).

This uses the old Euclidean-pole construction. The Fourier construction
itself need not retain maximal rank when p<n.

### Necessity

If up<n, take s=1 and q>=max(2,ceil(n/(up))). The old low-mark formula
(or its common-dimension-one formula if p=1) gives rho=kq+up, whereas
(F) predicts kq+n. Thus (F) fails.

If k=(n-u)p<n, choose q>=ceil(n/k), and s=pq-1. Formula (F) predicts npq,
because kq>=n. The exact k<=n theorem gives

    rho=n(pq-1)+k=npq-(n-k)<npq.

This argument also covers p=1. Hence both inequalities in (T) are necessary.

## 2. Critical radial count: exact deficiency

Set s=ceil(upq/n). For p>=2, the old theorem yields the complete cases

    k<n:          npq-rho=(n-k)floor(kq/n),
    k>=n, s<q:    npq-rho=up(q-s),
    k>=n, s>=q:   npq-rho=0.

For p=1 the formula is rho=ns+qk-sk, also explicit.
In particular, for every p the critical count fills for all q if and only
if (T) holds. When either inequality fails, sufficiently large q has the
positive deficiency displayed above.

The special case n<=p in the latest Fourier-grid proof implies (T), but
is stronger than necessary. For example n=29,u=9,p=4 satisfies (T), even
though p<n. The critical s for q=5 is 7, and the actual two-arm system has
rank 580 in dimension 29*4*5=580. The exact calculation is retained as a
transcription check; the old theorem proves the unrestricted result.

## 3. Original ordered critical formats satisfy the local threshold

Take 3<=a<=b<=c<=(a-1)(b-1), let D=a+b+c-2 and g=gcd(a,b+c-2).
Set n=D/g, u=a/g, p=b. Then

    up=ab/g > D/g=n,

since c<=(a-1)(b-1) gives D<=ab-1. Also

    (n-u)p-n
      = [b(b+c-2)-(a+b+c-2)]/g
      = [(b-1)(b+c-2)-a]/g >=0.

The last inequality follows from b>=a>=3 and c>=b. In fact the numerator
is at least 2(b-1)^2-b>0. Thus the actual two-arm rank formula is already
proved at p=b for every original ordered critical format, even when
n>b or n>c.

The numerical substitution uses a first space E of dimension n, not the
original first space of dimension a. It verifies a local theorem's
parameter conditions; it does not identify the auxiliary matrix with the
original full tangent matrix.

This closes the independent local two-arm question, not the whole tensor-rank problem.
The real full-tangent system has shared central factors, three arms from
each same point, and one global point budget. The existence of optimal
base full-tangent configurations and globally compatible allocation is
not supplied by the two-arm theorem. A construction with separate row
and radial labels cannot be counted as r independent full tangent points.

## 4. Why simply extending the Fourier witness is insufficient

For n=5,u=3,p=3,q=5,s=9 the Fourier multiplicities are all 3. In each
mode the repeated residue groups of E-coordinate rows have dimensions
2,2,1 in the three-dimensional residual first space. The corresponding
z spaces have dimension at most 3 in a five-dimensional space. If the
first two tensor-product spaces both have dimension 6, their first
subspaces meet in at least dimension 1 and their z subspaces also meet
in at least dimension 1, so their sum has dimension at most 11. If
either space has smaller dimension, its dimension is at most 4 and
the same upper bound holds. The third contributes at most 3.
Therefore each mode has rank at most 14,
below the required 15. The literal Fourier construction has rank at most
30+3*14=72, although the unrestricted actual two-arm rank is 75 by the
older theorem (and independently in the retained exact controls).

No universal full-tangent determinant has been proved in this audit.
