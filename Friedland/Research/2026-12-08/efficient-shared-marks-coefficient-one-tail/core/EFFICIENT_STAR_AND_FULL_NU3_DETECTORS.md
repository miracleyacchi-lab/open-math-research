# Efficient star detectors and a full-surplus nu3 lift

Independent proof audit, 2026-12-08 JST. All vector spaces and parameter
varieties below are over C. Every annihilator W^perp uses the algebraic
bilinear row/column pairing, with no complex conjugation. This note proves
actual-factor detector statements;
it does not infer a uniform theorem from a finite rank computation. Positive
corank formulas refer to the specified restricted head/core family, rather than
to the generic conormal of the unrestricted tensor format.

## 1. Notation and the actual scalar input

Let a=2s+1. In one width-two head block, use the pure first basis and nodes t_i
with distinct nonzero squares. Write a mixed first factor as a row of a matrix
X. The mixed points in the detector specialization have both long factors equal
to the designated star vectors. The stars have pure-tail values t_i^3 and t_i,
respectively. In nu1 the core width is h=s; in nu3 it is h=s+1 and one additional
coordinate E has zero pure tails.

The actual radial and mixed-head equations, including both core-tail
corrections, are derived in Sections 2 and 5 of the pinned
`../sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`.
For a reserved tensor alpha beta chi, put Y power s+1+b in the beta slot and
Z power l in the chi slot, where

    b >= 0, l >= 4, b+l <= s.

The exact coefficient calculation of Section 5 of
`../sources/PREVIOUS_SCALED_COPY_PROOF.md` gives

    q_i(star) = t_i^(-3) p_i(star)
                 + c(b,l) alpha_i t_i^(s+b+l-4),
    c(b,l) = floor((l+(b mod 2))/2)-1 > 0.                 (1)

The mixed core-tail corrections vanish here because beta and chi annihilate
the star, and in nu3 also E. They have not been discarded for general core
forms. Set p_i(star)=t_i^3 v_i and D=diag(t_i). The homogeneous star matrix and
the actual inhomogeneous column of exponent n=s+b+l-4 are therefore

    H_X = [X D^3; X D^4; X; X D^2],
    Q_n(alpha) = [0; 0; X D^n alpha; X D^(n+2) alpha].   (2)

An overall sign in the Schur right side is immaterial. These are the actual
mixed equations after the exact radial elimination, not freely prescribed
linear maps. If L is a left-kernel matrix for H_X, the detector is L Q_n.

All scalar arguments below stay within b+l<=s. In particular they make no
claim about interpolation overflow; that issue is separate.

## 2. A five-slice, two-mark detector with three residual rows

Use nodes 1,2,3,4,5 and

    X = [1 1 1 0 0]
        [0 0 1 1 1].

It has rank two. A basis A of its kernel is the matrix with rows

    (-1, 1, 1), (1,0,0), (0,-1,-1), (0,1,0), (0,0,1).

The homogeneous matrix H_X has rank five. One exact left-kernel matrix is

    L = [4467/136000 -369/8000 -10423/680000 61/8000 -1489/85000 1 0 0]
        [-12/17       0        11/85          0       -36/85     0 1 0]
        [27/340      -9/20     -63/1700       1/20    -18/425    0 0 1].

In particular L H_X=0 and rank L=3. Put

    V = L [0;0;X;XD^2]
      = [-1489/85000 -1489/85000 83511/85000 1  1]
        [49/85        304/85       729/85      0  0]
        [-18/425      -18/425      3807/425   16 25].

The detector restricted to ker X is M_n=V D^n A. Cauchy--Binet gives the exact
identity

    det M_n = -(7584/10625) 8^n + (807/680) 10^n
              +(63099/10625) 12^n -(1053/85) 15^n
              +(441/85) 20^n -(55728/2125) 24^n
              +(40257/680) 30^n -(2736/85) 40^n.         (3)

This determinant is strictly negative for every integer n>=1. Indeed

    det M_1 = -3092313/21250,
    det M_2 = -27857277/2125.

For n>=3, the negative 40^n term dominates the positive 30^n term: at n=3
their absolute-value difference is 7847325/17, and their ratio subsequently
increases by 4/3. Also

    55728/2125 - 441/85 - 63099/10625 - 807/680
        = 1182453/85000 > 0.

Thus the negative 24^n term dominates the positive 20^n,12^n,10^n terms for
every n>=0. The other two terms are negative. This proves the all-n claim.

### Local simultaneous columns

For any set of at most three distinct cells (i,d), with a separate freely
chosen alpha_i in ker X for each distinct first index i and n_d>=1 distinct
whenever d differs, the columns V D^(n_d) alpha_i can be made independent.
For three columns there are just three repetition patterns:

* If their first indices are distinct, choose their images independently,
  since every M_n is invertible.
* If exactly two share a first index, use alpha=(-1,1,0,0,0) for that index.
  Their images are -V_1+2^n V_2. The columns V_1,V_2 are independent, so the
  two images are independent at distinct n. The remaining image is arbitrary.
* If all three share the first index, use alpha=(1,0,-1,1,0). Their images are
  V_1-3^n V_3+4^n V_4. The constant
  det[V_1,V_3,V_4]=-63099/10625 is nonzero, and the matrix of powers of the
  positive distinct bases 1,3,4 at three distinct exponents is nonsingular.

The last assertion follows directly from the elementary zero bound for
three-term generalized polynomials: after removing the lowest power, the
derivative of c_0+c_1 x^p+c_2 x^q, 0<p<q, has at most one positive zero.
Hence that polynomial cannot have three distinct positive zeros unless it is
zero. The cases of one or two columns follow from the same constructions.
For fewer than three columns, select any nonzero square row minor.

The exact fixed-size calculation is reproduced by
`verify_efficient_star_gadget.py`. Equation (3), with the displayed dominance
argument, supplies the uniform assertion.

## 3. Ordinary blocks and hierarchical scaling

Two smaller ordinary blocks are also used:

* Three slices and one mark X=(1,1,1), at nodes 1,2,3, have homogeneous rank
  three and one residual row. The left kernel (-60,11,-36,85), acting on
  alpha=(1,-1,0), gives P_n=49-304*2^n, nonzero for every n>=0.
* Four slices and one mark X=(1,1,1,1), at distinct positive nodes, give a
  square invertible H_X. This is the generalized Vandermonde matrix with
  exponents 0,2,3,4, so contributes no residual row.

The five-slice block contributes three residual rows. For any integers N,G
such that N+G is divisible by four and 0<=G<=3N/5, an ordinary direct sum with
N slices, (N+G)/4 marks, and G residual rows can be constructed as follows.
When G<=N/3, use G three-slice blocks and (N-3G)/4 four-slice blocks. When
N/3<=G<=3N/5, use

    b_5=(3G-N)/4 five-slice blocks,
    b_3=(3N-5G)/4 three-slice blocks.                    (4)

These are nonnegative integers, and their slice, mark, and residual counts are
respectively N,(N+G)/4,G. Every block has no zero column of X. For j=1 and 2,

    rank [X; X D^j] = 2 * number_of_marks               (5)

on each block and hence on the direct sum. For the five-slice block, the two
private pairs of coordinates of the two rows give four independent rows.
The other blocks have one nonconstant row pair. These facts hold at any
positive group scaling.

Now let I be a lower ideal of rho cells in three coordinate indices, where
1<=rho<=G. Its projection onto the last two indices is a Ferrers diagram J.
Let lambda_j be its row lengths and e_j=sum_{v<j}lambda_v. Put Y power
s+1+e_j in the beta_j slot and Z power 4+l in the chi_l slot. Thus

    d=e_j+l runs once through 0,...,|J|-1 on J.

The scalar input (1) is valid if s>=rho+3. Take M>=rho, and give the component
of alpha_i in ordinary group g the form R_g^(M i) v_{i,g}, with v_{i,g} in
that group's first-mark kernel. Scale that group's nodes by R_g. After the
homogeneous row adjustment, its detector entry in column (i,j,l) is

    c(e_j,4+l) R_g^(s+M i+d) V_g D_g^(s+d) v_{i,g}.    (6)

The weights w=M i+d are all distinct. Select at most the available one or
three residual rows from each nonzero-surplus group, with total rho rows.
Order the scales lexicographically. In the determinant, the largest exponent
of the first scale assigns to that group the unique set of largest weights
of its chosen size; repeat for the next scale. Consequently the coefficient
of the lexicographically largest monomial is a signed product of local
minors on disjoint sets of at most three cells. Every factor is a nonzero
polynomial in that group's variables v_{i,g}, by Section 2 and the
three-slice formula. Those variables are independent between groups.
Therefore the determinant polynomial is nonzero.

The first reserve can also be required to have dimension rho. Indeed

    dim ker X = N-(N+G)/4 >= G >= rho.

Full rank of the rho chosen covectors is a nonempty open condition in the
same irreducible space of their components. It intersects the detector open.
Likewise all nodes can be required to be positive, distinct, and to have
distinct squares: the real polynomial just exhibited cannot vanish on a
nonempty positive open box. A change of pure first basis transports the
independent chosen reserve covectors to any fixed abstract reserve basis.

This proves the following **ordinary detector lemma**: under (4)'s integrality
and range, for every lower ideal of rho<=G cells, the actual star family has
homogeneous injection and rank rho on that ideal, provided s>=rho+3. The
first reserve and mixed factors are treated as parameters of the common
restricted family, not independently reassigned to different final blocks.

In particular, at N=a and G=gamma, every positive odd gamma with

    a+gamma divisible by four,  gamma<=s-3              (7)

has a full gamma-row nu1 detector. The range G<=3N/5 is automatic in (7).

## 4. Transverse reserve planes and the E-variable elimination

The following two elementary incidence facts address the common first support
in the nu3 lift.

**Lemma 1.** Let D be diagonal on C^N with distinct positive entries and X a
rank k matrix with no zero columns and rank[X;XD^j]=2k, for j=1 or 2. Put
K=ker X. If 2d<=N, a generic d-plane W in K satisfies

    W intersect D^j W = 0.                             (8)

Proof. A failure supplies a nonzero v such that v,D^j v both belong to W.
An eigenline of D^j cannot lie in K, since no column of X is zero. Thus their
span is a two-plane. Such v lies in K intersect D^(-j)K, which has dimension
N-2k. Its projective parameter space has dimension N-2k-1. For a fixed such
two-plane, requiring its containment in W has codimension
2(dim K-d)=2(N-k-d) in Gr(d,K). The incidence dimension excess is

    (N-2k-1)-2(N-k-d)=2d-N-1<0.

The case d<2 is immediate from the same eigenline exclusion. The bad locus is
closed by projective incidence, so its complement is nonempty and open.

**Lemma 2.** Suppose N is even, W is a d-plane satisfying (8), and d<N/2.
Let U=W^perp. For N/2 generic rows Y in U, the square matrix

    [Y; Y D^j]                                         (9)

is invertible. The conditions for j=1 and j=2 hold simultaneously whenever W
satisfies both transversality conditions.

Proof. For a nonzero column v, consider the two linear functionals on U
given by v and D^j v. Their rank is never zero by (8). The projective locus
where their rank is one has dimension at most d. To see this, use a scalar
lambda and the condition (D^j-lambda I)v in W. Away from eigenvalues, its
projective solution fiber has dimension d-1, with one parameter lambda.
At each eigenvalue the linear map has one-dimensional kernel, so the
projective preimage of W has dimension at most d. The case where the first
functional itself vanishes is contained in P(W), of dimension d-1.

For rank-two v, each row of Y imposes two independent conditions; the bad
incidence excess over the Y-parameter space is at most (N-1)-N=-1. For
rank-one v it is at most d-N/2<0. Projection from the projective v-space
therefore gives a proper closed bad locus. Its complements for j=1,2
intersect in the irreducible space U^(N/2).

## 5. Full-surplus nu3 lift

Suppose a=2s+1 and gamma is a positive odd integer such that

    gamma congruent a modulo four,  gamma<=s-3.        (10)

In particular a>=9. Set

    N=a-5, d=gamma-1, k_0=(N+d)/4=(a+gamma-6)/4.

Then N is even, N+d is divisible by four, and
d<=N/2-2<3N/5. Make an ordinary N-slice, k_0-mark family with d residual
rows by Section 3, and let K=ker Xstar in its ordinary coordinates. Add one
disjoint copy of the prior five-slice, four-mark nu3 gadget. That fixed gadget
has homogeneous rank 15, one residual row, and a nonzero first reserve line
annihilated by all its first marks. Its scalar output is

    P_n^(3)=-19289421+77157684*2^n-104399496*3^n
             -130834528*4^n+522204375*5^n >0  (n>=4). (11)

The complete fixed factors and exact rank certificate are in
`../sources/FIVE_SLICE_SCALAR_GADGET.md`; positivity follows
because the last term already exceeds the sum of the absolute other terms
at n=4, and every corresponding ratio subsequently decreases.

Choose a d-plane W in K satisfying both (8) and add N/2 E-only mixed points:
their long factors are E,E, their first coordinates on the special five
slices are zero, and their ordinary first rows Y lie in W^perp. Lemma 2 makes
both [Y;YD] and [Y;YD^2] invertible. The E-only equations have zero reserved
core-tensor right side. They remove exactly the 2N ordinary E-strip variables
and have no star-strip entries. All ordinary star marks and the special
five-slice marks already annihilate the reserve

    special reserve line direct-sum W,  of dimension gamma.

The full homogeneous system consequently has rank 3a. Its number of mixed
points is

    4+k_0+N/2=(3a+gamma)/4,

so it leaves exactly gamma residual rows.

### Preserving every gamma-cell detector with the same reserve

Fix a lower ideal I of gamma cells and apply the adaptive long-coordinate
assignment from Section 3. Let q be its number of active first indices.

If q<=gamma-1=d, the ordinary projections of its q first covectors can be
chosen freely in K and then extended to a d-plane W. Before imposing the
open conditions (8), take a special scale R and special components
R^(M i)c_i times the fixed special reserve vector, with M>=gamma. Laplace
expansion along the special residual row has distinct powers
R^(s+M i+d_cell). Each corresponding coefficient is c_i P_(s+d_cell)^(3)
times an ordinary d-column minor, and the latter polynomial is nonzero by
the local and hierarchical argument of Section 3. At least one coefficient
is nonzero, so the full determinant is nonzero. The free ordinary components
can generically be required independent. The incidence space of those
q-vectors together with a d-plane W containing them is irreducible and
dominates Gr(d,K); hence this detector open intersects the transversality
opens for W. Complete the first covectors to a basis of the gamma-dimensional
reserve line direct-sum W.

If q=gamma, downward closure and cardinality force I to be the pure first
axis: all its cells have the same last two indices. Choose one first
covector special-only and the other d covectors as a basis of W. At the
single exponent n=s, the ordinary detector K -> C^d is onto: each five-slice
block has invertible M_s, and each three-slice block has nonzero P_s. Thus a
generic W maps isomorphically to C^d. That open intersects both transverse-W
opens. The full determinant is the product of this ordinary determinant and
the nonzero special scalar (11).

These arguments include d=0: there is only the special detector, ordinary
four-slice padding, and the E elimination with W=0. Therefore (10) gives
actual full-gamma detectors for every gamma-cell ideal, without losing two
residual rows.

## 6. Fixed mixed marks, the common core, and the resulting span criterion

Fix support subspaces A0,B0,C0 of codimension rho in dimensions a,h,h. Put all
k mixed points in these subspaces. The parameter space of their actual
factors is irreducible. The detector constructions choose rho independent
reserve covectors; changing the pure first basis transports them to the
fixed annihilator of A0. The tail-slot permutations fix B0 and C0. Thus each
test supplies a nonzero augmented minor on the same restricted parameter
family. A finite intersection of the projections of these nonempty opens
contains a nonempty open of common mixed tuples. In particular final blocks
can share one mixed tuple. For nu3, the E-rank and transverse-W arguments
establish nonemptiness of each detector open before this common-open step.

For a generic such tuple, let K_core be its actual core conormal. Two different
core regimes are useful and must be distinguished.

### 6.1 Expected core dimension: the main asymptotic-tail regime

Take rho=gamma, so p=a-gamma is positive and even, and put b=h-gamma. Define

    T=max(2,ceil(2k/p)).

The already proved pair-core criterion is

    b>=2,  T<=b,  b^2-k>=T(b-1).                       (12a)

Under (12a), the exact core conormal is

    dim K_core = Z = a*h^2-k(a+2h-2).                 (12b)

For completeness, split the p-dimensional support into p/2 pairs and
distribute the k mixed points as evenly as possible, with each pair
receiving t=floor(2k/p) or ceil(2k/p) own points. The exact pair theorem,
including all other points' actual first arms, gives local conormal
2b^2-2k-2t(b-1), because (12a) prevents every positive-part truncation,
also for t=0 or 1. Summing gives pb^2-k(p+2b-2). The same inequalities give
k<=b^2 and k<=pb, so all three generic pair-product lists are independent.
The tensor-sector identity then yields (12b). The complete simultaneous
actual-factor proof is pinned in
`../sources/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md`, Section 3, with
its local formula in `../sources/EXACT_PAIR_RECTANGULAR.md`.

Consequently, combining (7) or (10) with (12a) gives full span at the critical
point count whenever m=h+2q and r=aq+k=ceil(a*m^2/(a+2m-2)). Indeed the exact
identity is gamma*q-Z=r(a+2m-2)-a*m^2>=0. The arithmetic tail in the main
continuation uses this expected-core regime.

### 6.2 Saturated core: an additional sufficient band

Alternatively, the following exact formula applies with any positive reserve
rho when

    p=a-rho, b=h-rho,  k>=b^2,  k<=p*b,               (12)

the exact core tangent dimension is

    a*b^2+2*rho*k,
    dim K_core = rho [a(h+b)-2k].                     (13)

Indeed k generic products y_t tensor z_t span B0 tensor C0, so the first
arms fill A tensor B0 tensor C0, of dimension a*b^2. Modulo that sector,
the second and third arms lie in two disjoint tensor sectors with one
unused long factor. Their pair-product spans have dimension k because
k<=p*b, and each has rho copies. These three rank opens intersect on the
same irreducible actual-factor parameter space. No independence of all
mixed first vectors is needed.

### 6.3 Simultaneous stack conclusion

For full-surplus detectors take rho=gamma and either (7), with h=s and
k=(a+gamma)/4, or (10), with h=s+1 and k=(3a+gamma)/4. The fixed-point
argument of `../sources/PREVIOUS_BOREL_AND_FERRERS_PROOF.md`, Section 1, applies without any
change: every bad gamma-plane would specialize under the connected solvable
group fixing A0,B0,C0 to a lower ideal of gamma cells in the three reserve
factors. All those ideals have been excluded here. Hence every residual
subspace admits an actual block of rank min(gamma,dim S). Blocks can be
chosen successively, sharing the mixed points, and the intrinsic cross-head
nonvanishing opens coexist with these stack minors. The resulting restricted
family has conormal dimension

    [dim K_core - gamma*q]_+.                         (14)

In particular, if (12) holds, a sufficient full-span condition at width
m=h+2q is

    q >= a(h+b)-2k.                                   (15)

For the ordinary rank-rho lemma with rho<gamma, the same fixed-point argument
proves that each block can remove min(rho,dim S); it proves the upper bound
[dim K_core-rho*q]_+ and does not assert equality with the full row capacity.

Equations (7), (10), and (15) are sufficient conditions. This note alone does
not claim coverage at m=a^2: the earlier equal-reserve obstruction still
applies there, and the degree assumption gamma<=s-3 remains in force.

## 7. Verification scope and dependencies

The new finite certificate consists only of the five-slice/two-mark exact
matrix and its uniform exponential determinant proof. The extension to all
numbers of slices, all allowed surpluses, and all lower ideals is proved by
the local-column classification, hierarchical leading coefficient, and the
two projective incidence bounds above. No finite list of ideals is used as
a substitute for that proof.

The inherited inputs are the actual radial coefficient identity, the old
five-slice/four-mark nu3 certificate, the intrinsic cross-head completion,
and the already audited Borel fixed-point reduction. The external theorem
underlying that reduction is J.S. Milne, *Algebraic Groups*, corrected 2022
edition, Corollary 17.3, printed p.353; its applicability to this parameter
family is recorded in the cited previous proof. All new determinant,
transversality, and core-sector statements are proved in this note.
