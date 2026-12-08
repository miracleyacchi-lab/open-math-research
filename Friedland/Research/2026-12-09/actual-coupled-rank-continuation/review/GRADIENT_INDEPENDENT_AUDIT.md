# Independent audit of the uniform residual-line completion

2026-12-09 JST. Audited proof:
[gradient/PROOF.md](../gradient/PROOF.md), including its revised
Theorems 3--4. The retained exact pair-conormal theorem is a stated
dependency. No additional numerical rank test was run for this audit.

## 1. Conclusion and scope

The carrier construction, actual four-color chain, all-own-direction
span identity, scalar gradient formula, and global completion argument
are valid under the stated hypotheses. In particular Theorem 4 proves
the canonical largest-even-axis residual-one branch with t>=5 for
every positive mixed count k covered by (15).

This is a uniform symbolic result, not a deduction from the finite
examples. It leaves t=3, higher local residual dimensions, and odd-axis
triple residuals untreated. It does not prove the full Friedland
conjecture or establish novelty relative to every prior result.

An earlier draft's arithmetic discussion used p<=L without explicitly
listing the critical-rank assumption. That omission was reported with
a counterexample; the final Theorem 4 now explicitly assumes
r=ceil(abc/D). Its shorter s>=5 argument no longer uses that earlier
arithmetic lemma. The t=3 discussion was also strengthened to bound
the kernel-vector span itself, using the diagonal stabilizer.

## 2. Fixed carrier and the actual chain

Let m=a-t, n=b-t and s=m+n. The parity equation forces t and s odd,
with t>=3 and s>=3. In the carrier before external evaluations, the
cell count is

\[
D_{\rm car}=(t+1)s+2mn.
\]

There are (t-1)s scalar strip cells in fixed directions, s unrestricted
last-own cells, and mn unrestricted core cells. Since t-1 is even,
the literal coordinate and two-color probes remove two dimensions at
each step, including the designated core probe. The identity
D_car-2E=s+1 proves the generic carrier dimension with the matching
number-of-equations lower bound. The cross conditions have rank
2(t-1) inside K', whose generic dimension is L+1.

For t=2q+1>=5, after the core probes, each of the s groups has an
unrestricted covector U_l and 2q colored scalar cells. Each active
pair uses U_l+w_i a_il+w_j a_jl=0, and each inactive pair omits U_l.
Because the two w directions are independent, the q pair equations
leave exactly the two coordinates of U_l in that group.

The alternating triple patterns agree at their shared endpoints:
the right active pair (2,4) in one triple is the next left active
pair, followed in turn by (1,3). A cross probe with marked indices
i,k and exactly the unmarked coordinates of the triple gives the
two scalar edge relations stated in the proof. The other products
are either marked-square zeroes or killed core cells. This remains
true for every mixture of row groups and column groups; the actual
rank-one probe includes no unintended strip group.

For an active pair (i,j), after U_l=w_lambda u_l, direct solution is

\[
a_{il}=\frac{\lambda_j-\lambda}{\lambda_i-\lambda_j}u_l.
\]

The two edge equations on a triple therefore give nonzero constant
multiples of the same successive ratio
(lambda_j-lambda)/(lambda_h-lambda). The edge sequence consists
of two copies of R1, two copies of R2, and repeats. Their two poles
are distinct from both numerator zeroes. For the largest-index term
in any alleged linear relation among u_1,...,u_s, the final edge
has raised one pole order beyond every earlier term. That term
cannot cancel. Hence the s rational functions are independent.

Multiplying by their common denominator of degree s-1 gives a basis
of the polynomials of degree at most s-1. The components of U_l add
their lambda multiples and therefore span all polynomials of degree
at most s. Equivalently the kernel-vector coefficients have rank
s+1 and span the entire carrier.

There are exactly

\[
mn+qs+(s-1)/2=mn+(ts-1)/2=E
\]

external probes. The chain has s-1 independent edge conditions on
the s scalar u_l at a generic moving direction, so its actual
conormal is a line. The 2(t-1) cross cells omitted from the carrier
do not appear in these probes and remain free in K'. Thus the
same tuple verifies all required local rank opens. Clearing pivot
denominators gives a nonzero coefficient-rank minor on the actual
parameter space, as required for generic transfer.

## 3. Why all own directions span the full allowed conormal system

The scalar space V annihilates the own t-by-t square and every
external radial pair. The unconditioned square-zero space has
dimension ab-t^2. Ordinary evaluation at E general rank-one pairs
has rank E, giving

\[
N=\dim V=ab-t^2-E=(ts+1)/2,
\qquad \mathcal H=P^*\otimes V,
\qquad \dim\mathcal H=ts+1.
\]

This use of ordinary scalar interpolation is justified: evaluations
at all rank-one pairs span the dual of any space of bilinear forms,
since a form vanishing at every such pair is zero. Thus some tuple
has maximal evaluation rank, and the corresponding minor is a
nonzero polynomial. Finitely many such conditions hold on a common
nonempty open.

On H, the own long-arm map B has ts rows and a one-dimensional
kernel by the retained pair theorem. It is therefore onto. Relaxing
only own label j, while retaining the full marked-square conditions,
gives exactly B^{-1}(the j-th coordinate summand). These are the
same carriers as in the chain theorem, and their sum is H.

Each carrier is spanned by actual one-direction kernel lines.
The finitely many carrier-rank opens, the B-rank open, and the
scalar dimension open intersect in the same actual parameter
space. Therefore the span of all actual kernels obtainable by
varying the own first directions is H. Conversely every such kernel
at distinct directions lies in H, so this is equality, not just an
inclusion.

The fixed-long-factor quantifier is correct. Expanding a nonzero
minor polynomial in the first-direction variables leaves a nonzero
coefficient polynomial in the long factors. On its nonvanishing
open the first-direction condition remains nonempty. Thus the long
pairs can be fixed before choosing the different own directions.

## 4. The scalar gradient has the claimed generic rank

Normalize the t own pairs and one external pair to coordinates.
Let Q denote the square-zero scalar space, of dimension ab-t^2.
At the external point, its value and first-derivative functionals
are the L+1 independent cells in the shared row and column.

After imposing only its value, the space has dimension ab-t^2-1.
After killing its entire row and column, the space has dimension
(a-1)(b-1)-t^2. Impose the same remaining E-1 external evaluations
on both spaces. The two maximal-rank minor opens meet; the
surviving dimensions are respectively N and [N-L]_+. Consequently

\[
\operatorname{rank}(V\longrightarrow W_j)
=N-[N-L]_+=\min(N,L).
\]

No freely generic jet or quotient matrix was substituted in this
argument. Both spaces are actual scalar bilinear-form spaces and
the same actual external rank-one pairs impose their conditions.
The assertion can hold simultaneously at all mixed labels by a
finite intersection of opens.

## 5. The global construction for arbitrary k

In Theorem 4 the residual identity gives

\[
2ab=t(L+2p)+2k+1,
\qquad rD-abc=kL-p\ge0.
\]

The nonnegativity uses the now explicit critical-rank assumption.
If s=3, ordering gives a=t+1 and b=t+2, and the first identity gives
p=5/2+(3-2k)/(2t)<3. This contradicts 2p=c>=b>=7. Since s is
odd, s>=5. Hence

\[
N-L=\frac{(t-2)s-4t+5}{2}\ge\frac{t-5}{2}\ge0.
\]

Every scalar mixed gradient is thus onto its receiver W_j.

For one plane block, varying all its own directions spans H. Mixed
first components are independent across receivers. Keeping one
kernel generator fixed and taking differences of two component
choices isolates a single receiver. Therefore the linear span of
actual attainable source columns is exactly the full direct sum
of all k receivers, of dimension kL>=p. This assertion is about
the span of actual columns; it does not claim that every vector is
individually attained by one choice.

For every plane block these rank conditions can hold at the same
fixed tuple of long pairs. Each local parameter projection is
surjective and the actual global parameter product is irreducible.
Choose p independent representatives from the column spans. Each
is a finite linear combination of actual columns, and multilinear
expansion of a nonzero p-minor leaves a nonzero term of actual
columns. The selected own directions and mixed first components
are separate parameters for different plane blocks, so this term
is simultaneously realizable with the common long pairs unchanged.

The rank condition is open, so factors and plane components may
also be chosen nonzero. The mixed map is injective on the direct
sum of the p residual lines, giving an onto original Jacobian.
The usual parameter-dimension lower bound and the prescribed
critical count then give the asserted generic-rank equality.

This completes the audit of the uniform branch theorem. The
remaining cases require additional arguments and are not covered
by the independent-span expansion.
