# Independent mathematical release review

Date: 2026-12-08 JST.

Reviewed file: `PROOF.md`

Reviewed SHA256: `d5c023d38a10851676e8aa538666b4790aa5b2a0140ef6447624f227c3181c62`

Verdict: **PASS — independent paper review of the stated mathematical
theorems.** This is not Lean verification, kernel acceptance, a formal
checker result, or a proof of the original H2.

The reviewer read the complete final assembled proof, `SOURCES.md`, the
separate `AGGREGATION.md`, and the principal assertions in `audit.py`. The prior
cyclotomic rank proof was separately retrieved at immutable commit
`30845a8933dce8f0512246d144537e1009dcb519`, blob
`a3e05d7b9ba935385893c8d0f0ce41b15d9dfbe7`, and its rank argument was
independently checked. The present verdict is a mathematical review, not
a certification of operational claims about running, uploading, or
reading back all accompanying files. No finite tests were copied or
rerun as part of this review.

## Theorem 1: marked coefficient norm

The subtree invariant `norm(f_v)+1 <= K_v*T_v` is correct. At each child
`A_i=K_i*T_i >= 2` follows from a nonzero integer polynomial with a
positive actual evaluation. Unmarked internal rows use both the
nonempty child family and the multiplier bound `M>=2`. Marked internal
rows have `D*product(A_i)>=2`; marked leaves require factor 2 for `D>=2`
and factor 3 for `D=1`. Thus only pure marked leaves carry factor 3.
The stronger full-forest bound `K*T-C` for a nonempty forest follows
from multiplying the root bounds. Shared variables do not affect
submultiplicativity or multiplication by a monomial.

The sharp family `2^j*x-(2^(j+1)-1)` and its norm `3*2^j-1` are correct.
The manuscript explicitly treats this as an integer-family control,
not an arbitrarily long sequence of genuine primes.

## Theorem 2: revised rank bound

The norm in equation (6) is strictly below `beta^J`, including either
base, grouped marks, frozen factors, and an empty source forest when
the dimension is positive. Cluster separation is valid because all
actual monomial exponents are nonnegative integers. The deepest
changing-row zero propagation remains valid with shared variables.
Source-only deformations are excluded by the maximal-absolute-slope
complex-root argument after distinct exponents are combined.

The column bounds in Cramer's rule are the group sizes and the
absolute signed multiplicities. The common-scale conclusion concerns
the replaced source coordinate only, so the source's unbounded degree
does not enter that numerator. The cost still includes the binomial
count, as the manuscript explicitly states.

## Theorem 3: exact constants and elimination of cross charge

This theorem was checked separately from the general rank statement.
Selecting `r>=1` actual rows implies a nonempty forest and `K*T>=2`.
Then

    norm(P-y-1) <= K*T+1 < 2*K*T
                  <= beta^(ceil(log_beta(K*T))+1).

The last inequality holds for both beta=2 and beta=5. Consequently the
full-rank argument legitimately uses exactly

    J_full = ceil(log_beta(K*T))+1

and gives `n <= C_r*J_full`, with `C_r=(r+1)^((r+1)/2)`.

For a full source forest in actual (E), the other source correction
times its forest abundance is strictly larger than 1. Hence

    (1+beta^(-n))*F(S)<2,
    T*beta^S_r=(beta^n+1)*F(S)<2*beta^n.

This does not assume a bound on cross charge, and does not assume
`H<=n`. The integrality of `n-S_r` yields

    J_full <= n-S_r+ceil(log_beta(2*K))+1,

even if `n-S_r` is negative. Combining these inequalities gives exactly

    S_r <= (1-1/C_r)*n+ceil(log_beta(2*K))+1.

For r=2, binary `K<=9` yields additive constant 6; five-source `K=4`
yields additive constant 3. The coefficient `1-1/(3*sqrt(3))` is
approximately 0.807550. The selected five-source heights are v5,
as correctly stated. The theorem permits arbitrary choices of rows
and therefore applies to the two largest own heights when they exist.
The final manuscript correctly labels this as a weaker rederivation and
interface check, not new concentration progress. Earlier SELF_DISPERSION
and the stronger exact all-rank five-source results are explicitly
retained. The optional 3-by-3 determinant refinement considered during
review was not included and is not counted as a result of this release.

## Section 5: one-mark primitive scale

The affine representation `A*x-B`, with `1<=A<=T` and `1<=B<2*T`,
follows from frozen ancestor coefficients at least 2 and the geometric
suffix-product sum. The congruence gives
`beta^min(h,m) | B+1 <= 2*T`.

For positive integer m and odd squarefree R>=3, the cyclotomic
normalization exceeds `exp(-x/(x*x-1))>1/2`, where x=beta^m>=2.
Thus `Q>beta^(2*m)/2`. The two cases h>=m and h<m prove the stated
bound `beta^m<=2*T`. Its scope is m=n/R, not n. The R=1 exclusion,
the safe weak square bound, and both genuine small controls are
correct. The final statement explicitly includes positive integer m,
as needed for x>=2 and the divisibility argument.

## Theorem 4: every active subset, and common-scale aggregation

The final statement is stronger than the originally reviewed divisor-core
case. It allows ANY subset T of the divisors of an odd squarefree radical
R, provided 1 belongs to T. Thus the top source exponent is active. No
divisor-closure property is used. Set k=|T|>=1 and let U contain exactly
those prime divisors q of R that themselves lie in T. Since 1 is not
prime, j=|U|<=k-1. Every prime divisor missing from U contributes its
own distinct omitted divisor term 1/q to the frozen sum. Hence that sum
is at least sigma, the sum of these missing-prime reciprocals.

The following chain is valid for every r>=0:

    y0=product_(q in U)(1-1/q)
       >=(2/3)^j>=2^(-(k-1)),
    C(r+k)/C(r+1)>=2^(k-1),
    1/C(r+k)<=y0/C(r+1).

The step for C follows from `C(i+1)/C(i)>=2` for every integer i>=1;
the dimension r+k is at least 1, including r=0,k=1. Write z for the
product over missing primes. The elementary finite product inequality
`1-z<=sigma`, together with `0<y0/C(r+1)<=1`, gives

    alpha <= y0/C(r+1)-sigma
          <= y0*z/C(r+1)
           =phi(R)/(R*C(r+1)).

This also covers R=1 via empty products and an empty reciprocal sum.
The positive-part formulation is valid because the upper bound is
positive. Integer ceilings on the rank constant, or additional grouped
degree products in that rank formula, can only decrease its positive
index coefficient. The summed assertion remains stated for independent
marked rows, with their number permitted to vary between packets.

The exact degree identity `sum b*phi(d)=b*u` then proves the summed
ceiling for arbitrary active subsets and mark counts, not merely cores.
The sharp coefficient examples are actual coefficient identities;
the manuscript correctly does not claim their realizability as H2
prime forests.

The identity for `sum b*d/rad(d)` and its nonbase bound
`(n_host-b)/2` follow from
`phi(d)=(d/rad(d))*phi(rad(d))` and `phi(rad(d))>=2` for d>1.
Empty ordinary packets cannot be assigned a selected row, but omitting
them preserves these degree upper bounds. The text does not assert
that all mathematical uses of these inequalities are ineffective;
it correctly limits the obstruction to the plain scalar aggregation.

## Remaining scope

The final introductory and source-audit attribution is appropriately
limited: a forest-size-independent O(r) norm was already present in
CONCENTRATION. The current factor `2^(r-ell)*3^ell` is a precise constant
refinement with a short proof. Size independence and the concentration
principle are not counted anew. The one-mark primitive statement is a
narrow improvement of the immediately preceding common-scale formulation,
not a claimed improvement over all historical local-order bounds.

No absolute bound on a, e, X, the number of vertices or leaves, or
the source radicals follows here. Increasingly dispersed charge is
not excluded. The status M/C/O and the statement that original H2
remains open are appropriate. No archive-wide novelty determination
or independent verification of every historical theorem is claimed.
