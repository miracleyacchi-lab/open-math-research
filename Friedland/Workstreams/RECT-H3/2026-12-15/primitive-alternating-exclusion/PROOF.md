# RECT-H3: primitive bounded matrix spaces and exclusion of alternating pencils (2026-12-15)

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3, https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Status M: paper-level exclusion theorem for one structural branch, NOT full H3; no Lean or upstream acceptance.

## 1. Setup and theorem

Work over C. The exact format is 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)), D=2abc+1. Full tangent rank at some complex configuration implies the finite-grid conclusion: a nonzero abc-square Jacobian minor is a polynomial of total degree at most 2abc, hence cannot vanish on the entire Cartesian grid {0,...,2abc} (iterate univariate interpolation). This observation is only a bridge; we do not establish full tangent rank here.

A hypothetical generic defect gives a nonzero trilinear annihilator T of the r marked tangent spaces. Over the open of maximal tangent rank the projectivized annihilator bundle is irreducible. Permutation symmetry of labels gives a common generic rank k of the labelled matrix slices in any chosen direction; the marked vectors span all three ambient factors since r>c.

**Theorem A (alternating exclusion).** In any of the three directions, there is no trilinear annihilator of a general r-point configuration of the following type with all marked contractions in one alternating direction of rank m-1: T(x,y,z)=<y,phi(Mx,Nz)>, up to permutation of factors, with M,N surjections to a common m-dimensional space, m>=3, phi alternating bilinear, and m<=a. This assertion concerns actual shared factors, not independent artificial equations.

**Theorem B (primitive cutoff).** Let P be the slice space in any chosen direction of a hypothetical general annihilator, k the common marked matrix rank, p=dim P. Suppose the entire P has upper rank k. After removal of common zero rows and columns, its actual two support dimensions u,v satisfy
    k>=4,   k+1<=u,v<=1+k(k-1)/2,
and the sharper three alternatives in Atkinson--Lloyd Theorem 1. In particular, all alternating-type primitive spaces, all upper-rank <=3 spaces, and the extreme-support part of the primitive classification are excluded without any finite search. The cutoff concerns actual supports, not the original ambient dimensions unless those supports are full.

**Theorem C (compressed bounded incidence).** For any such bounded branch with ambient dimensions A,B in the matrix factors, C in the slice direction, necessarily
    2kr < u(A-u)+v(B-v)+k(u+v-k)
          +(p-1)[min(u,v)+(k-1)max(u,v)]+p(C-p).
This can be used simultaneously with Theorem B and previous support/contact tests. It is a necessary, not sufficient, condition.

## 2. Alternating projected incidence

Write X,Y,Z for the actual ambient factors with dimensions A,B,C in that order (a permutation of a,b,c). Fix the common m-dimensional quotient of X and choose a basis on a Grassmann chart. There are m(A-m) parameters for its kernel. For the pair (x,z), choose N:Z->U up to scalar (mC-1 parameters). At a mark the contraction by z has rank k=m-1, so Nz is nonzero and the kernel of phi(-,Nz) in U is exactly the line Nz. Hence Mx belongs to that line. For fixed N and quotient, each marked pair costs k conditions, even if Mx=0. A dominant incidence over general pairs therefore requires
    kr <= m(A-m)+mC-1.                  (I)
For the pair (x,y), forget N, and choose phi in projective Hom(Lambda^2 U,Y*) at cost binom(m,2)B-1. The tangent condition in the Z direction implies y annihilates phi(Mx,U), because N is surjective. If Mx is nonzero, it is proportional to Nz and phi(Mx,-) has rank k, imposing k conditions on y. If Mx=0, this costs m conditions on x instead. Thus every labelled pair has codimension at least k in either stratum. Dominance requires
    kr <= m(A-m)+binom(m,2)B-1.         (II)
These counts are upper bounds on incidence dimension, not assumptions that arbitrary tangent equations are independent. The base data are general independently in both pair projections.

If the alternating pair is the two smaller ambient axes, (I) alone is contradictory by the arithmetic lemma below. Otherwise, use the axis c as the N direction. If originally the other alternating direction had all marked ranks m-1, the rank of its paired contraction may be lower only if its projected vector is zero; at a general point of the irreducible generic annihilator bundle this cannot occur at any label (label symmetry and spanning). Alternatively, if the rank-m-1 hypothesis is only made for the smaller direction for an arbitrary special T, the symmetric projected-pair dimension count still applies: at each mark the rank-m-1 vector is nonzero, and the other projected vector is either zero (cost m) or proportional to it. For the x,y projection with x the smaller alternating factor, the rank-m-1 hypothesis directly ensures the needed rank. For the x,z projection use the nonzero projected vector of the direction with the marked rank hypothesis. Thus (I),(II) remain valid after the swap, including zero projections. Combining them gives
    kr <= m(A-m)+min(mc,binom(m,2)B)-1,
where {A,B}={a,b}. The arithmetic lemma gives the opposite weak lower bound without -1.

## 3. Arithmetic lemma (universal; no numerical certificates)

For 4<=a<=b, c>=b+1, 3<=m<=a, k=m-1 and {A,B}={a,b}, set f(c)=ABc/(A+B+c-2), ell=max(A,B)+1, t=kB/2. Then
    kr >= m(A-m+min(c,t)),              (III)
where r=ceil(f(c)), and also kr>=m(a+b-m).

For m=3, t=B, it suffices to prove 2r>=3(a+b-3). The numerator of 2f(b+1)-3(a+b-3) is concave quadratic in a on [4,b]. At a=4 it is (b+1)(2b-9); at a=b it is 2x^3+8x^2+x-5 with x=b-4. Both nonnegative for b>=5. At a=b=4, r>=8 gives the result. This also proves kr>=m(a+b-m) for all m>=3, since r(1-1/m)-(a+b-m) increases with m.

For m>=4 put
    N(A,B,c,q)=kABc-m(A-m+q)(A+B+c-2).
It suffices to show N>=0 at c=ell and, if t>=ell, at c=t, using q=min(c,t). Indeed kf(c)-m(A-m+c) is concave for c<=t and kf(c)-m(A-m+t) increases for c>=t. Handle m=B=4 separately at the end.

At c=t with t>=ell, N_t=N(A,B,t,t) is a concave quadratic in A on [m,t-1]. At A=m,
    N_t(m)=m B k[(m-3)B-2m+4]/4 >=0.
At A=t-1,
    N_t(t-1)-N_t(m)=(t-1-m)Q,
    2Q=B^2 k^2-Bm(3m-1)+6m.
For B>=m>=5, this quadratic in B is increasing and at B=m equals m^2(m^2-5m+2)+6m>0. Its derivative at B=m is m(2m^2-7m+3)>0. For m=4,B>=5, 2Q=9B^2-44B+24>=29. Thus Q>=0 outside m=B=4, proving the endpoint.

At c=ell=B+1 when A<=B, t>=B+1. N(A,B,B+1,B+1) is concave in A on [m,B]. At A=m it is m(B+1)[(m-3)B-m+1]>0. At A=B, f(B+1)>B(B+1)/3 and
    kB(B+1)-3m(2B-m+1)
      =m(m+1)(m-4)+(2m^2-7m-1)x+kx^2>=0, x=B-m.
This proves both endpoints.

If A>=B and A+1<=t, N(A,B,A+1,A+1) is quadratic in A with leading coefficient kB-4m on [B,t-1]. When this is nonpositive, check the already proved endpoints B and t-1. When positive, its derivative at A=B is 2kB^2-(9m+1)B+2m^2. This increases in B>=m because its derivative there is positive. For m>=5 its value at B=m is m(2m^2-9m-1)>0. For m=4 the positive-leading-coefficient case has B>=6 and the value at B=6 is 26. Hence the polynomial is increasing from A=B, proving this endpoint.

If A>=B and A+1>t, N(A,B,A+1,t) has positive quadratic coefficient kB-2m and derivative at A=t-1 equal to 2Q+B+2m^2-m>0. Since t-1>=B for m,B>=4, this endpoint is covered by the preceding bound and the polynomial increases thereafter.

Finally if m=B=4 then t=6. At A=4 use r>=8 for c=5 and c>=6 separately; at A=5 use r>=10 for c>=6. At A>=6, ell=A+1>6 and N(A,4,A+1,6)=4(A^2-4A-6)>0. This proves (III) for all integer dimensions and every c>=b+1. No upper bound on c was needed for this arithmetic.

## 4. Primitivity and classical classification

Write the reduced slice space as P subset Hom(V,U), with actual support dimensions u,v, i.e. no common kernel and the images span U. If quotienting U by a line lowered the upper rank from k, that line would belong to the image of every rank-k matrix. Every labelled F_i has rank k, so all marked left vectors annihilate the line, impossible because they span. If restricting V to a hyperplane lowered the upper rank, every rank-k kernel would be contained in the hyperplane; the labelled right vectors then fail to span. These are exactly the two remaining primitivity conditions. Also u,v>k by the same span argument.

Apply Atkinson--Lloyd (1981), Theorem 1: the two support dimensions are either k+1 and at most k(k+1)/2 (either orientation), or at most d+1+e(e+1)/2 and e+1+d(d+1)/2 for d,e>=2,d+e=k. Atkinson (1983), Theorem B, further says that if either dimension is greater than 1+k(k-1)/2 then, after possible transposition, the primitive space is represented by the contractions of an alternating bilinear map on dimension k+1 and its space dimension is k+1. For k=2 the primitive classification is the 3-by-3 alternating space; for k=3 Theorem C gives the same alternating construction on dimension 4, with other support 4,5,6. Upper rank 1 has no nonzero primitive space.

In the alternating case p=k+1 and one matrix-factor support is k+1. The slice parameter map from the remaining ambient factor is a surjection onto P, identified with the common alternating space. Hence T is exactly of the type of Theorem A, with m=k+1<=min(a,b,c)=a: the two matrix-factor dimensions exceed k and the slice axis has dimension at least p. All marked slices have rank m-1. Exclusion follows, yielding Theorem B.

## 5. Compressed bounded-incidence estimate

Choose actual supports inside the two ambient dual spaces at cost u(A-u)+v(B-v). The first ordered basis matrix F has rank k, costing k(u+v-k). On a pivot chart normalize it to diag(I_k,0). Any G in the bounded space has blocks (H,Q;R,0) and satisfies R H^j Q=0 for all j>=0 by expanding the Schur complement of F+sG. The two off-diagonal blocks are generically both nonzero: otherwise the reduced space has a common kernel or fails to span the target. Put J=sum_j im(H^j Q), 1<=d=dim J<=k-1. Then HJ subset J, im Q subset J, R J=0. Counting J, H, Q, R gives
    d(k-d)+k^2-d(k-d)+d(v-k)+(k-d)(u-k)
    =ku+d(v-u)
    <= min(u,v)+(k-1)max(u,v)=D0.
One may select a basis with all later generators in the indicated nonempty open of P. The space of such ordered bases of each P has dimension p^2 (open in GL_p); subtract it to count P, rather than incorrectly charging a choice of basis. A surjective linear map from the C-dimensional slice factor to P has pc parameters. Projectivization saves one. Given T, each mark on the rank-k slice stratum costs at least 2k conditions in its two matrix factors (left/right kernels); any radial conditions only lower the dimension further. Dominance over configurations therefore implies
    u(A-u)+v(B-v)+k(u+v-k)+(p-1)D0+p(C-p)-1 >= 2kr.
This proves Theorem C. It allows actual support smaller than ambient; do not assume full support without proof.

## 6. Sources, dependencies, replay and ledger entry

Classical sources checked:
- Atkinson--Lloyd, Primitive spaces of matrices of bounded rank, J. Austral. Math. Soc. A 30 (1981), 473-482, Theorem 1 and definition, doi:10.1017/S144678870001795X.
- Atkinson, Primitive spaces of matrices of bounded rank II, J. Austral. Math. Soc. A 34 (1983), 306-315, Theorems B,C, doi:10.1017/S1446788700023740.
- Friedland arXiv:0805.3777 (2012 paper); Abo--Ottaviani--Peterson arXiv:math/0607191 (2009 paper), background only.

Prior fixed starting commit 402a5cfa0634d19d3fa939d119bc91af695eef16. Checked difference to main (132 commits ahead), shared ledger blob 171fd073d3d2ac4f9dc403983b374583c3b1d784, trace blob 2afa5feb2a48e3a6da54d43c4a13211ddf369252. Related existing files inspected (blob IDs): uniform-high-rank-support-cutoff/PROOF.md 0f5cb80597620a40d28b32cba51411637d11bf77, PROJECTED.md cd4a0a1b09f52ab444e27576ab0acc124255f0a9; uniform-high-rank-contact/PROOF.md 5d0a8fe4574c7d449a8cd71b9898666892559eee; uniform-gale-rank-four-exclusion/CONTAINED.md d93b151d652b9cd8928cb622e79102592bc0df8f; non-equality-routing-and-bounded-obstructions/ALL_RANKS_BAND.md 5eb14e6b53108ce7a916d8204d4374eb4acad2da, BOUNDED_SATURATION.md 0449d964ef2bcb8781a8113e2023831af7e9d526. These motivate the branch; Theorems A-C have independent proofs from the two classical classifications and explicit counts above, no dependence on unverified H2 results. Related parallel results already exclude parts of this branch: no claim of historical novelty or disjoint coverage.

Official H3 page: reduction R1 H1 proved, H2 open. Official PR #186426 merged 2026-12-11T09:43:12Z, merge 2bebd586f54a0a8c17f33664078a15ab4026038f.

Finite arithmetic regression, not used in the universal proof (Python 3):
    def r(a,b,c): return (a*b*c+a+b+c-3)//(a+b+c-2)
    def chk(A,B,c,m):
        assert (m-1)*r(A,B,c)>=m*(A-m)+min(m*c,m*(m-1)*B//2)
    n=0
    for a in range(4,101):
        for b in range(a,101):
            lo=b+1; hi=(a-1)*(b-1)-1
            if lo>hi: continue
            for m in range(3,a+1):
                for A,B in ((a,b),(b,a)):
                    t2=(m-1)*B
                    for c in sorted({lo,hi,max(lo,min(hi,t2//2)),max(lo,min(hi,(t2+1)//2))}):
                        chk(A,B,c,m); n+=1
    print(n)
    n=0; q=0
    for a in range(4,16):
        for b in range(a,31):
            for c in range(b+1,(a-1)*(b-1)):
                for m in range(3,a+1):
                    for A,B in ((a,b),(b,a)):
                        chk(A,B,c,m); n+=1
                    assert (m-1)*r(a,b,c)>=m*(a+b-m); q+=1
    print(n,q)
Observed: 1,025,362 endpoint/boundary samples; 606,942 all-c small-box oriented samples; 303,471 smaller-axis pair samples; 10 exact symbolic polynomial identities checked separately. Initial overlarge brute-force test timed out; replaced by these checks. No tensor rank experiments asserted.

Ledger M: alternating maximal-marked-rank branch fully excluded for arbitrary permitted parameters; primitive actual support cutoff and compressed incidence necessary test. C: arithmetic regression only. O: generic non-contained P, primitive non-alternating bounded spaces with k>=4, and unrestricted H3. Next: exploit primitive non-alternating classification / row-column projections with the support cutoff and contact tests; do not merely restate H3. No formal verification, independent external referee, or official submission; no changes to H2 work.
