# Odd output interpolation via virtual scalar slots

In the notation and normalization of [EVEN_EXACT_RANK](../exact-rational-conormal-interpolation/EVEN_EXACT_RANK.md), take **odd h>=13, h+2<=K<=2h-3, A,d>=K**. For every T>=0, K generic full tangents and T extra output arms in A x d x h have exact codimension

    max(0, hAd - K(A+d+h-2) - hT).

No ambient threshold beyond independent marks. We prove the core assertion required by the strips and joint-rounding argument in EVEN_EXACT_RANK: on the K marked square, floor(dimension/h) evaluations give full row rank and the remaining (<h)-dimensional conormal embeds under one generic ordinary evaluation. That argument uses only full spark and works identically for odd h.

## Parameters

Put D=K-h. Split the labels into sizes u=floor(K/2), v=K-u. If 2uv=1 mod h, decrease u by one and increase v by one. The exception requires D>=4, since initially 4uv=K²-(K mod 2), and D²-(K mod 2) is not 2 mod h for D=2,3. The change subtracts 2 or 4 from 2uv, avoiding residue 1. Put

    X=uv,  Y=K(K-1)-2X,  b=ceil(2X/h),  r=bh-2X.

Thus 0<=r<=h-2. Also 2u>=h+1, so v<b; and b<=K-2 since K(2h-K)>=4h by the endpoint bounds. We peel the two opposite cross rectangles separately, using X-b genuine evaluations on each.

## One fractional rectangle becomes a scalar slot

Choose h-r labels J meeting both parts. We design a scalar kernel of dimension b on the rectangle such that its H-valued conormal is precisely one scalar array times the common kernel of the lambda_i for i in J. The designated scalar array is nonzero. The construction need only be tested at an abstract kernel, because the projected-products lemma of EVEN_EXACT_RANK applies (b<=K-2) and the ultimate assertion is an open joint rank condition.

Write B=B' plus a line e, dim B=b. The degree d_i is the other part size. Set u_i=b-d_i>0. Choose generic subspaces U_i' of B' of dimensions u_i for i in J and u_i-1 otherwise. Set U_i=U_i' on J and U_i=U_i' plus the line e otherwise. For each cell ij take a generic covector w_ij killing U_i+U_j. At each vertex i the incident covectors span the annihilator of U_i. Indeed their restrictions to B' lie in the annihilators of U_i'+U_j', of dimension >=K-b-1>=1. Conditional on U_i', these spaces for different j are independent generic subspaces of the annihilator of U_i' in (B')*. Their generic vectors therefore span it (dimension d_i off J, d_i-1 on J). On J, reserve one edge to a neighbor in J for the additional independent e-coordinate, possible since the other d_i-1 vectors already span on B'. These finitely many opens coexist. The w_ij jointly span B* since U_i and U_j at two adjacent tagged vertices intersect trivially by u_i+u_j=2b-K<b.

Take the scalar kernel to be the image of B under these covectors. An element of B tensor H must have its contractions v_i by lambda_i in U_i. The only further condition on these contractions is sum C_i tensor v_i=0, where the columns C_i of the D-by-K relation matrix of the lambda_i are full spark by complementary minors. On B' the sum of the dimensions of U_i' is Kb-2X-(D+r)=D(b-1). Thus the relation map is invertible generically: assign each vertex its prescribed number of consecutive cyclic coordinates among b-1 slots, continuing from vertex to vertex. Each slot gets exactly D distinct labels, giving invertibility. On e the conditions say exactly that the output is annihilated by J. This proves the slot assertion.

## Final projected kernel

There are Y directed off-diagonal cells within the two parts, and m=2 scalar slots if r>0, else m=0. Each slot has h-r prescribed lambda constraints. Write

    Q=2Y+m(h-r),   B0=ceil(Q/h),   R=h B0-Q.

Use Y+m-B0 evaluations. On these scalar coordinates products span the entire dual, since the two slot arrays have disjoint cross supports and are nonzero. Their differential has rank at least 2K-2 from the two diagonal off-diagonal graphs alone. Thus the projected-products lemma applies for B0<=2K-3, including for these non-coordinate slots. Indeed 2Y=K²-2K+(v-u)²<=K²-2K+9, and K(2h-K+2)>=5h+9 by endpoints. Also B0>=K+2, and >=K+3 if D>=4: use 2Y>=K(K-2) for D>=3; for D=2, r=(h-3)/2 and Q=h(K+1)+4. In particular B0>=2(v-1)+m.

We prove the kernel dimension is R for a generic scalar B0-plane W. Vary the lambda_i generically too. Stratify nonzero H-valued solutions up to scale by the span P of their values, of dimension p; let q=h-p. Exactly z<=q lambda labels vanish on P. Containment of the p-dimensional scalar slice span in W costs p(Y+m-B0) parameters, or is impossible. For p=1 all scalar support is forced away from every nonzero label, independently of P. At least D+1>=3 labels survive. Thus at least 3(2u-4) directed cells vanish (count three degrees and subtract at most six). This is >=B0 by B0<=2K-3 and u>=(K-3)/2 for K>=18; for (h,K)=(13,15),(13,16),(13,17),(15,17) direct substitution gives the same inequality. A generic W misses each such fixed coordinate subspace.

For p>=2 put t=q-z. Choosing P costs pq parameters and the zero labels impose pz conditions. In each part separately group nonzero restrictions proportional on P into classes of sizes g. Each g<=t+1 by full spark (adjoin the z zero labels; their combined span has dimension <=q+1<h). A class costs (p-1)(g-1) conditions on lambda for fixed P and loses g(g-1) directed cell constraints. Zero labels lose at most 2(v-1)z conditions, and each slot loses at most q by independence of its labels. Thus the projective incidence dimension relative to the ambient lambda,W parameters is at most

    R-1 - q B0 + 2(v-1)z + m q + pt + S,
    S=sum (g-1)(g-p+1).

Indeed there are p(Y+m) entries on P before subtracting the remaining constraints, the scalar span cost and projective scaling. If p>t+2 then S<=0. Otherwise for each class the positive contribution per label is at most t(1-(p-1)/(t+1)), since g<=t+1. Thus S<=t(K-z-p+1) using K-z>=t+1. This gives the bound R-1 whenever B0>=K+1+m or z>=1 (using B0>=K+m), or S<=0.

It remains to sharpen S<=t(K-p) when z=0, D=2 or 3, B0=K+2 and m=2. If t>=v, the class size bound g<=v gives S<=K max(0,v-p)<=t(K-p). If t<v, then p=h-t>=(h-3)/2 and (p-1)(p+D-1)>=t+1 for h>=13. Hence K(p-1)/(t+1)>=p, giving the sharpened estimate from the preceding per-label bound. This completes the incidence argument. Finitely many strata and generic fiber dimension imply kernel dimension <=R; equality follows by counting.

A generic one-dimension-smaller scalar plane gives zero residual: the same incidence bounds decrease by p, and for small p this alone need not suffice when R>p. Instead for p>=2 use the unrounded parameter Q/h in the preceding estimates: the relative bound is
    -1 + p(B0-1-Q/h) - q Q/h + 2(v-1)z + m q + pt + S.
For D>=4 we have Q/h>K+2, and for D=2,3 we have Q/h>K+1. In the following paragraph we justify the necessary sharper estimates independently.

In fact we may use Q/h throughout in place of B0 in the terms multiplied by q. First Q/h>=2(v-1)+m: for D=2,3 the right side is <=K+1; for D>=5 use Q/h>=K(K-2)/h>K+3. At D=4 the only unbalanced exception is h=13, when (2Y)/h=K+43/13>K+3. The estimates for D>=5 are therefore unchanged.

For D=4 we need S<=t(K-p), already proved when z>=1. When z=0 the previous t>=v argument works, and for t<v one has p>=4, (p-1)(p+D-1)>=t+1 since v<=(h+7)/2 and p>=h-v+1. For D=2 or 3 we suffice with S<=t(K-p-1). For z>=2 this follows from the original estimate. For z<=1 and t>=v+1 use S<=K max(0,v-p)<=t(K-p-1). For z<=1 and t<=v we have p>=h-v-1>=(h-5)/2. If z=0, p>=(h-3)/2 and (p-1)(p+D-1)>=2(t+1); if z=1 then (p-1)(p+D-1)>=t+1. Both follow immediately from h>=13 and t<=v<=(h+3)/2. Since K-z=t+p+D, either inequality yields the required per-label bound. When t=0 or S<=0 the claims are immediate. Thus the displayed bound for the smaller plane is strictly negative. This proves injectivity at the ceiling. As the projected-products lemma applies to either count, both the floor and the next evaluation work on intersecting generic opens.

The total number of core evaluations used is 2(X-b)+Y+m-B0; its remaining dimension is R<h by the formulas. The slot calculation was performed at special initial kernels only to prove the final two open rank conditions. For fixed generic lambdas and later evaluations satisfying those conditions they persist on an open in the two initial scalar kernels; the projected-products lemma realizes that open by genuine cross evaluations. This completes the core proof. The strip and joint-rounding construction and the H3 block gluing of EVEN_EXACT_RANK now apply verbatim (with odd widths in the stated range). This is a partial paper result, not arbitrary global H3, and not Lean verification.
