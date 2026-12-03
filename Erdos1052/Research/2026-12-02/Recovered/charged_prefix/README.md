# Charged-prefix bound and two-ray rational-limit obstruction (2026-12-02)

Status M (paper proof), C (executed arithmetic), P (uncompiled arithmetic candidate), O (open). Original H2 unchanged. Starting index blob 8981763f00646a8d0f063b1a77acaee6914574c2, ledger blob 9fed01fa785c8e030f72ac0f86789bca13c47ea7; pinned parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and exact target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 fetched. Prior discrete_transfer_prefix report 6726b18b774e28d05c9b7ca95770c9b64de0f6fe and rational_ray 6e218a4ec214a26da2767bd352637e591aed6e03 checked. No prior counts added. Original H2, official R2 children unresolved.

## M1: upper bound for e controlled by five-charged vertices

Assume positive exact H2 balance, complete unique ordinary-prime supply forests D2,D5. X=v5(2^a+1)+sum_D2 t>=1, Y=sum_D5 h=floor(log2(5^X)), e=X+sum_D5 t, h_p=v2(p+1)>=1, t_p=v5(p+1). The five source has root product (5^e+1)/2, so F5=prod_D5(1+1/p)=T/(1+5^-e), T=2^(Y+1)/5^X. Use a descendant-closed prefix of D5 formed by increasing labels. Write H=sum_prefix h, W=sum_prefix t, R=product of its unparented vertices, F=2^H5^W/R. This identity holds by unique supply and exact telescoping. Put z=X+W and r=Y-H. All prefixes have F<=F5<T, and

T/F-1 = (2^(Y+1-H)R-5^z)/5^z >= 5^-z,

because the numerator is a positive integer. If there remains any positive t, e>=z+1, and therefore

F5/F-1 >= (5^-z-5^-e)/(1+5^-e) >= (2/3)5^-z.

Let p be the next ordinary prime label. At most r vertices remain since each h>=1. Thus F5/F <= (1+1/p)^r. If p>r, the binomial coefficients are <=r^j and the geometric series bounds this by p/(p-r). Consequently p<=r(1+(3/2)5^z); this is also true if p<=r. Since r,z>=1, p+1<=2r5^z. From 2^h5^t | p+1 with h>=1, 5^t<=r5^z, hence t<=z+floor(log_5 r). This holds for every vertex with t>0 since e>=z+1 then. Vertices with t=0 do not change z. If m=number of positive-t vertices, at its i-th charged vertex r<=Y-i+1. Iterate z_new<=2z+floor(log_5 r):

e <= 2^m X + sum_(i=1)^m 2^(m-i) floor(log_5(Y-i+1))
  <= 2^m X + (2^m-1)floor(log_5 Y).

In particular m<=Y, 2^Y<=5^X and Y<3X imply e<=5^X(X+floor(log_5(3X))). This holds for arbitrary X, both parities, no fixed number of roots or leaves or upper label hypothesis. For e/X->infinity, m->infinity, since log_5(3X)/X->0 when X->infinity, while bounded X already gives bounded e. For fixed X the displayed cap is elementary and sharper in growth than the prior cubing recurrence in discrete_transfer_prefix; that earlier fixed-X finiteness is not new. One may start with the independent known base forest b=1,2,4 (h0,t0)=(2,0),(4,0),(6,1); replacing X by X+t0, Y by Y-h0, m by residual positive-t count gives the same recurrence. If Y=h0, residual m=0 and e=X+t0 directly. No claim that m or X is uniformly bounded. No cap on a follows from this alone.

## M2: explicit limitation of the multiple-ray argument

The previous rational_ray result proves irrationality of the limiting product of a *single* infinite pure unary prime path. It is not enough to combine that fact for several paths. Here is an exact countermodel for the weaker odd-integer affine-path model, even with no shared labels. Let X=20,Y=46, T=5^20/2^46, C=256/T, S=sqrt(2)/2, U=31-C/(7-S). Rational bounds 707/1000<S<708/1000 imply 0<U<1. Both S,U irrational. Let B_i and C_i be increasing positions of ones in their ordinary binary expansions. With initial labels p_0=7 and q_0=31 define p_i=2^(B_i-B_(i-1))p_(i-1)-1, q_i=2^(C_i-C_(i-1))q_(i-1)-1, B_0=C_0=0. All labels positive odd and strictly increasing. Normalized labels lie in (6,7] and (30,31], respectively; equality between paths would require a power of two scaling of these intervals, impossible since 4*7<30 and 8*6>31. Telescoping products including initial labels have limits 8/(7-S) and 32/(31-U), both irrational. Their product is exactly 256/C=T. Both paths contain composite labels (7,13,51,... and 31,61,121,...). They are NOT prime forests; no actual source equalities or transfer allocation are imposed. This is not a counterexample to H2 or to the earlier prime single-ray theorem. It proves only that the combination of irrationality, strict affine growth and disjoint odd labels cannot by itself rule out a rational product of several limits. Need use primality and exact two-source equations in the multi-ray problem.

## C/P/O: verification and remaining branches

python audit.py: 2100 target-gap checks, 960 exact tail checks, 10208 integer cost checks, 1540 charged recurrence checks, three actual small five-source controls (e=1,2,4, all outside H2). python multiray.py: exact interval checks, 192 binary digits each, 103 and 110 labels including initial labels, disjointness and composites verified. These finite computations are regressions of the universal paper arguments. No Lean/lake in runtime, candidate uncompiled, zero new kernel-accepted declarations or axiom audits. No assignment, lease, beat/note or official submission change.

Bounded X: e bounded (explicit improvement); a may still diverge, including multiple incomparable high paths or infinitely many leaves. The countermodel explains why multiplying irrational single-ray limits cannot close this branch without new prime information. Unbounded X: e<=5^X(X+floor(log_5(3X))) excludes only a relative growth regime; a can still diverge with e comparable to X, and no uniform control of X or m5. Original H2 remains O. These are not claimed as an increase in complete-proof progress. Next: exploit exact source product/primality to eliminate the multi-path and unbounded-X residuals, rather than simply raising X lower bounds.
