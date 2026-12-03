# Erdős 1052 — signed forest expansion and gaps in exponent supports

2026-12-01 JST. **M** paper proof, **C** exact finite regressions, **P** uncompiled Lean arithmetic candidates; **O** original H2 remains open. Target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` unchanged. Starting ledger blob `53efd860eb2666ed1eddfd48eadcd3ab4c6f7c3b`, index `d40459d81b6a3cb3669151f00d97f374b2b3797e`. The integrated exact target `b4cacd7f1dd8fc29de375938c713eb77fdb3a623` and verification `ee24362a12ed5cbbbe79c43cde056f109b5d0f9b` at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40, and merged parent PR #42923, were retrieved. Ledger §19 records corrected R2 branch publication but no official PR or CI acceptance. The 22-module/72-declaration integration and later 66/293 records are inherited, not new. The new step below differs from the previous signed cut (which sorts local valuations) and the existing S-unit triangular intercept finiteness arguments: it sorts sums of valuations on ancestor-closed subsets of one source forest. Existing whole-source and one-leaf estimates are not counted again.

## 1. General gap theorem (M)

Let a finite rooted forest have integer vertex multipliers M_p=b^(u_p)c^(v_p), where b,c are integers >=2 and u_p,v_p are nonnegative integers. Set f_p=M_p prod_children f_q-1 recursively, R=prod_roots f_p. Assume integer C>=2 and b^m divides C R-1 for some integer m>=1. This includes the exact equality C R-1=b^m. An ancestor-closed subset A contains every ancestor of each of its vertices (empty is allowed). Define u(A)=sum_A u_p, v(A)=sum_A v_p. Expanding the recurrence gives

    R = sum_{A ancestor-closed} sigma_A b^u(A) c^v(A), sigma_A in {-1,+1}.

Proof: either exclude a root, contributing -1 and selecting no descendants, or include it, contributing M_p times an independent product of the child expansions. Different roots multiply independently. The sign is (-1)^k where k counts excluded roots and excluded children of included vertices. This formula retains individual monomials even if coefficients at equal exponents cancel.

Put D={u(A): A ancestor-closed}, U=sum_all u_p=max D, and

    B0 = C sum_A c^v(A) + 1,
    K = floor(log_b B0).

For any s in D with s<m, take t=min(m,next larger member of D), with t=m if none. The truncated integer

    Z_s=C sum_{u(A)<=s} sigma_A b^u(A)c^v(A)-1

is nonzero because it is -1 modulo C. The omitted terms are divisible by b^t, as is C R-1; hence b^t divides Z_s. Also |Z_s|<=b^s B0. Consequently t-s<=K. In particular, summing consecutive gaps from 0 gives

    m <= K * |D intersect [0,m)|.                       (G1)

If U<m, summing only through U gives

    U <= K*(|D|-1).                                     (G2)

The assumptions C>=2 and m>=1 are essential for this proof. In particular C=1 may produce a zero partial sum, so the whole binary source with no factor of 5 is NOT covered by this method.

## 2. Compressed positive-valuation forest (M)

Remove vertices with u_p=0 and connect each retained vertex to its nearest retained strict ancestor, if any; otherwise make it a root. Denote the new forest by F+. Let J be its vertex count, lambda its leaf count, I the number of its ancestor-closed subsets. Intersecting any original ideal with F+ gives such an ideal; every ideal of F+ extends by taking its original ancestors. Therefore D is exactly the set of sums over ideals of F+, so |D|<=I. For a rooted tree T, I(T)=1+prod_child I(child); for a forest, multiply the root-tree counts. I<=2^J. Every leaf of F+ has a descendant leaf in the original forest; different such leaves have disjoint descendant trees, so lambda<=L, the original leaf count.

Choose one child of each nonleaf in F+. The selected edges decompose all vertices into disjoint root-to-leaf-directed path segments, exactly lambda paths, ending at the leaves. Let j_i be their positive lengths, sum j_i=J. Every ideal intersects each path in an initial segment; hence

    |D| <= I <= prod_i(j_i+1) <= (1+J/lambda)^lambda    (lambda>=1). (G3)

If J=0, lambda=0, D={0}, I=1. For lambda<=L0 one may pad the path list by zero-length paths and obtain I<=(1+J/L0)^L0, without requiring lambda fixed. These bounds can be strict because the segment choices are not all compatible with cross-path ancestry. All statements hold with zero-valued u at arbitrary depths.

## 3. Application to the entire five source (M)

Assume positive a,e and a finite set P of distinct primes other than 2,5 satisfying the actual balance

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.

Use the previously verified complete disjoint source forests D2,D5. Write h_p=v2(p+1)>=1, t_p=v5(p+1)>=0. Then

    X=v5(2^a+1)+sum_D2 t_p,
    Y=sum_D5 h_p,
    2^Y<5^X<2^(Y+1),
    sum_D5 t_p=e-X, sum_D2 h_p=a-Y.

The root product R5 of D5 is (5^e+1)/2, since v2(5^e+1)=1, v5=0. Take b=5,c=2,C=2,m=e,u=t,v=h. Thus U=e-X<e since X>0. Sum of absolute weights over ideals is at most sum over all subsets =prod(1+2^h)<=3^Y (use 1+2^h<=3^h for h>=1). Define K5=floor(log5(2*3^Y+1))<=Y. Let I5+ be the positive-t ideal count. Equations (G2)-(G3) yield

    e <= X+K5*(I5+-1)
      <= X+K5*(prod_i(j_i+1)-1)
      <= X+K5*((1+J/lambda)^lambda-1),                   (F)

where lambda>=1; if J=0, e=X. J<=Y, and Y<3X. For fixed original L5<=L0 with L0>=1, padding paths gives

    e <= X+Y*((1+Y/L0)^L0-1) = O_L0(X^(L0+1)).

Thus bounded L5 forces X=Omega_L0(e^(1/(L0+1))) as e grows. This is a polynomial bound rather than the previous general exponential in J. The prior one-leaf result was quadratic for a fixed base quotient; do not claim novelty for that special case. No uniform bound on L5 or X is proved.

## 4. Application to binary source and odd-quotient packets (M)

Let w=v5(2^a+1), N=|D2|, L2 its leaf count, I2 its ancestor-closed subset count. If w>=1, set b=2,c=5,C=5^w,m=a,u=h,v=t. The root equation is C R2-1=2^a and U=a-Y<a. Since sum_A 5^t(A)<=I2 5^(X-w), we have B0<=5^X(I2+1). Therefore

    a <= Y+[3X+floor(log2(I2+1))]*(I2-1).                (B)

For N>0, I2<=(1+N/L2)^L2, and for fixed L2<=L0 use I2<=(1+N/L0)^L0. If X and L2 are bounded, then a=O_{X0,L0}((N+1)^L0 log(N+2)); along a->infty, N=Omega_{X0,L0}((a/log a)^(1/L0)). Here N<=a from exact balance. For empty D2, (B) reduces to a<=Y (actually a=Y). This strengthens a mere logarithmic growth floor when leaf count and transfer are bounded, but does not replace the general N-only Matveev bound or prove bounded N. The hypothesis w>=1 includes odd e by the established parity result a=2 mod4. Do NOT use (B) on w=0.

There is also a quotient version which avoids w>=1. For b=2 or 5, B>=1, q>=3 odd (not necessarily prime), and E=Bq, suppose b^E+1 is the corresponding source or a source divisor obtained by an odd quotient of the source exponent. Then

    Q=(b^E+1)/(b^B+1)

is an odd integer dividing the source; it is >1. Unique ordinary supply makes the complete descendant forest of Q well defined and disjoint from the complementary source factors. Let H=sum h, W=v5(Q)+sum t, N=vertex count, I the ideal count of that forest. In the binary case, C=(2^B+1)5^v5(Q)>=3, Q=5^v5(Q)R. The exact identity C R-1=2^E and (G1) give, without needing U<E,

    B q <= [B+1+3W+floor(log2(I+1))]*I.                 (BQ)

Here B0<=2^(B+1+3W)(I+1). In particular for a=Bq with fixed B and bounded X,L2, the quotient forest also has N=Omega((a/log a)^(1/L0)) as a grows, even when w=0. Taking B=2^v2(a) works when q>1; this does not cover the pure power-of-two a branch, or give a uniform bound for variable B.

For the five-source quotient, Q is coprime to 5 and odd, so Q=R, H>=1. Set C=5^B+1, b=5,c=2,u=t,v=h. B0<=(5^B+1)3^H+1<5^(B+H): the strict inequality at H=1 is 3*5^B+4<5*5^B, and multiplication by 3 preserves it at successive H. Thus K<=B+H-1, and (G1) gives

    B q <= (B+H-1)*I+,                                  (FQ)

where I+ counts ideals after contraction of t=0 vertices. No restriction on how many leaves the quotient has, or on whether W<E. This extends the earlier one-leaf approach, although it need not give the sharpest one-leaf constants. If the quotient has at most L0 leaves and B>=q, then

    H >= L0*((q/2)^(1/L0)-1).

Indeed if H<=B, q<2I+<=2(1+H/L0)^L0; if H>B>=q the same lower bound follows from Bernoulli (1+H/L0)^L0>=1+H. For e divisible by b0*q^m with b0 the dyadic part, q an odd prime and m>=2, the disjoint quotients with B=b0*q^(j-1), j=2..m, are all in this scope. If L5<=L0, they force Y >= (m-1)*L0*((q/2)^(1/L0)-1). This is a necessary lower bound on transfer, not an exclusion of all large prime factors.

## 5. Executed exact regressions (C)

Run `python audit.py > verification.json`. Two runs gave byte-identical JSON. The standard-library audit compares complete enumeration of ancestor-closed subsets and their boundary signs with independent recursive sparse polynomial multiplication and direct bottom-up evaluation. It verifies compressed ideal counts by enumerating distinct projections and by the tree-count recurrence. Synthetic labels need not be primes or actual balance solutions. It checks the exact divisibility and nonzero partial sum at every tested gap, including forced high precision obtained by choosing C by a modular inverse; the latter are arithmetic tests of the divisibility-only lemma, not source constructions.

- 3,000 synthetic forest/base trials, 112,678 enumerated ideals, 2,875 additional forced-precision trials, 18,478 gap checks in all.
- 2,121 synthetic trials had a strict improvement I<2^J.
- Actual balance controls (a,e)=(2,1),(6,1),(18,4), two source tests each; all are outside original H2's e>=41.
- 42 bounded odd-quotient factorization trials by exact trial division, 12 with unique ordinary supply. The 12 are source-only controls, not claimed globally feasible. Includes q composite. No unverified probabilistic primality assumption.

`verification.json` contains full controls and the status FOREST_EXPANSION_GAP_EXACT_CONTROLS_ACCEPTED. The finite tests do not prove the general theorem. The accompanying Lean file contains elementary arithmetic candidates only. `command -v lean` and `command -v lake` return no path in this container. No new kernel acceptance or axiom audit; no count increment. No official submission, lease, beat, note or change of target.

## 6. Limits and next question (O)

The original absolute a-bound, general L2/L5 bound, uniform X bound, and both R2 children remain open. These estimates are conditional growth restrictions, not a finite search or proof of H2. They do not rule out growing X, growing leaves or a long sequence of unary vertices. Next investigate whether complete cyclotomic supply imposes a stronger bound on the attainable exponent support D (rather than the number of all ideals), and exploit (BQ)/(FQ) in conjunction with the earlier two-source exact transfer estimates. The latest shared ledger was read before work; priority of every related unpublished proof cannot be certified, so no claim of historical novelty beyond the retrieved records and local reports.
