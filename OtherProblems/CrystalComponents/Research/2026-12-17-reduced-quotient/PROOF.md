# Crystal components: effective bounds in the reduced quotient numerator (2026-12-17 JST)

Status: partial mathematical proofs; no complete solution, Lean/checker run, or submission. Previous packet: ../2026-12-17-real-monodromy/PROOF.md, main snapshot 8ff6ce4bc4ebe7dc5de78b9fb8d4b963fc526f2a. Original conjecture: Abrate et al., The Biharmonic Mean, https://arxiv.org/abs/1601.03081. Exact targets: https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R3.H3 and https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H2. The upstream R1.H1 proof was inspected again (https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.1601.03081.crystals_components_unique.R1.H1.lean); its integral multiplier argument uses coprimality of smaller components and cannot simply be transplanted to a rational multiplier. No independent refresh of all official statuses, priority claim or exhaustive literature deduplication.

## A. Setup and a general necessary inequality

Use t_0=0,t_1=1,t_(i+1)=(x-2)t_i-t_(i-1)+1 and P_i(x)=2x*t_i(x)*(2t_i(x)-1)-1. The original Vieta classification gives all odd crystals as these values for x>=4, i>=2, plus 35, which has only one nontrivial factorization. Both index and parameter monotonicity follow from the difference recurrence t_(i+1)-t_i=(x-4)t_i+(t_i-t_(i-1))+1. Thus a collision has p>q>=4 and j>i>=2. Put k=2t_i(p)-1, l=2t_j(q)-1. The equality N=n+1=p*k*(k+1)=q*l*(l+1) implies l>k. These positive odd integers equal (n+1)/(a+b) and (n+1)/(c+d) respectively for the corresponding sorted crystal pairs. Let D=gcd(k,l), u=k/D, v=l/D. All are positive odd integers, v>u, gcd(u,v)=1. Set C=q*v^2-p*u^2. This is the same integer C used in the previous cross-ratio identity, but here its positivity and smallness are used to obtain effective bounds in u, without any restriction on p,q,i,j or factor blocks.

**Lemma A1.** 0<C<p*u^2/k<=5*u^2/7. Indeed p*u*(D*u+1)=q*v*(D*v+1) implies D*C=p*u-q*v and C*(D*v+1)=p*u*(v-u). Hence C>0 and C<p*u/D=p*u^2/k. Since k>=2*t_2(p)-1=2*p-3 and p>=5, p/k<=5/7. In particular u=1 is impossible: neither quotient divides the other. More generally gcd(p,q) divides C, so u^2>gcd(p,q)*k/p. These inequalities hold for every collision, not just a fixed index pair.

## B. Effective bound in the reduced numerator alone

**Theorem B1.** Any collision as above satisfies u>=3, k<5*u^5, p<3*u^5, and n+1<75*u^15. No parameter, index, or square-class hypotheses beyond the crystal equations are needed.

Case i>=3: k>=2*(p-1)*(p-2)-1>p*(p-2), since the difference is (p-1)*(p-3)>0. A1 yields 1<=C<u^2/(p-2), hence p<u^2+2. Also k<p*u^2/C<=(p*u^2), with the first inequality strict. Thus k<(u^2+2)*u^2<5*u^5. In this case there is an additional useful restriction u^2>gcd(p,q)*(p-2).

Case i=2: k=2*p-3=D*u, so 2*p=D*u+3. Let A=u^2-2*C, a nonzero odd integer. Substituting into A1's identity gives v*(A*D+3*u)=D*u^3+3*u^2+2*C, hence B=A*D+3*u>0. Eliminating D in the numerator gives the exact positive divisor identity

 (u^3-A*v)*(A*D+3*u)=4*C*(u^2+C)=W.

Both factors are positive integers. If A<0 then D<3*u/(-A)<=3*u. If A>0 then D< B<=W< (240/49)*u^4<5*u^4 by A1. Consequently k=D*u<5*u^5 in either case. The divisor identity handles the cubic family directly, with no asymptotic expansion and no fixed-p assumption.

Finally p<=(k+3)/2<3*u^5 since u>=3. Integers satisfy k+1<=5*u^5, so N=p*k*(k+1)<75*u^15. Also q<p, and l^2<l*(l+1)=N/q<=N/4. Both indices are bounded because t_i(x)>=i*(i+1)/2 for x>=4 by the difference recurrence. This gives effective finiteness of all collisions for bounded u, including coprime polynomial degrees, and even when both indices and parameters are allowed to vary. It does not bound u itself. Neither the preceding bounds nor the computations below prove the conjecture.

## C. Complete finite algorithm for any specified bound U on u

For each positive odd u<=U, enumerate the two cases separately, without imposing any cutoff on n or the indices beyond proved inequalities.

* i=2: C ranges over integers 1<=C<5*u^2/7. Set A=u^2-2*C, W=4*C*(u^2+C). Enumerate every positive divisor B of W. The equations force D=(B-3*u)/A, v=(u^3-W/B)/A. Reject if these are not integral, D not positive odd, v not odd greater than u, or gcd(u,v)!=1. Recover k=D*u and p=(k+3)/2, then q=(p*u^2+C)/v^2. Reject unless p>=5 and 4<=q<p is integral. Verify p*k*(k+1)=q*(D*v)*(D*v+1) exactly. Every genuine collision appears in this list by B1.
* i>=3: enumerate p=5,...,u^2+1 and all i>=3 for which k=2*t_i(p)-1<p*u^2. Stop at the first violation by strict monotonicity. Retain only k divisible by u, set D=k/u, and enumerate 1<=C<p*u^2/k. Then C*(D*v+1)=p*u*(v-u) determines v=(p*u^2+C)/(p*u-C*D), with positive denominator by the strict bound. Require v integral and perform the same validity checks as above, including exact product equality.

For every balanced candidate in either case, the second crystal condition is checked exactly by iterating the strictly increasing t_j(q) sequence until it reaches or exceeds (D*v+1)/2. Equality would give a genuine collision (and implies j>i by parameter monotonicity). There is no search cutoff at that final step. The sieve uses only necessary integer conditions; it does not silently reject any genuine collision.

## D. Reproducible verification

Run `python3 verify.py --max-u 101` with Python 3, standard library only. Actual output: max_u=101, u_values=51, cubic_divisors=12830154, sparse_index_candidates=90885, sparse_C_candidates=5509, balanced_candidates=20, collisions=0, PASS. The counts enumerate arithmetic candidates, not distinct n. All 20 candidates satisfying the product equation were rejected by the second recurrence test. Hence every actual collision must have u>=103. This exclusion covers arbitrary p,q,i,j and n with u<=101, rather than merely a finite range of n. No Lean verification. The main remaining gap is absolute control of u or direct elimination for all larger u; the current bound grows with u. The repository note and program do not claim a full solution.
