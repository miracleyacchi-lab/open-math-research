# Fermat-quotient rational exclusion of leaf-only five-source prime-power packets
2026-12-11 JST. Status M/C/O: elementary paper proof with executed exact finite regression; not Lean checked, no official solved node. Exact E, single repeated odd base 5, odd e>1. R5 is number of nonleaf true five-source roots, not official K. Starting ledger e6087832b4b0b5a0ceb4b1884635621567cf8a60. Exact official R2 reread f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. Prior Wieferich-matching report ec63c048b7861ae99095484b89eb51436552755d is credited for the row linearization, first-layer valuation equality and cross-layer congruence. Prior prime-power-pair-anchor report b924ea4e019e96393fa909a7175efa26fec14140, odd-prime-power-leaf-obstruction and contaminated-packet-rank34 reviewed. New contributions are quantitative mixed-mass bound, forbidden rational residues at all early precisions, explicit +/-1 exclusion, higher-layer unequal-valuation obstruction and moving-hub extension. Targeted review, not full archive or competing-note/lease/priority audit.

## 1. Setup and sharper elementary charge bounds

Exact E: (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p, P distinct odd primes outside 5. Since e odd, 3 divides 5^e+1 once by unique ordinary supply; 3∤e, all other ordinary primes are 1 mod3. For each prime q|e, reducing Q_q=(5^q+1)/6 mod3 gives q=1 mod6. Let q>=4096, d=q^j|e, j>=1. If Q_d=Phi_(2d)(5)=(5^d+1)/(5^(d/q)+1) is leaf-only, its distinct ordinary roots p have ord_p(5)=2d by unique supply. Pure roots p=2^h-1 have distinct odd prime h>=3. Mixed roots p+1=2^h5^w,w>0 have h=1 by quadratic reciprocity: (5/p)=1 but ord_p(5) even implies p=1 mod4. Then w even by p=1 mod3.

Write k,t for pure/mixed counts, H=sum pure h, A=H-k, W=sum mixed w, lambda=log2 5. Define B_j=5(q-1)q^(j-1)/6-2W, an integer. Exact cancellation Q_d F=2^(H+t)5^W with 1<F<2 gives
 A=lambda(1-1/q)d-lambda W-k-t+theta, |theta|<1,
 B_j=(5/6)(1-1/q)d-2W.
Here theta=log2(F*(1+5^-d)/(1+5^(-d/q))), and 5/6<ratio<1. Distinct h give H>=k(k+2), H<lambda*d+1, so k<2 sqrt d. For mixed p, 5^w=1/2 and 5^d=-1 mod p, d=lw+r,0<=r<w => p|2^l+5^r => 2^l>5^w => lambda*w^2<d. Also d|5^w-1 because 2d|p-1. Put ell=lcm(2,ord_d(5))>=log_5(d+1). The mixed heights are distinct positive multiples of ell, each <sqrt(d/lambda). Summing this progression gives
 W/d <=1/(2 log2(d+1))+1/(2 sqrt d),
 t<sqrt(d)/2.
This is elementary, effective, and uniform even when q,j vary. Since 23/10<lambda<7/3, q>=4096,d>=q, W/d<=1/24+1/128, (k+t)/d<5/(2*64). Substitution yields
 2d<A<(5/2)d, 0<B_j<d.
More importantly the exact combined formula yields
 3d<2A-B_j<4d, 5d<2A+B_j<6d.
For the first upper bound use (2lambda-5/6)<23/6 and -(2lambda-2)W<=0, -2(k+t)<=0, +2theta<2. Lower follows A>2d,B_j<d. Second upper uses (2lambda+5/6)<11/2. Second lower uses
 (163/30)(1-1/4096)-(20/3)(1/24+1/128)-5/64-2/4096>5.
All inequalities are strict; rational constants certified in check.py.

## 2. Row congruence and explicit arithmetic exclusions
Let u_b=v_q(b^(q-1)-1), u=min(u_2,u_5), f_b=(b^(q-1)-1)/q^u. All roots p=2b^z-1, z=h-1 or w, have q|b^z-1. Since ord_q(b)|z and q∤q-1, LTE gives q^u|b^z-1. Two binomial expansions give
 (q-1)(b^z-1)=z(b^(q-1)-1) mod q^(2u).
Multiplying rows p and dropping quadratic terms gives (q-1)(Q_d-1)=2q^u(A f_2+W f_5) mod q^(2u). Put x=5^(q^(j-1)); x=5 mod q^u because q-1|q^(j-1)-1. Also x^(q-1)-1=q^(u+j-1) f_5 mod q^(2u). Exact Q_d-1=x(x^(q-1)-1)/(x+1), q∤6, yields
 2A f_2 = B_j f_5 mod q^u.  (inherited for equal u and early layers, here derived for any u and any j).

NEW if Delta=|u_2-u_5|>0 then every 1<=j<=min(u,Delta) is nonleaf: in that range one f_b unit and other divisible by d=q^j, forcing d|A or d|B_j. Both contradict the intervals above. This extends the prior first-layer unequal-valuation exclusion.

NEW if u_2=u_5=u, every j<=u with f_2=+f_5 or f_2=-f_5 mod d is nonleaf. Otherwise the congruence forces d|2A-B_j or d|2A+B_j, contradicting the strict intervals (3,4) and (5,6).
Equivalently, for j<=u, q^(u+j)|(2^(q-1)-5^(q-1)) or q^(u+j)|(10^(q-1)-1); the second uses (1+q^u f_2)(1+q^u f_5)-1=q^u(f_2+f_5)+q^(2u)f_2 f_5. No upper q cutoff.
If u_2=u_5=1 and either equality or opposite congruence at precision q holds, first layer is nonleaf. All j>=2 are also nonleaf (inherited mixed-leaf window, short reproof): if all roots pure, put v=v2(q-1), each p>=2q+1 forces h>=v+2. LTE gives v2(Q_d-1)=v+1, Q_d=1 mod4 gives even pure count, hence Q_d=1 mod 2^(v+2), contradiction. Some mixed leaf therefore exists. Order lifting with u_5=1 implies q^(j-1)|w, hence w>=sqrt d, contradicting lambda*w^2<d. Thus every prime-power layer of such exponent prime q>=4096 is forced nonleaf. Count distinct layers using union with old screens, never sum overlaps. In particular R5>=sum v_q(e) over these exponent primes. This excludes R5=0 if ANY such exponent prime occurs; no bound on primes not meeting these conditions.

## 3. New finite-rational-height exclusion
Assume equal u, 1<=j<=u, r,s nonzero integers, gcd(r,s)=1, s coprime to q, M=max(|r|,|s|). If s f_2=r f_5 mod d, then 2rA-sB_j=k0*d, k0 integer, |k0|<6M. The exact charge formula and section1 give
 |k0-(2r lambda-5s/6)|<=8M/q+7M/(2 log2 d)+17M/(2 sqrt d)<=20M/log2 q.
Consequently |12r lambda-(5s+6k0)|<=120M/log2 q. Since r!=0, ratio 5^(12r)2^(-5s-6k0) is nonunit; after reducing it to positive integer numerator/denominator both <2^(69M) by lambda<7/3, |log2 ratio|>2^(-69M) by integrating 1/x. Thus
 log2 q <120 M 2^(69M).
For each fixed M all possible q are effectively bounded and j<=u finite for fixed q. This eliminates every fixed rational residue family at sufficiently large q, without analytic inputs, without a leaf-count assumption. A rational-residue representative can grow, so the bound does not cover all q. No claim u bounded. For M=5, using rational lower/upper lambda=23219/10000 and 23220/10000 (verified exactly by powers), bound the same combined formula over q>=2^k,d>=q. Test r=1..5 and -5<=s<=5,s!=0,gcd(r,s)=1; 38 pairs after identifying simultaneous sign. Exact interval misses all integers for 11/38 at k=12,20 at16,27 at24,30 at32,34 at64,36 at128,38 at256. These are arithmetic interval certificates for all q in the range, not prime enumeration. Full list in log. The +/-1 result already holds for q>=4096 by coarser rational constants.

## 4. Moving-hub generalization
Fix odd repeated prime beta=5 mod24 and exponent e odd>1 in an arbitrary UPN with v3(n)=1; other repeated bases can vary. A clean packet means all prime factors of Q_d=Phi_(2d)(beta) are ordinary with unique supply, all are true leaves and have p+1=2^h beta^w (no foreign hub charge). Same QR gives mixed h1,w even. Let lambda_beta=log2 beta, A,H,W,k,t as above. For q->infinity with d=q^j, W/d<=1/(2 log2(d+1))+1/(2 sqrt(d lambda_beta)), k+t=O_beta(sqrt d), so A/d->lambda_beta uniformly in j. The row congruence becomes 2(beta+1)A f_2=[beta(q-1)q^(j-1)-2(beta+1)W] f_beta mod q^u for q>beta+1. If equal u and j<=u and fixed nonzero rational r/s relates f_2/f_beta mod q^j, dividing corresponding integer congruence by d makes an integer tend to 2(beta+1)r log2 beta-s beta, irrational. Contradiction for sufficiently large q. Thus fixed-ratio early layers are nonclean, counted by the previous moving-hub contamination inequality. Constants depend on fixed beta; not a moving-beta uniform theorem.

## 5. Validation and remaining issues
Actually executed standard-library Python regression twice, identical JSON. 1794 row-linearization tests, 320 cyclotomic Taylor tests, 1280 synthetic row products, 160 ratio-precision checks; exact rational inequalities, 266 fixed-rational interval evaluations (38 x 7 thresholds), exact checks for known base-10 Wieferich primes 487 and 56598313. These known examples already lie within prior 2e8 exclusion, not new numerical coverage. Synthetic rows not asserted prime or UPN witnesses. No external theorem required for the new deductions. Local check.py SHA256 4c79fd298ee384218e17a8de86957e881d9b8cda4d20f2c72abb61ec3aeb7572; check.log SHA256 8033c39fbe83d3c95c25438baba8f73cabd78ae06de04447024a1ccb4607946b. Lean executable absent, no kernel/axiom/official checker/submission. No actual minimum-rank branch closed: attempted use of its two high binary nonleaf roots did not yield contradiction. New odd-e only results; even-e sibling not altered. No universal a,e,L,K,R5 bound. Prior 2e8 census credited and not rerun. Compact separate report avoids overwriting shared ledger. Public original open https://www.erdosproblems.com/1052 and https://openproofnetwork.org/problems/erdos-1052/. Prior Wieferich-matching and prime-power reports linked by directory names above. Known examples reference https://kconrad.math.uconn.edu/blurbs/ugradnumthy/wieferich-primes.pdf (examples independently checked, no reliance on completeness of that list).
