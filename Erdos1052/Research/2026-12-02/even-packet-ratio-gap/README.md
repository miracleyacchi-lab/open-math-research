# Erdős 1052 — even-e packet budget ≥7 and aggregate positive-packet gap (2026-12-02)

Status M (paper proof), C (executed exact arithmetic), P (uncompiled Lean candidate), O (open). Original H2 unchanged. Start index 339bcc4fb2f46197e4c9f4d48ddea502b1286302, ledger 8a2c6f982eb402586fa21aef3e7227034cbfb007, preceding even_packet_digits README 200b8870f963ce0355adafe20e8f6ac459cdca41. Integrated 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b retrieved. Parent PR 42923 merged; R2 PR 169273 open/unmerged, head 1a2101e6b3a825c81fa03d9e12a48ce3e400ed95, one file. No previous declaration counts added. Previous H>=5 is not a new result.

## M: normalization and uniform ratio gap

Assume the positive exact unitary-perfect balance (E), a,e positive, with unique ordinary-prime supply and complete disjoint two-source forests D2,D5 (ordinary primes exclude 2,5). As in the preceding ledger, X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1)=floor(log2(5^X))<=a. Write even e=b*u, b=2 or 4 (8 does not divide e), u odd. Each nonbase packet Q=Phi_(2bd)(5), d|u,d>1, is odd, 5-free, squarefree, >1; all its ordinary prime descendants form a complete forest S, disjoint from other packets and base. Each p has p+1=2^h(p)5^t(p) product(children), with h>=1,t>=0. Put H=sum_S h, T=sum_S t. Multiplying and canceling gives F=prod_S(1+1/p)=2^H*5^T/Q. The base packet 5^b+1 supplies {13,7} for b=2 (h0=4,F0=16/13) or {313,157,79} for b=4 (h0=6,F0=320/313). The global balance gives F(D5)=2^(Y+1)/(5^X(1+5^-e))<2. Thus each nonbase F satisfies 1<F<2/F0.

Let c=d/rad(d), x=5^(bc), eps=mu(rad(d)), D=b*phi(d), R=Q/5^D. The cyclotomic product gives R=prod_(j|rad(d))(1+x^-j)^mu(rad(d)/j). Separate j=1. All others are odd >=3, and their increments have sum <=S0=1/[x(x^2-1)]<1/x^2. For positive increments u_i with sum S0<1, prod(1+u_i)<=1/(1-S0), e.g. by expansion of the geometric series. The inverses have product >=1-S0. Consequently

 (1+1/x)^eps*(1-S0) <= R <= (1+1/x)^eps/(1-S0),
 1-1/x < R < x/(x-1).

For eps=+1 the lower bound will also be used. Put z=T-D, an integer. Then

 1 < F=2^H*5^z/R < 2/F0,
 (2^H*5^z)*(1-1/x) < F < (2^H*5^z)/(1-1/x).

Here x>=25 (b=2) or x>=625 (b=4). All calculations below use the weaker endpoint x=5^b, so cover unbounded c and d.

## M: H>=7 for every nonbase packet, and exclusions H=8,9,11,13

Use monotonicity in z and exact endpoint inequalities. For H=1,2,4,6,8,9,11,13 no integer z is compatible with the interval (1,2/F0). For H=3 the only shift is z=-1; H=5 the only shift is z=-2; H=7 the only shift is z=-3; H=10 the only shift is z=-4; H=12 the only shift is z=-5. Details: for H=1,2 low z<=-1; H=3,4 low z<=-2; H=5,6 low z<=-3; H=7,8,9 low z<=-4; H=10,11 low z<=-5; H=12,13 low z<=-6. The high shifts start one above each low bound, except H=3,5,7,10,12 where there is exactly one intermediate shift. The low upper bounds are <1 and high lower bounds exceed 2/F0 by direct rational comparison; ratio_audit.py records all 26 rows.

H=3: F>(8/5)(24/25)=192/125. If 3 is present it uses h=2, and at most one other prime >=7 is present; F<=(4/3)(8/7)=32/21<192/125. If 3 absent, at most three primes all >=7, giving F<=(8/7)^3<192/125. Contradiction.

H=5: F=(32/25)/R <4/3 by R>24/25. So 3 is absent; closure excludes 11 and 17 because p+1 has factor 3. If 7 is absent, 13 is also absent by closure, and at most five distinct primes >=19 occur. Thus F<=(20/19)(24/23)(30/29)(32/31)(38/37)=921600/765049 < (32/25)(24/25). This contradicts the lower bound for both b. For b=2 the base already uses 7, so this exhausts. For b=4 with 7 present, x>=625 gives F>(32/25)(624/625). If 13 is absent, h(7)=3 leaves budget 2; at most two other distinct primes, >=19 and >=23 if both exist. F<=(8/7)(20/19)(24/23)=3840/3059 < (32/25)(624/625). If 13 present, h(13)=1 and exactly one further h=1 vertex remains; it must be >=29 (3,5,7,11,13,17 excluded or used; 19 and 23 have h>=2). F<=(16/13)(30/29)=480/377 < (32/25)(624/625). Contradiction in every case.

Thus H>=7 without any exponent cutoff, for b=2 or4. Also H=8,9,11,13 impossible. This independently recovers the older H<=4 exclusions without counting them as new.

## M: collective strengthening for b=2

For squarefree d>1 with mu(d)=+1 and b=2, x=25, R>=(26/25)(1-1/15600)>128/125. Thus H=7 (z=-3) gives F<1, impossible. With the exclusions above, H is 10,12 or >=14. If H=10, F>(1024/625)(24/25)=A. If H=12, F>(4096/3125)(24/25)=B. All these forests are disjoint. Their collective F product is <13/8. Since A^2>13/8, A*B>13/8, B^3>13/8, there is at most one H10 packet; if one occurs, no H12 packet occurs. Otherwise there are at most two H12 packets. For r>=1 positive-sign nontrivial squarefree packets the sum H is therefore >=14r-4. For r=0 the sum is zero. This is a simultaneous constraint, not a per-packet independent bound.

Writing w=omega(u)>=1, r=2^(w-1)-1, summing all packets gives

 Y>=h0+7*(tau(u)-1) for both b,
 Y>=4+7*(tau(u)-1)+max(0,7*r-4) for b=2.

Consequently tau(u)<=1+floor((Y-h0)/7), Omega(u)<=floor((Y-h0)/7), and when w>=3, b=2 requires Y>=70 (X>=31), b=4 requires Y>=55 (X>=24). For w>=4 the respective necessary Y bounds are 154,111, hence X>=67,48. These are constraints on even e only. No new unconditional X exclusion and no absolute X/a upper bound.

## C: exact arithmetic and independent residue check

Run python audit.py > result.json; python verify.py result.json > verification.json; python ratio_audit.py > ratio_verification.json. First two are supplementary independent squarefree low-H modular audits, not needed for the ratio proof. Every forest admits child-before-parent numbering. For b=2,4 squarefree d, Q==1+eps*5^b mod 5^(b+2). Each root has h=1 and ord_p(5)=2bd: a smaller order would supply p in a distinct packet. Truncate t at K=b+2, keeping parity as K or K+1 for t>=K. This preserves residues modulo 3*5^K. If a subtree has any unbounded t, its true labels exceed3 at that vertex and ancestors; otherwise labels are exact. Reject only exact labels <=1,5, duplicates, proper small divisors, or failed necessary root 2-part order; any label divisible by3 must be exactly3. No prime claim about unknown or surviving labels. The second method enumerates canonical multisets of subtrees by H (no numbered forests), uses combined modulus and independent order check. All H5 rows have zero survivors, both H6 rows have a few relaxed survivors (eliminated by ratio argument); all positive H6 relaxed survivors contain exact label19. Do not confuse residue survivors with solutions. The 4 rows and canonical survivor sets match exactly. Results and scope in JSON. Ratio audit checks 26 endpoint rows, 4976 envelope regressions, aggregate inequalities and threshold computations. Reproducible without external dependencies. Lean/lake unavailable; any arithmetic candidate uncompiled and not added to prior K counts. No new official submission, beat/note, role or lease change. H2 and R2 children remain open.

Next: use the complete list of admissible H intervals and simultaneous product caps to constrain unbounded total transfer, especially one large odd prime in e. Mere strengthening of the lower bound on X does not settle a's absolute upper bound.
