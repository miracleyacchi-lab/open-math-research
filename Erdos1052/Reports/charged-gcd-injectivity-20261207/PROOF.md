# Charged denominator injectivity and gcd extraction

2026-12-07 JST. M (paper results using identified prior paper theorems), C (executed exact arithmetic regression), O (assigned H2 open). Exact target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, immutable declaration blob b9ea54b770ec502f2dc5884bfa3e4178546b9985, reread unchanged, including both e parities. Starting ledger blob 86857217464a2b0919676c23f6eea5bd44251200 (4447 lines), full content retrieved and targeted relevant sections reviewed. Not a complete independent reproof of all historical archives or a worldwide priority claim.

## 1. Scope and dependencies

Exact E means (2^a+1)(5^e+1) product_(p in P)(p+1)=2^(a+1)5^e product_(p in P)p, a,e>=1, distinct ordinary primes P (ordinary excludes 2,5). Unique ordinary supply partitions P into two intrinsic complete source forests B,C. For each ordinary true root r, its tree T_r is intrinsic. Write W(S)=sum_(p in S)v5(p+1), H(S)=sum_(p in S)v2(p+1), F(S)=product_(p in S)(1+1/p). Set c=v5(2^a+1), X=c+W(B), Y=H(C).

Reused prior results:
1. Reports/charged-denominator-fibers-20261207/PROOF.md (commit ea609b00f569bef4a8de35af2ac6c657c13e67f7): global charged denominator D=product of true roots with W(T_r)>0, W_D=sum W(T_r)=e-c; exact canonical reconstruction, with at most one possible pure extension a=gq of the canonical a=g; original H2 preserved under that reduction.
2. Reports/zero-charge-quotient-rigidity-20261207/PROOF.md (blob 1688297e2e37cb7c242ff30cb8b10e3c79ff975f): an ordinary-admissible odd quotient (2^(mt)+1)/(2^m+1), odd t>1, zero TOTAL five-charge, has t in {3,5,7} at m1, t=3 at m2, and for m>=3 only necessary shape m=2^k q^j,k>=2,j>=1,q>=5 prime,t=q. Also its pure-forest cap C_*<1.964597<2. These are paper dependencies, not newly Lean-verified.
3. Research/2026-12-03/Recovered/anchor13/README.md (blob a96bd9fb3b4469523b4651d2ec1845024fe6d331): on exact H2 e=2 mod4 forces a=2u with u odd, gcd(u,15)=1, hence c=1. Read full proof and independently recomputed the exact all-tail envelope below, not an assumed finite cutoff on exponents.
4. Reports/gcd-core-migration-20261207/PROOF.md (commit daa9ad5ee2e29b4917948f19bae7ef8b3c9f3267): bounded-pairwise-exponent-gcd migration necessary condition. The present root-only gcd theorem has no common host assumption, unlike the earlier assertion about intersection of entire forests.

## 2. Source-exclusive roots and exact recovery of c from D

Exact ordinary supply and LTE give c<=2 (if c>=3 then 50 odd-quotient divides a, so both 41 and101 divide the binary source and both supply3), and c>0 iff v2(a)=1, with c=1+v5(a) in that case.

Orders verified by repeated modular multiplication or dividing p-1 by its prime factors:
ord_41(2)=ord_41(5)=20; ord_313(2)=156, ord_313(5)=8.

If 41 divides 5^e+1, then e=10 mod20, so 13 divides 5^e+1. The distinct ordinary source roots 41 and13 both supply7, impossible. Hence a true root41 must be binary, and then 41 is a binary true root iff c=2 (using c<=2). IMPORTANT: T_41={41,3,7} has W=0; 41 is NOT a charged-root denominator marker. No use of the incorrect implication c=2 -> 41|D is made.

If 313 divides 2^a+1, then a=78 mod156, and 26 odd-quotient divides a. Since 2^26+1=5*53*157*1613, root53 would have to be present. But 53+1=2*3^3 violates ordinary supply. Hence 313 can never be a binary true root. Since T_313={313,157,79}, with W=1, it IS a charged-root marker for the five source. For every exact E with 8 not dividing e,
313|D iff e=4 mod8.

If e odd, five source supplies3. If a odd the binary source also supplies3, impossible. If 4|a the binary source is five-free and equals2 mod3, hence some ordinary root is2 mod3 and supplies3, impossible. Thus a=2 mod4 and c>0. If c=2, root41 supplies3 and7, so e is even and e cannot be2 mod4 (fixed five root13 supplies7). Hence c2 forces e4mod8 in H2 and odd e forces c1.

Independently rechecked prior anchor13 bound (e>=41,13 a true root). Select smallest child at each internal vertex to get disjoint increasing leaf-starting paths. Path abundance <U(p)=(p+1)/(p-1). Path7 is exactly7->13. If 3 is not source, its unique ordinary parent r is2mod3 and is on the selected path from3; all other labels outside that path are1mod3. For cutoff B0=16384, allowed primes p<B0 are1mod3 excluding7,13. L(p)=min(B0,2p(p+2)-1); descending recurrence E(p)=F({p}) max(U(L(p)), E(q) for p<q<L(p) allowed unary parents q+1=2^h5^w p). All branching parents exceed L(p)-1, so this bounds arbitrary path lengths. High leaf weights sum G=sum_(2^h5^w>B0+1,h>=1,w>=0)1/(2^h5^w)=28637/51200000. All high paths product <=1/(1-2G); multiply exact low-leaf caps with (4/3)(16/13). The reproduced exact cap C13=1.986229032303785... satisfies C13<T(8),(3/4)C13<T(2),C13 U(665)<T(8),C13*(333/332)<T(8), T(A)=2/[(1+2^-A)(1+5^-41)]. This is an all-tail proof, not an exponent scan. Thus 3 required, if true root then a<=7, and if a>=8 with ordinary supplier r which is a true root, r<=331. For e2mod4, 13 true five root. Odd a forces3 true root, hence a<=7; the h budget from3,7,13 gives a>=6, so a=7, impossible. For 4|a, H2 gives k=v2(a)>=8. Binary source2mod3 implies a true ordinary root r2mod3 supplying3, with v2(ord_r(2))=k+1, hence r>=513, contradiction. Thus a2mod4; c2 would force41 supplying7, excluded by13, hence c1. The earlier parity exclusions themselves are not newly claimed.

Therefore for literal H2 c!=1 implies e4mod8. W_D=e-c is intrinsic to D. The exact recovery rule on realized D:
- if 313 does not divide D, c=1;
- if 313 divides D, W_D mod8 belongs to {2,3,4}, and c=4-(W_D mod8).
In either case e=W_D+c. Reject all other residue profiles. For each prime r|D, the test pow(5,e,r)==r-1 identifies its color as five if true, binary otherwise. This avoids factoring the entire large five source merely to reconstruct the charged root partition. Ordinary supply forbids both colors for a true root.

Now use the prior canonical hull g=lcm of binary charged half-orders ord_r(2)/2 and, for c>0, 2*5^(c-1). Because c and e are unique, g is unique. The only possible noncanonical a is gq in the known shape g=2^k q^j, k>=2,j>=1,q>=5 prime. Both exponents determine all complete source forests uniquely. Consequently:
- The global D map on all literal H2 solutions has fibers of size <=2 (improving previous <=4).
- On canonical H2 solutions the global D map is injective.
- If c>0 it is injective even before canonical reduction, and the only possible double fiber is the high-dyadic pure extension.
The previous exact descent preserves every H2 filter. Given a trial D, the exponent candidate list is computable using only factorization of D, recursive trees below its primes, modular powers and orders. Full E/H2 still must be verified; a finite candidate list is not proof of existence or an absolute D bound.

## 3. Intrinsic binary charged gcd theorem, without common host

For a positive m for which 2^m+1 has an ordinary-admissible complete closure, define R(m)={ordinary true roots r of that source with W(T_r)>0}, D2(m)=product R(m), c_m=v5(2^m+1). This local hypothesis does not require an actual E completion. The same ordinary-supply obstruction gives c_m<=2.

First establish a local two-candidate lemma, extending the prior full-E hull reconstruction to all such sources. Let d=lcm({ord_r(2)/2:r in R(m)} union I_c), I_0 empty, I_c={2*5^(c-1)} if c>0; empty lcm=1. For each charged root its half-order odd-quotient divides m. If c>0 the extra index also odd-quotient divides m. Unless R empty,c0, d odd-quotient divides m, c_d=c_m, and all charged trees are in the subsource 2^d+1. The quotient (2^m+1)/(2^d+1) therefore has zero total five-charge and ordinary-admissible closure. The prior all-baseline pure quotient theorem gives at most two m values: d,dq in its exceptional shape for d>=3; or 2,6 at d2. If R empty,c0, the entire source is pure, so (2^m+1)F=2^H and H>=m+1. For m>=6 this requires F>=128/65>C_* (pure gap). For m=2 direct charge is positive; m3 has repeated3 at source; m4 has17+1 divisible9; m5 has roots3,11 and 11+1 supplies3 again. Thus m1 only. This fills the empty hull case and proves the lemma without e or X hypotheses. In all cases m<=max(6,d,d^2/4), and there are at most two values per fixed R,c.

Now take ANY two ordinary-admissible binary sources indexed a,b with v2(a)=v2(b), and set g=gcd(a,b). The plus-power gcd identity gives gcd(2^a+1,2^b+1)=2^g+1. Its closure is ordinary-admissible by the factor lemma applied within either source, even when no common upper host exists. Since being charged is intrinsic to a root's complete tree,
R(g)=R(a) intersect R(b), D2(g)=gcd(D2(a),D2(b)), c_g=min(c_a,c_b).
This does NOT assert that the entire ordinary forest intersection is the gcd-source forest: internal vertices can migrate between distinct roots. If v2(a)!=v2(b), the sources are coprime and their root sets disjoint; the gcd-exponent formula does not apply in that case.

Use the local lemma with R=R(a) intersect R(b), c=c_g to compute d. Then the possible g values are exactly restricted to the following NECESSARY list (not an assertion all are admissible):
d1 -> g1; d2 -> g2 or6; d>=3 -> g=d or, only if d=2^k q^j,k>=2,j>=1,q>=5 prime, g=dq.
For c_g>0 and d>=3, g=d uniquely. Since d<=10 M for M=gcd(D2(a),D2(b)), by ord_r(2)/2<=r and c_g<=2, we have
g<=max(6,d,d^2/4)<=25 M^2.
Conversely M divides 2^g+1, so M<=2^g+1. This is an exact two-candidate gcd reconstruction and effective equivalence of bounded exponent gcd and bounded common charged-root product within a fixed dyadic layer. No bound on either product is assumed or established universally. The argument also works for a finite or infinite nonempty collection in a common dyadic layer: the gcd of all exponents stabilizes after finitely many, and a root is in the gcd source iff it is a true root in every source.

## 4. New finite/infinite extraction with bounded charged-root COUNT, not bounded charge

Fix c and k=v2(a), integer K>=1, r>=2. Among any collection of N DISTINCT ordinary-admissible binary source exponents a in this class, each with |R(a)|<=K, if
N>2 K! (2r-2)^K,
there exist r distinct exponents all having the SAME pairwise gcd.

Proof. The local two-candidate lemma gives at most two a per distinct R at fixed c. Thus there are >K!(2r-2)^K distinct charged-root sets. Pad smaller sets to size K with private dummy elements. The elementary sunflower lemma for finite K-element sets guarantees a sunflower of 2r-1 sets. For completeness: a maximal disjoint subfamily, unless already of size m=2r-1, has at most m-1 sets. Its union of <=K(m-1) elements meets every set. Pigeonhole yields an element in more than (K-1)!(m-1)^(K-1) sets; remove it and induct. Private padding elements cannot enter the shared intersection. Hence the original root sets have common pairwise intersection R0. By Section3, all pairwise exponent gcds belong to the SAME list of at most two values {g0,g1} with g0|g1. If two, partition these 2r-1 exponents by divisibility by g1. One class has at least r members; if all divisible by g1, their pairwise gcds must equal g1; otherwise none divisible by g1, their pairwise gcds must equal g0. If one candidate no partition is needed. This completes the proof. K=0 gives at most two source exponents per c, separately.

Infinite version: if an unbounded-a family has bounded number of binary charged true roots and bounded v2(a), thin to a common c,k. There is an infinite sunflower of distinct bounded-size charged sets: if some element occurs infinitely, restrict and remove it and induct on K; otherwise recursively choose disjoint sets. Select the infinite one of the two divisibility classes as above. Thus every such family has an infinite subsequence with constant pairwise gcd, even if X and individual W(T_r) grow without bound. The odd quotient tails after dividing by the common gcd are pairwise coprime. This is a structural extraction, not an exclusion of those tails. The earlier bounded-X stable-core theorem is not recounted as new: the present proof uses a bound only on number of positively charged binary root components and gives a finite sunflower threshold.

If in addition the number of ALL ordinary five-source true roots is bounded, the same infinite-sunflower extraction on five roots applies: after thinning to fixed v2(e) (H2 has 0,1,2), either e constant, or distinct e with root sets distinct since their product is (5^e+1)/2. Their common root intersection determines the exact common pairwise gcd h by (5^h+1)/2=product common five roots. Thinning retains the constant pairwise gcd on the binary side. Thus the bounded-gcd migration theorem applies to this wider class without any X bound. A fixed ordinary vertex must then occur under infinitely many distinct true roots of a fixed color. No such general migration impossibility is proved.

The new gcd extraction does not assume every H2 family has bounded charged root count, dyadic valuation or five root count; those conditions are explicitly additional. No inference that all H2 sequences are coprime-tail sequences. Both general bounded/unbounded-transfer divergence remain unresolved.

## 5. Verification and scope

Actual local stdlib Python audit executed twice byte-identically. It independently recomputed the inherited anchor13 certificate using descending caps with reverse unary parents and exact smooth-pair geometric sum, not by reading old numerical outputs. 937 allowed primes, 13 low leaves, 264 unary transitions, exact G=28637/51200000, cap=1.986229032303785..., five threshold inequalities all passed. Independently factored 2^a+1 for 1<=a<=32: six admissible local exponents 1,2,6,10,18,22; 26 equal-dyadic ordered gcd pairs (20 nonidentical), 22 small two-candidate cases, different-dyadic roots disjoint. 760 residue profiles consistent with the parity implications, 43688 combinatorial two-class tests, exact marker orders/trees, three known exact E outside H2 (2,1),(6,1),(18,4). All numerical checks are regressions, not proof of unbounded quantifiers or H2 witnesses. No actual large pure-extension example; no new H2 solution.

audit.py SHA256 bca014b098bccd6f982a49c53bc20cd080fb6002d185771bc6cf414384fd083b, verification.json SHA256 65cb7a9a4c187dd90b984edb9a985612f7cc2518cd2fc9ac0d23138edbab564c. Local Git blob audit 419dfaee864af687eff606e58ff044bd043d11c8, output e2ba1adbcd40eb0d514e597eba527f8a2b226bff. Local lean and lake absent, no new kernel check, no claim of independent reproof of the prior zero-charge classification. Public original https://www.erdosproblems.com/1052 and Formal Conjectures 1052 statement freshly retrieved research open. Historical literature audit retained; no exhaustive new reread. No old repository, official checker, submission, assignment, lease or automation change. New proof improves canonical injectivity, common charged gcd and bounded-count extraction; no absolute a,e,X,D bound and no H2 or whole-conjecture solution.
