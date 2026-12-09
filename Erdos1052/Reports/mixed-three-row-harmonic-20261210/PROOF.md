# Mixed three-row absorbed-leaf obstructions and bounded harmonic-mass compactness

2026-12-10 JST. Paper-level new local/relative/conditional theorems, exact finite regressions. Original H2 and Erdős 1052 OPEN. Research start main 2d7278e545581dd1800955317ba1f149d220f675, ledger 159e87be226a3af88d5a3ba1da0dc5cdf16f4ed9; official main adc09a23e6642f3916e3e81aecd289b2463d0dcc. Re-read workflow, verification, ledger source and recent Fibonacci, mixed-leaf and reserved-root reports. PR169273 (merge 2d4d65e7a174a7b5b4c91becba28b861bb367b9c), PR42923 (merge cc913ee9e59872de1983bc519cb412219c9a636f), and fixed-count PR42767 (merge 8291f7214d932e7707cee42d64fa26a3d883f8d7) rechecked merged. Public exact assigned H2, 8|e sibling and H3 parent, R2 children, R1.H2 and its R3.H1/H2 read. All original hypotheses (including both e parities) retained; local statements below apply beyond the official domain. No exhaustive archive reproof, PR/lease/notes audit, global priority claim or new official submission.

Dependencies: ../fibonacci-checkpoints-20261210/PROOF.md §§1-2 (any-topology endpoint, nested and surviving-leaf results); ../short-checkpoint-082-20261210/PROOF.md (binary state and short block proof); ../mixed-leaf-frontier-20261210/PROOF.md §§B/C (bounded odd-factor-complexity prime sieve and mixed-leaf mass for moving minimum repeated base); ../fibonacci-checkpoints-20261210/PROOF.md §4 (earlier harmonic tightness); ../hierarchical-checkpoint-bootstrap-20261210/PROOF.md (earlier reciprocal moment). Inherited paper theorems not newly kernel-certified.

## 1. All three-row absorbed-leaf topologies: new mixed cases

Binary state Q=2^k+d, positive odd d<2^k, g=d/2^k. Every new prime p=2^h B-1 consumes an old divisor B of Q at that row, d_next=2^h d-Q/B; ordinary labels are distinct and supplied once. For good endpoints use alpha=41/500=.082, d<=D*2^(alpha*k), D>=1 integer. Let K_D=10^7*(1+ceil(log2 D)). At k>=K_D the inherited Fibonacci jump bound with m<=3 implies d_end<2^(.447k): rho=.918, C<=5, rho*k_end<=5k+40+ceil(log2(2D)). Initial z=log2 d<=b0*k, b0=.082001. Every new label in the block exceeds 2^k/d because its positive relative-gap decrement is (1+g_current)/(p+1) and gaps decrease. Thus for new pure leaf p=H-1, H=2^h, h>k-z. An independent new row r=Jb-1 has j+log2 b>k-z, J=2^j. In all that follows x=log2 b. Congruences, positivity and size estimates are exact; decimal exponents are rationals. Independent rows can be reordered because endpoint positivity implies earlier positivity via multiplication of the corresponding abundance factors. A surviving pure leaf cannot occur: its final defect is at least 2^(h-1)-1 by reduction of 2^k_end modulo 2^h-1, contradicting .447k. A nested block with pure initial leaf is excluded by the inherited three-row theorem. For the remaining absorbed-leaf mixed topologies we prove the following new results.

### 1.1 Fork: two new children consumed by the third row
Two independent new labels p=H-1 and r=Jb-1 merge into Lc*p*r-1 with L=2^l, P=bc|Q, where b,c odd. Here c is the additional old consumption at the merge, NOT assumed small. Let d1,d2,d3 be the defects after leaf, independent row, merge, respectively. Exact identities:
 d1=Hd-Q;
 b*d2=HJb*d-Q(H+Jb-1);
 d3=L*d2-Q/P;
 P*d3=LHJP*d-Q(Lc(H+Jb-1)+1).
Set m=min(k,h,j). Then b*d2=d mod 2^m and P*d3=(Lc-1)d mod 2^m.

Claim: b>2^(3k/25). Suppose x<=.12k. Since d3<Q, d2=(Q/P+d3)/L<Q. Also m>=(k-z-x)>.797998k, and d<2^m. The first congruence forces b*d2>=d+2^m unless b*d2=d. The equality would force b=1, because b|Q and gcd(Q,d)=1. Then p,r are distinct pure Mersenne labels, hence h!=j. Put h<j after interchanging these two leaves. Equality d2=d gives
 d(HJ-H-J)=2^k(H+J-1).
The left valuation is h (distinct heights), the right k, so k=h; d=(H+J-1)/(J-1-J/H) is strictly between 1 and 2 for H>=8,J>=2H, impossible. Thus d2>=2^m/b>2^(k-z-2x), exceeding d3. From d3=L*d2-Q/P it follows LP<2Q/d2<2^(z+2x+2).
Consequently both P*d3 and (Lc-1)d are positive and smaller than 2^m: their log bounds are (.447+b0+.24)k+2=.769001k+2 and (2b0+.24)k+2=.404002k+2. Hence P*d3=(Lc-1)d. Coprimality forces P|Lc-1, so c=1 and b|L-1. Then
 b*d2=d+2^(k-l),
 d(HJb-Jb-H)=2^k(Jb+H-1)+2^(k-l).
The last power of two is a positive integer (from L(b*d2-d)=2^k), and valuation gives v2(HJb-Jb-H)=k-l.

If h<j, h=k-l. Write J=H R, L=2^(k-h)<d since h>k-z. Dividing the equality by H and rearranging,
 H*((d-L)bR-L)=d*bR+d-L+1.
Since h<k, d1+d=H(d-2^(k-h)) is positive multiple of H; d1>=H-d>=H/2. As d2<Q and b<H, the identity b*d2=Jb*d1-Q(H-1) gives Jb<4Q<2^(k+3), hence bR<8L. The right side is strictly positive and <8d²+d+1<H, contradiction.

If j<h, j=k-l. Write H=JR. From j+x>k-z we have L<b*d. The positive integer Jbd-Q is >=J-d>=J/2: positivity follows from b*d2=H(Jbd-Q)-Q(Jb-1)>0, and j<k gives the divisibility of Jbd-2^k by J. Since d2<Q this identity gives H<4bQ, hence R<8bL. Dividing the equality by J yields
 J*((bd-L)R-Lb)=bd+dR-L+1.
Its right side is positive and <bd+8b²d²+1<J, since 2x+2z<=.404002k and j>.797998k. Contradiction.

If h=j, H=J, and b+1<H, valuation yields k-l=h+v2(b+1). Let W=2^(k-h), R0=2^(k-l-h)<=b+1. Dividing the equality by H gives
 H*(bd-W(b+1))=(b+1)d-W+R0.
Here W<d by h>k-z; the right side is positive and <=(b+1)(d+1)<H. Contradiction. This covers equal heights without assuming the two new labels have different heights unless b=1. Therefore the claimed lower bound b>2^(.12k) holds for every fork absorbing a pure leaf, independently of c and intermediate defects.

### 1.2 Split: one new parent and one independent surviving new label
New p=H-1 and r=Jb-1, then s=Lc*p-1 absorbs only p, while r remains on the frontier. P=bc|Q as before; reorder p,r before s. Now
 d3=L*d2-Q/P*r;
 P*d3=LHJP*d-Q(LcH+(Lc+1)Jb-(Lc+1)).
In particular P*d3=(Lc+1)d modulo 2^min(k,h,j), and P*d3=d modulo 2^min(k,h,j,l).

Claim: P>2^(k/10). Suppose P<=2^(.1k), hence h,j>(1-b0-.1)k=.817999k. If l>=.55k then the second congruence forces P*d3=d (since log(P*d3)<.547k), hence P=1 by coprimality. This would make r a surviving pure leaf, contradiction. Otherwise l<.55k. Both sides of the first congruence are less than its modulus: log(P*d3)<.547k and log((Lc+1)d)<.732001k+1. Hence P*d3=(Lc+1)d, forcing c=1 and b|L+1. We have b>1 since a surviving pure leaf is impossible.

Put U=LH, R=L+1, r0=R/b odd, C=Q/b odd. The exact equation Q_end=C(U-R)(Jb-1)=2^k UJ+d3 and b*d3=Rd gives
 C[U(Jb-1)-RJb]=2^k(UJ-r0),                  (A)
 d*U*J*b=Q(U+RJb)-R*2^k.                     (B)
The right side of (A) has v2=k.

If j<h+l then j=k by valuation of the two terms on the left. Set V=U/J>=2; (B) gives
 V(dbJ-Q)=R(bQ-1).
As bd>=3 and Q<2J, dbJ-Q>=bdJ/3, hence Vd<6R. Reducing the equality modulo J gives a positive multiple Vd+R(bd-1) of J. But it is <R(bd+6)<=3Rbd<J by l<.55k, x<=.1k, z<=b0*k. Contradiction.

If h+l<j then h+l=k. Set V=J/U>=2; (B) gives
 Vb(dU-RQ)=Q-R.
Since Q-R>0 we have (d-R)U>Rd, so the odd integers d,R satisfy d-R>=2. Thus dU-RQ=(d-R)U-Rd>U (because R<d and d²<U). Left side >2U, right side <2U, impossible.

If j=h+l then U=J. By (A), k=j+v2((J-R)b-1). Because J>Rb+1, the valuation equals v2(Rb+1). Set V=2^(k-j). If L>b+1, v2(Lb+b+1)=v2(b+1) and V<=b+1; otherwise V<=Rb+1<=(b+2)b+1. Thus always V<2^(.2k+3). Multiply (A), after dividing by J, by b and use Cb=VJ+d to obtain
 J[bd-V(1+Rb)]=d(1+Rb)-VR.
The right side has absolute value <J: d(1+Rb)<2^(.732001k+2), VR<2^(.75k+4), while j>.817999k. Hence bd=V(1+Rb), impossible by parity. This completes the split obstruction.

These two mixed-topology results exhaust the three-row new-vertex forest shapes containing an absorbed pure leaf: the remaining shapes are one nested chain, or a leaf surviving the block. Consequently ANY late good-to-good block of at most three rows introducing a pure leaf must have total OLD consumption product >2^(k/10); in fact in a fork the initial nonleaf independent consumption already exceeds 2^(.12k). This last statement is vacuous for surviving-leaf or nested cases because those are excluded altogether. In a charge-spending-free block it therefore consumes a macroscopic old ordinary root product. This is not a bound on the number of such expensive blocks: their consumption may include newly grown large roots from preceding blocks. No uniform leaf-count or internal-exception bound has been proved. Both mixed lemmas hold for arbitrary odd initial charge, including all single-repeat-five e parities and moving alphabets.

## 2. General UPN: harmonic boundedness is sufficient for compactness, without uniform harmonic tightness

Let R be the set of repeated odd prime bases of a UPN, P its ordinary exponent-one odd primes, and
 T=sum_(r in R) 1/(r-1).
No restriction on cardinality or individual repeated exponents. Earlier harmonic tightness assumed uniformly vanishing sum_(r>B)1/(r-1); we now need only T<=T0 for a family, with fixed finite T0. This is weaker as a hypothesis. We use inherited all-prime sieve estimate from mixed-leaf-frontier-20261210 §§B/C, not a new verification of the sieve:
 for any integer K>=1, J>=2, the sum of 1/(s-1) over odd primes s>=2^J with omega(odd(s+1))<=K is at most
 E_K(J)=D_K/sqrt(J)+1344*2^(-J/8),
where D_K=24*(2^(7K+22)*K^3)*(2K)^(K-1). It tends to zero for fixed K.

Every ordinary leaf s has s+1=2^h prod_(r in R) r^w_r, h>=1. Distinct leaves correspond to distinct smooth products. Write c(s)=omega(odd(s+1)), w_r*=1/(r-1). For precisely j distinct odd factors the sum of 1/(s+1) over all possible smooth leaf products (not demanding primality) is at most
 e_j(w*) = sum_(|I|=j) prod_(r in I) 1/(r-1) <= T^j/j!.
This follows by summing geometric series in h and positive exponents of the j selected bases, and expanding T^j; all terms are nonnegative. Since 1/(s-1)<=2/(s+1) for s>=3, high-complexity actual leaf mass is bounded by
 sum_(leaf c(s)>K) 1/(s-1) <= 2 sum_(j>K) T0^j/j!.
Thus the sieve for low-complexity large leaves and factorial high-complexity bound give, uniformly without fixing R,
 sum_(leaf s>=2^J) 1/(s-1) <= E_K(J)+2 sum_(j>K) T0^j/j!.      (C)

Partition the full ordinary forest into disjoint leaf-started increasing paths by choosing one child at each nonleaf; all steps satisfy p_next-1>=2(p-1). For a leaf s<2^J the reciprocal tail of its path above M>=2^J is <=2/(M-1); there are at most 2^J such distinct leaves. For a high leaf the entire path reciprocal sum is <=2/(s-1). The repeated prime-power reciprocal tail is <=3/sqrt(M) as previously (split base at sqrt M and sum inverse squares). Thus
 sum_(odd prime-power component t>M) 1/t
 <= 2^(J+1)/(M-1) + 2 E_K(J) + 4 sum_(j>K) T0^j/j! + 3/sqrt M.  (D)
Choose K, then J, then M, to make RHS arbitrarily small. This proves uniform tails assuming only bounded T, NOT harmonic tightness, bounded square-root reciprocal moment, bounded number of repeated bases or a fixed alphabet. All estimates effective given T0 and the inherited sieve constants.

Further: let A_B be the ordinary vertices whose full descendant tree has no charge from repeated bases r>B. In P\A_B choose non-A_B child if one exists to partition into paths. Starts with ordinary children have their own charge from r>B, all children in A_B; choose distinct q in A_B by unique supply. Then p+1>=2rq, p-1>=Bq and sum of reciprocal bounds for such paths <=2/B since F(A_B)<2 implies sum_(q in A_B)1/q<1. Other starts are mixed leaves s>=2B+1; by (C) their aggregate reciprocal path contribution tends uniformly to zero as B grows under T<=T0. Consequently the ordinary mass involving any high repeated-base charge vanishes uniformly, even if the repeated-base harmonic mass itself is not tight. This also extends the fixed-alphabet reduction for a family in which, after diagonal stabilization of statuses, only finitely many repeated odd bases persist: nonpersistent high charge contributes vanishing ordinary mass, and repeated prime powers of bases>B have unconditional reciprocal sum <=1/B.

By the earlier rational-prefix gap argument, (D) implies every sufficiently large-a member of such a family has arbitrarily many odd prime-power components below suitable finite cutoffs. Diagonal stabilization of component membership gives an infinite limit set of abundance 2 on any a-divergent subsequence. The limit cannot be finite because its finite component set would eventually occur together in actual n, whose odd abundance is strictly below2. Pairwise overlap of odd component values is unbounded in an infinite family (bounded pairwise overlap would make selections of a fixed number of small components injective into a finite set). As before, this is compactness, not exclusion of all infinite limiting sets. T not bounded universally by this proof.

## 3. Unconditional necessary growth when the minimum repeated base escapes

Let B=min R with R nonempty. Inherited mixed-leaf-frontier theorem: for every fixed integer K>=1 and B>=2^J_K, where J_K=max(408,(2^40 D_K)^2), the actual mixed leaves with c(s)>K have
 sum 1/(s-1) >=2^-38.
This used the source-free pure forest gap, reachability from 2, and the inherited sieve; no cap on R or T assumed. Combining with the new factorial weight bound gives, for K>=40,
 B>=2^J_K => T>(K+1)/8.
Indeed if T<=(K+1)/8, use (K+1)!>=((K+1)/e)^(K+1), e<3 (by integral of log x or the standard elementary factorial lower bound); successive terms have ratio <=1/8. Therefore
 2 sum_(j>K) T^j/j! <= (16/7)*(3/8)^(K+1) < 2^-38,
contradiction. This is an effective necessary bound, not a conditional assertion assuming T bounded. Along every UPN sequence with B->infty, necessarily T->infty.

In fact |R|/B^d->infty for EVERY fixed d>=0. If |R|<=C B^d for infinitely many members with B->infty, choose integer L>=max(2,ceil(d)+2), U=B^L. The elementary prime counting estimate pi(x)<=9x/log x (also in the inherited mixed-leaf proof) and partial summation give
 sum_(B<=r<=U, r prime) 1/(r-1)
 <= 2(pi(U)/U + integral_B^U pi(t)/t² dt)
 <=18/log U +18 log L.
For bases r>U the sum over R is <=|R|/U<=C/B². Thus T is bounded, contradicting T->infty. Quantitatively for fixed C,d choose K>=40 with (K+1)/8>18+18L+C; then B<2^J_K throughout the polynomial-cardinality subclass. This strengthens the earlier a/B^d->infty restriction for minimum-base escape by placing it directly on the number of repeated odd bases. It does not bound B universally or control families with a fixed small repeated base (including H2). Thus it is relevant to the upper count target R1.H2.R3.H2, not a solution of that node.

## 4. Verification and scope

Exact BigInt checker check.mjs commit 4643c14ae136c357f84905cb7f5a91b4c9db041c blob 8ccccfa26510b6de78ce2455e7c94eb924d2a3cf, exact readback. Ran twice with identical output:
{"forkProfiles":5036,"splitProfiles":5036,"positiveFork":109,"positiveSplit":90,"congruences":20144,"forkResiduals":29,"splitResiduals":7,"residualSearch":18144,"elementarySymmetric":3500,"smoothProfiles":0,"marginChecks":12,"factorialControls":81,"largeKControls":81}
The residual search solves the forced equality for Q in a finite small box; composite labels and k below proof thresholds are allowed. No full E/H2 witnesses. The smoothProfiles counter is zero because the first sampling rule did not select small subsets; we do not count that as tested. Separate exhaustive small-subset audit smooth-check.mjs commit 70a5bb9f8f811249e0613aff3800c175a15dd444 blob accfe7a21fb8a3e5b61c3a11bb5e3ed1f814d741 executed twice identically: {"subsets":64,"weights":256,"highComplexityTail":256}. All tests are finite arithmetic regressions, not proof of asymptotic inequalities or of the inherited analytic sieve. No local Lean or Lake executable. No new kernel, axiom or official checker verification, no official submission or new official node closed. All-size proofs above are mathematical; no general cap on costly three-row blocks, long bad excursions, T, repeated minimum or count. No completion percentage. Public exact sources: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; sibling same prefix R3.H1 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R3.H2 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R3.H1 ; merged PRs cited at top.
