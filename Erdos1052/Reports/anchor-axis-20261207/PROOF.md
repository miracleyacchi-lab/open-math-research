# Anchor-reserved active divisors and invisible Fermat-root descent (2026-12-07 JST)

Paper-level conditional advances, not H2. Exact target blob b9ea54b770ec502f2dc5884bfa3e4178546b9985, all original filters unchanged. Starting ledger b57c71985d5cb844938a5ca301193bc200bd1314. Reviewed the target, workflow/verification/source pointer, binary-derivative-visibility, anchor-visibility-budget, prime-axis-lock and targeted ledger material. Not an archive-wide reproof.

## Setup

Exact E: (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod P; a>=1,e>=41, 8 not dividing e, P distinct ordinary primes outside 2,5. Unique ordinary supply gives disjoint intrinsic complete prime forests D2,D5. H=sum v2(p+1), W=sum v5(p+1), H(P)=a, c=v5(2^a+1)<=2, X=c+W(D2), Y=H(D5), H(D2)=a-Y. In each subtree root p let H_p be its H and C_p=sum_child Z_q. Binary derivative excess Z_p=sum_v h_v(F(path_v)-1), where h_v=v2(v+1), F(S)=prod(1+1/p), obeys Z_p=C_p+(H_p+C_p)/p. Hence p Z_p integer by unique child supply. Invisible iff Z_p integral; global reduced Z=L/Q has Q exactly the product of visible true-root labels, by coprimality. Inherited anchor estimates: 3-free complete forest Z<183/100, 3,7-free Z<89/100, any forest Z<11/2. Thus every invisible root contains 3 or 7, and at most two disjoint invisible roots exist. These are previous paper inputs, not newly full Lean proofs.

## 1. Composite odd part bound without e,X or forest complexity cap

B=3 bit_length(100Q), a=b*u, b=2^v2(a), u odd. **For every even a, if u composite then a<=B^2.**

Suppose a>B^2 and u=r*t with r the smallest prime factor, 3<=r<=t. d=b*t satisfies b<d<a and a<=d^2, so d>B. Both d,a active (a/d odd). For n=d or a, every ordinary factor of 2^n+1 is a true binary root; its half-order divides n with odd quotient. If no invisible root has exact half-order n, each invisible factor has half-order <=n/3, hence prime <=2*2^(n/3). At most two invisible factors, visible product<=Q, direct 5-power<=25, give 2^n+1<=100Q*2^(2n/3). This contradicts 2^n>(100Q)^3. Hence distinct invisible roots of half-orders d and a are forced.

If b>=4, base 2^b+1 is 2 mod3 and 2 mod5, divides full source and has an ordinary true-root factor congruent2 mod3. This factor supplies3 and has half-order dividing b. Consequently neither of the two forced invisible roots can contain3, even if the base root is visible. Each needs7, impossible.

If b=2, write d=2t, t odd. Signed factors A_±=2^t±2^((t+1)/2)+1 are coprime (odd, difference a power of2), multiply to2^d+1, and each>=2^(t-1)>25Q. Indeed L=bit_length(100Q)>=7 and d>3L imply t-1>=L. Each signed factor must contain an invisible true root, both with half-order<=d. The forced half-order-a invisible would be third. Contradiction. Thus u composite is excluded at a>B². No assertion that Q is bounded.

## 2. Source classification for a>A(Q)=max(4096,Q,B²)

Inherited odd-a and odd-e bounds from binary-derivative-visibility force a,e even, and prior anchor-visibility-budget gives e<max(4096,Q). All half-order-a primes are >=2a+1>Q, hence invisible. By section1 u=1 or odd prime.

* u=1: a=b>=4; every ordinary source prime has half-order a, so source 2^a+1 is squarefree with at most two prime factors, all invisible. If 7 in D5 at most one binary invisible root, so source prime.
* b=2,u=r odd prime: r>5, only nonprimitive factor is 5 with valuation1 (direct valuation formula); both signed factors exceed25Q. Each has exactly one ordinary prime factor, invisible, of half-order a. The ordinary parts of the two signed factors are primes. Their trees consume3 and7 separately. Thus 7 not in D5 and e not2mod4.
* b>=4,u=r odd prime: coprime squarefree base2^b+1 and quotient J=(2^a+1)/(2^b+1); all J factors have half-order a because active divisors only b,a. Base reserves3; every J factor invisible and needs7. Hence J prime. If 2b+1>Q all base roots invisible too, so base is a single Fermat prime. If 7 in D5 the whole case impossible. If e=2mod4 then 13|5^e+1 and 7|13+1, hence 7 in D5. Do not assume this for e=4mod8.

## 3. Stronger special threshold and transfer residue

If 7 in D5 and a>max(64,Q), at most one invisible binary root. Odd a makes 3 a singleton visible true root and all other binary roots visible, impossible since 2^a+1>Q. For a=2s, s odd, both signed factors >25Q: s>=33 and 2^(s-1)>50s by doubling induction from s=10. Needs two invisibles, impossible. Thus 4|a. For u>1 base reserves3, all quotient roots visible (7 five-side), so quotient<=Q. But quotient>2^(a-b-1)>=2^(a/2-1)>a>Q (a even>=66, elementary doubling induction). Thus u=1 and all roots half-order a>Q/2, so only one invisible prime p=2^a+1.

Its direct child3 has Z3=2/3; other child trees avoid3,7, giving C_p<2/3+89/100. Since H_p=a-Y<=a, Z_p<2/3+89/100+(a+2)/(2^a+1)<2 for a>=4. The positive integer Z_p=1. Recurrence gives (p+1)C_p=(p+1)-(H_p+1). Every child contribution after multiplication is even, so H_p+1 even, Y odd. Write a=2^t. If t even then 3|a-1 and 9|p+1, prohibited by unique ordinary supply. Thus t odd, a=2mod6, p+1=6mod9. Mod3 only direct child3 contributes: 2(p+1)/3=1mod3. Hence -(H_p+1)=1mod3, H_p+1=2mod3, Y=1mod3. Together **Y=1mod6**. Consequently **7 in D5 and Y not1mod6 imply a<=max(64,Q)**. This excludes the entire corresponding bounded-Q fixed-transfer escape, not all fixed e. For bounded-Q a-divergence e bounded by prior joint theorem, so take fixed-e subsequence with intrinsic D5 and Y fixed.

## 4. Exact denominator jump under Fermat descent

For ANY invisible unique binary Fermat root p=2^a+1, a=2^t>=4, Z_p=k in{1,...,5}, recurrence gives C_p=k-(H_p+k)/(p+1). Reduced denominator of C_p is (p+1)/gcd(p+1,H_p+k); also exactly product visible child primes. p+1 has v2=1,v5=0, and 3 a direct visible singleton. At most one invisible child, anchored at7; denote its label r, or r=1. Then gcd(p+1,H_p+k)=2r<=a+5.

The exact unitary-perfect descent n'=n/(2p) replaces (a,P) by (a-1,P minus {p}); left-side ratio is (2^a+1)(p+1)/(2^(a-1)+1)=2p, equal to right-side ratio. This asserts E, not automatic preservation of every literal H2 filter. Its binary roots are old children of p; D5 unchanged. Coprime denominator poles yield **Q'=Q*(2^(a-1)+1)/r >= 2Q*(2^(a-1)+1)/(a+5)**. If 7 in D5 then r=1 and exact Q'=Q*(2^(a-1)+1). Also Z-Z'=(a-Y+k)/(2^a+2). At fixed e, Y fixed and k bounded, hence 2^a(Z-Z') diverges as a diverges. Therefore prime-source descent does not preserve a bounded-Q assumption, nor yield a fixed-constant O(2^-a) difference for Z. This blocks an otherwise tempting use of bounded-Q odd-a exclusion on the descended family.

## Scope/status

The preceding paper-level inputs are indispensable. No unrestricted Q, a, e or X bound, no H2 proof, no progress-percentage increase. Remaining bounded-Q cases: pure dyadic source with one/two factors, signed two-prime source, base times primitive prime; with 7 five-side only single Fermat prime and Y=1mod6. All unbounded-Q families remain open. Exact finite regressions independently check arithmetic and prior anchor constants; not proof by enumeration and no H2 witnesses. Four arithmetic Lean candidates only; no official checker/submission, role/lease/old-repo mutation. See verification.json and local full archive.