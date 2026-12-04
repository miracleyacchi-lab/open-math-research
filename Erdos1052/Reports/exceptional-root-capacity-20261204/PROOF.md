# Exceptional binary root: exact 2-adic leaf capacity (2026-12-04)

Status M/C/P/O. Original target unchanged, exact saved H2 blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Start ledger 95d62db2be7f3f241cd6d6654deb8997f2706733. Reviewed source pointer, verification/workflow, active imports and recent dense-antichain, recurrent-path, high-dyadic and signed-cut results. No archival reproof or priority claim. This proof does not solve H2.

## Exact supplier and order
Use the exact equation
(2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p,
where P is a finite set of distinct primes outside {2,5}. Ordinary prime valuations give unique supply. Children of p are the distinct ordinary factors of p+1, strictly smaller than p. Roots are ordinary factors of either source. Write h=v2(p+1), w=v5(p+1), X=v5(2^a+1)+sum_D2 w, Y=sum_D5 h; X<=e, Y<=a. Cancellation gives F(D2)=(5^X/2^Y)/(1+2^-a)>1 and F(D5)=2/((5^X/2^Y)(1+5^-e))>1, hence 2^Y<5^X<2^(Y+1).

Suppose 4|a, k=v2(a)>=2. The binary source is 5-coprime and 2 mod 3. It has a prime root p3=2 mod 3; p3 supplies 3, so exact uniqueness shows 3 is a direct leaf child of p3, no other prime outside {2,5,3} is 2 mod 3, and e is even. This is the previously known exceptional supplier, not a new result.

For every ordinary binary root p, o=ord_p(2) divides 2a but not a, so v2(o)=k+1. In F_p, z=2^(o/8) has order 8; z^4=-1 and (z-z^3)^2=2. Fermat applied to this nonzero square root gives o|(p-1)/2. Therefore 2^(k+2)|(p-1), h(p)=1. No constraint on oddpart(a), root count, leaf count or vertex size.

## Exact local reduction
Write p3+1=2*3*5^w0 prod_C q, where C is the set of all direct ordinary children other than 3. The order constraint gives 3*5^w0 prod_C q=1 mod 2^(k+1). Fix T>=3, k+1>=T. If every nonleaf child in C has h>=T, then all children with h>=T can be discarded up to sign (q=-1 mod 2^T), even if arbitrarily numerous or charged. The remaining low children are distinct leaves q=2^h5^w-1 outside {2,3,5}; h+w is odd by mod 3, and w=0 requires odd prime h>=3. Let W_T=w0+sum_(low leaves) w. W_T<=X, but only W_T is needed.

In G=(Z/2^T)^*/{+1,-1}, take the unique canonical representative c(q)=1 mod 4. Canonical multiplication is a homomorphism. 5 generates this group of order 2^(T-2): v2(5^(2^j)-1)=j+2 by induction (the next doubling factor is 2 mod 4). Put b=-log_5 c(3). Necessary condition:
w0+sum_low log_5 c(2^h5^w-1)=b mod 2^(T-2).
For h>=2 the canonical leaf unit is 1-2^h5^w, congruent 1 mod 2^h, so its log is divisible by 2^(h-2). For h=1 the canonical unit is 1 mod 4, so group it with h=2. Distinct low pairs may each be selected at most once. This relaxation need not give prime roots or exact E.

## All-size certified exclusions
For fixed B,T with W_T<=B, enumerate 1<=h<T,0<=w<=B and retain parity, prime-exponent and sound compositeness-filter survivors. Trial proper divisors, Fermat witnesses, and strong Fermat witnesses only reject composites; passing is NOT used as primality evidence. Both independent candidate filters agree here.
Initial residual table d=b-w0 mod 2^(T-2) has minimum cost w0 over 0<=w0<=B. Process g=max(2,h) in ascending order. At group g the residual and shifts are divided by 2^(g-2); modulus 2^(T-g). For each leaf use a 0/1 update (omit/include once), subtract its shifted log and add w, keeping minimum cost per residual and discarding costs>B. After group g all future shifts are even; discard odd residuals and divide even residuals by two. Induction proves every actual subset within budget survives until the last group. Independent replay instead uses full canonical products modulo 2^T, direct 0/1 updates and tests product=1 mod 2^(g+1) after g. No discrete logs in that replay. Identical terminal empty states and layer sizes:
B,T,eligible leaves,peak states,implied cap on k
16,27,56,1460,25
24,33,73,13953,31
36,43,95,183595,41
40,44,106,372919,42
48,48,130,1553761,46.
For each row the conclusion is k<=T-2 if W_T<=B and no nonleaf child has h<T. Applies to ALL k, not a finite a search; if a=2^k then a<=2^(T-2), otherwise odd part uncontrolled. Original H2 allows k>=2 only at k=20,24 or k>=33, so B24 leaves only 20 or 24 under this additional condition. Nonempty relaxed control (B,T)=(36,40) has minimum cost 33, not a solution.

## Pure low leaves: unbounded other charge
If every child of p3 other than 3 with h<T is a pure Mersenne leaf, enumerate S_T: prime h in [3,T) whose labels pass the compositeness filters. For every subset U, r_U=(-log_5 c(3)-sum_U log_5 c(2^h-1)) mod 2^(T-2) is the unique w0 residue. Define L(T)=min r_U. Actual w0>=L(T), regardless of high child number, shape and charge, or total X. This is computable for every T. The verifier enumerates every subset, independently multiplies the actual leaf residues and checks 5^r_U c(3 prod_U q)=1 mod 2^T; uniqueness of log validates each residue. Results T:L(T): 21:7485, 23:40253, 27:68243, 29:2523795, 33:25788341, 34:25788341, 40:416174429, 48:132092658323, 64:25354590262677107; JSON extends through 256, 5632 subset congruences.
Thus the ENTIRE original-H2 4|a class with w0<=7484 and all other direct children of height <21 pure leaves is impossible: k>=20 by parent H2, but k<=19 by T=21. No bound on X outside this root is required. For X<=7484 this includes the star with only pure leaves beside 3. The needed local condition is not proved for all roots. At a=2^k,k>=3, 5^X<2^(a+1) and log2(5)>9/4 imply w0<=X<a/2=2^(k-1). Thus T=k+1 fixes w0 as an integer among at most 2^pi(k+1) residues in the pure-low class; no proof none survive for arbitrary w0.

Separate greedy check for w0<=16384: C=+/-3*5^w0 never equals 1, even after multiplying by 1-2^h. Distinct increasing pure heights force the next smallest remaining h<T to equal v2(C-1) by reduction modulo 2^(h+1). Multiply by 1-2^h, continue; valuation strictly increases. If next forced h<T is not an odd prime >=3, impossible. All 32770 sign/charge pairs stop with a forbidden h<=22, at most 5 accepted steps; no guard tripped. Confirms pure exclusion mod 2^23 for that range, not termination at arbitrary charge.

## Prime-only star-stem constraint
An actual uncharged binary tree consists of a center p0 with any positive number r of distinct pure Mersenne leaf children q_i=2^h_i-1, center multiplier 2^g (g>=1), and d consecutive unary multiplier-2 parents p_j=2 p_(j-1)-1 up to its root. No cap on r,g,d or leaf sizes. Write H=min h_i. For each leaf q, q|p0+1 and p_j=1+2^j(p0-1)=1-2^(j+1) mod q. At j=h_i-1 a later prime >q would be divisible by q. Thus d<=H-2. If g>=2 then v2(p0-1)=1; if g=1, even r gives v2(p0-1)=H+1 by unique least term of prod(1-2^h_i), odd r gives 2 because each leaf is 3 mod 4. Add d for the final parent. The exact root order k+2<=v2(p_d-1) gives H>=ceil((k+3)/2), strengthened to H>=k+2 for odd r and H>=k+3 for g>=2. A pure Mersenne leaf cannot itself be such a root. This is independent of total transfer X.

For a chain from q with each parent t>=2q-1, (t+1)/(t-1)<=q/(q-1). Backwards induction bounds its abundance by (q+1)/(q-1). Every vertex lies on a leaf-to-root path; overcounting safe since every factor>1. Distinct leaves across disjoint actual pure star-stem trees therefore give F(A)<=prod_(distinct h>=H0)(1-2^(1-h))^-1 <= 1/(1-2^(2-H0)), H0=ceil((k+3)/2)>=3, using prod(1-x)>=1-sum x and a geometric tail. F(A)->1 uniformly as k->infinity even with arbitrarily many such trees/leaves. If F(A)>=1+delta>1 then k<=1+2 log2((1+delta)/delta). No proof of positive surplus concentration in these trees.

## Scope and execution
No bound on a for all solutions, X, unrestricted nonleaf children, or odd parts of a. Bounded-X unrestricted internal structures and unbounded-X growing local charges remain. No progress percentage increase. This uses actual prime labels and source order to close shape classes with unbounded size, not merely stronger numerical lower bounds.
Both full DP JSON outputs were emitted and parsed, layer-by-layer equal. Aggregate shell reached 120s timeout after outputs; do not claim complete aggregate exit success or full repeated run. Separate replay of B16,24,36 and nonempty control passed; pure-residue replay byte-identical. Lean helpers only, local Lean unavailable; new verification needs exact CI. No official checker, submission, role/lease change, or old-repository write.
