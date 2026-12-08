# Simultaneous first-fork signatures and the Fermat-packet budget
2026-12-08 JST. M/C/O. Assigned H2 and original Erdős1052 remain open.

## Continuity
Start ledger af3b0d21a9669a5df0d34851c46a4c7310ce38b2 (1610707 chars) retrieved. Exact H2 b9ea54b770ec502f2dc5884bfa3e4178546b9985, source pointer 2af18641bc79b67323f67bc34727402349b5560e, workflow e8c2bf5f5e2a7ce6bd6531083cb1a30f0c694999, verification 50dea76ae05e8d2f84acc8d089d167c45a32c453 read. Both e parities and all original filters unchanged. Compared prior neutral-side-reverse-path 66bc26862187bb0074963ea41fe7933b21740357, side-denominator-translation 9ec9fbe3ea08e5d584deb47191af1a1c59c8085f, protected-three-cut 2b7de5a76a7196d3b747275cb5f22d0920c51d4f and targeted prior unit-core, child-decoding and leaf-budget records. New here is simultaneous use of ALL child signatures at the first fork and the LOCAL Fermat-packet mass cap, rather than a single path's off-path mass. Not archive-wide independent reproof or worldwide priority. Public https://www.erdosproblems.com/1052 and https://openproofnetwork.org/problems/erdos-1052/ checked open. No assumption about the number of Wieferich primes or any other conjecture used.

## 1. Local Fermat-packet budget
Exact E=(2^a+1)(5^e+1)prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p, a,e positive, ordinary primes distinct outside {2,5}. Ordinary valuation one gives disjoint complete rooted trees. Write a=2^k u, u odd,k>=3,b=2^k,T=k+1. The Fermat packet F=2^b+1 divides the binary source and F=2 mod3, 5-free. Hence one ordinary true root r0 dividing F is 2mod3; it supplies3 directly. There is exactly one supplier of3. All ordinary labels other than r0 and3 are 1mod3. Each row strictly below r0 (other than3) has h+w odd, where h=v2(p+1),w=v5(p+1). The exact order at r0 has 2-valuation k+1, so supplementary quadratic reciprocity implies r0=1 mod2^(k+2) and h_r0=1.

Let S0 be the complete tree of r0, H0=sum h, W0=sum w, K>=W0 any integer. Exact cancellation r0 F(S0)=2^H0 5^W0, and F(S0)<2 from E. Since r0<=2^b+1, **H0<=2^k+1**, independent of the odd part u and all other trees. For every collection of d disjoint child subtrees of r0 or one descendant, none containing3, choose one actual leaf per subtree. At most K chosen leaves have w>0. Other leaves 2^h-1 are prime, distinct h odd primes>=3 (h=2 would be3). For m=max(0,d-K), their h sum is at least 3+5+...+(2m+1)=m(m+2). Thus
 **m(m+2)<=H0<=2^k+1; d<=K+floor(sqrt(2^k+2))-1.**       (A)
No degree/depth/label bound assumed. The second inequality also holds d<=K since the floor term is positive.

## 2. First fork and finite rational prefix budget
At r0 disregard child3. If >=2 children remain, this is the first fork. If exactly one remains, follow that child downward until the first row having at least two children, or a leaf if none. A root with no other child has 3*5^w_*=1 mod2^T.

Before the first fork, root relation initializes R=A/B=1/(3*5^w_*) modulo 2^T. For a rational state 0<A<B odd coprime, B=3*5^j, let ell(A,B)=max(v2(A+B),v2(B-A)). A single unary row with adequate remaining precision has h=v2(A+B), h+w odd, and next state R'=(A+B)/(2^h5^w B) reduced. At the first fork the same formula applies to the PRODUCT of all its children, not to any individual child; at a leaf that product is 1. In every update 0<A'<B', v3(B')=1, B' divides B*5^w. Use formal states and allow stopping after any prefix, not requiring primality or matching the exact source. Total actual w (including root) <=K.

Define C_K = max over all such formal prefixes of S+ell(A,B), S=sum consumed h after r0. Include length-zero prefixes from every 0<=w_*<=K. C_K is finite. For zero-charge rows with fixed denominator B=3*5^j, A->oddpart(A+B) is first return to an odd representative under inverse doubling on the nonzero residues modulo B. A cycle has total height s=ord_B(2)=2 if j=0, 4*5^(j-1) otherwise. If all heights are odd, number of rows is even and unrolling gives (2^s-1)A=B sum 2^prefix_h, RHS divisible9 by alternation mod3 but LHS has v3=1 by LTE and gcd(A,3)=1, contradiction. Thus every allowed zero-cost run has height<s. Positive-charge events decrease remaining budget. All states finite (B<=3*5^K), zero-cost edges acyclic. This rederives the earlier neutral-path mechanism.

Quantitative: a pure run at spent cost j has height<rho(j)=ord_(3*5^j)(2); at most one pure run per spent j. Each positive event has h<=3j+2, for a distinct j in [0,K-1]. Thus S<=H_K=5^K+1+(3K^2+K)/2. Set L_K=ceil(log2(6*5^K)); ell<=L_K-1. Hence
 **C_K<=H_K+L_K-1.**                                           (B)
Exact dynamic programming cost(A,B,rem)=max(ell(A,B), h+cost(A',B',rem-w) over 0<=w<=rem,h+w odd) computes C_K via max over root charge split, terminates by acyclicity.

If T>C_K, remaining precision at every reached formal state exceeds ell, hence exceeds next h. The first fork MUST occur: with no branch the finite path ends at virtual child product1, implying 2^(T-S)|B-A, inconsistent with T>S+ell. Root-only-3 case similarly impossible. At root fork S=0,R=1/(3*5^w_*). At descendant fork the formal update at its row gives R=A/B=product of its d children modulo 2^t with t=T-S and d>=2. The formal prefix includes this last row (without assuming the product prime). Thus
 **t>=T-C_K+ell(A,B)>ell(A,B)>=2.**                             (C)
All children are ordinary 3-free and their subtrees disjoint within S0. S0 finite, so no infinite path assumption.

## 3. Simultaneous signed-neutral theorem, no Wieferich hypothesis
At this first fork define J_i=product of all its other children (exclude3 throughout if at root), d>=2. Suppose all J_i are congruent +1 or -1 mod2^t. Then (product children)^(d-1)=prod_i J_i, so R^(d-1)=+/-1 mod2^t. For an odd rational R define s(R)=+/-R congruent1mod4. It is multiplicative, v2(s(R)-1)=ell(A,B), and LTE gives
 v2(s(R)^m-1)=ell+v2(m), m>=1.
Therefore the signed order condition is EXACTLY
 **2^(t-ell) divides d-1**, hence **d>=1+2^(T-C_K)**.            (D)
This uses all sibling products simultaneously, not a condition along one chosen path. In particular at k>=max(3,2C_K,2ceil(log2(K+1))) the lower bound is >=1+2*2^(k/2), whereas (A) requires d<=K+sqrt(2^k+2)-1. Since 2^(k/2)>=K+1, contradiction. Equivalently every such sufficiently high k has a first fork and at least one actual sibling product J_i neither +1 nor -1 modulo its remaining precision t>=k+1-C_K+ell. No restriction on any other sibling labels, branching, actual Wieferich primes, oddpart u or full a. Under the signed-neutral first-fork hypothesis, k is bounded by max(3,2C_K,2ceil(log2(K+1)))-1 (or k<=2 outside high-dyadic domain). Replacing C_K by (B) makes a completely explicit elementary bound in K. Combining (A),(D) with integer powers gives exact tighter necessary exclusions. At K=0 even k=3 excluded: C0=2, d>=1+2^(k-1), m=d and m(m+2)>2^k+1 for k>=3. None of these claims bounds k when a nonneutral signature actually occurs.

## 4. General signed five-power signatures: exact joint cost constraint
For every actual child choose sign eps_i and least nonnegative v_i with J_i=eps_i 5^v_i mod2^t; these exist uniquely at t>=3 since 5 generates the subgroup 1mod4, order2^(t-2). Let V=sum_i v_i, m=d-1, lambda the least nonnegative log_5(s(R)) modulo2^(t-2). By the same product identity,
 **R^m=(prod eps_i)5^V mod2^t**, **V=m lambda mod2^(t-2)**.
As t>ell, lambda!=0 and v2(lambda)=ell-2. In the large-k range excluded by (A),(D), m<2^(T-C_K)<=2^(t-ell) by (A). Consequently V>0 and
 **v2(V)=ell-2+v2(d-1)**, **V>=2^(ell-2+v2(d-1))**.
This constrains the virtual cost on the entire first fork without assuming it bounded. No actual five-charge interpretation of V is used.

Also the integer A^m-eps B^m 5^V is nonzero, because 3|B,3 not dividing A. It is divisible by2^t and absolute value<2 B^m5^V. Thus
 **t<1+(d-1)log2 B+V log2 5**, 
 **V>(T-C_K+ell-1-(d-1)log2 B)/log2 5**.
For fixed K and bounded arity d the TOTAL least virtual cost and at least one child cost grow at least linearly in k. If d may grow, this inequality does not force all costs large. The actual local mass budget bounds d by order2^(k/2), not uniformly. No proof that nonneutral J_i are impossible, nor that actual Wieferich side primes are absent. New theorem bypasses them for the signed-neutral first-fork subfamily rather than solving the previous general case.

## 5. Actual exact regression
Local standard-library Python audit.py executed twice and cmp identical. Recursive DP and separate iterative state-dominance traversal agree for K=0..12, C_K=2,6,8,11,14,21,38,42,52,72,103,109,113, total recursive memo states17432. Last k not excluded by (A),(D) and all k>=explicit cutoff proved impossible: 2,9,14,20,26,40,74,82,102,142,204,216,224 respectively. These are upper bounds under signed-neutral hypothesis, not existence claims. 10000 exact signed-order checks,5917 synthetic simultaneous forks,10000 general virtual shifts,2131 zero-charge parity checks. No genuine high-dyadic E/H2 witnesses. Finite controls verify algebra, not proof by testing. SHA256 audit c846947526de7e09f28c2071a45a1e9d2c04bffb0f02f56403fc543ea84a84ce, Git blob 0eadf84ca7878b507ec43b46c009cfa911865f6e; output SHA256 6f3c587dcebd3b8002fbed0e024bef377f42f2ac8aeaaefd5ce15de5b9169b8b, Git blob e41b9052a891da302074a7e1e064d345a67fe6c7. Local Lean/lake absent, no kernel/axiom/official checker claim, no active import edits. No official submission, role/lease, automation or old-repository operation. Fixed-e general finiteness, uniform k and oddpart u, and H2 remain OPEN. Next use the forced nontrivial virtual cost and actual recursive side-product structure with the LOCAL Fermat packet budget; no assumption that all first forks have bounded arity or signed-neutral products.
