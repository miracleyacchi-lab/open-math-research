# Erdős 1052 — reverse deterministic mixed-ray irrationality and effective one-high-chain cap

2026-12-02 JST. M = mathematical proof; C = exact regression/finite certificate; O = open. **Original H2 absolute upper bound is not proved.** This extends the previous `mixed_ray_limit_20261202` theorem from finite-component root product R<=10000 to arbitrary R. No depth, size, valuation or total-transfer cap is used in the irrationality theorem. The resulting effective exponent cap for a fixed high-chain cutoff is conditional on the stated structural condition, not universal H2.

## 0. Provenance

Start-of-turn live shared-ledger fetch returned HTTP 429 (`haproxy queue timeout`), so current concurrent changes and global novelty are unconfirmed. Last retrieved index and ledger blobs in the conversation were 9f2b67a992aa5ffe9f874c499fa78db58c0702fc and 712acf203d3d0911fb9752bed7880e770dab355e; these are not asserted current. Exact H2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and pinned parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 remain unchanged. Read the complete previous mixed-ray proof and checked its 8 SHA256SUMS entries successfully, but did not repeat its full computation this turn. Its former R<=10000 finite-state exclusion is not counted again. The new argument does not rely on the previous DAG computation or on any external unverified theorem about primes. No official submission, assignment, lease, beat or note change.

## 1. Irrationality theorem for all finite multiplier prime supports (M)

Let S be any finite set of primes. Suppose p_0,p_1,... are strictly increasing primes and

    p_(i+1) = M_(i+1) p_i - 1,
    M_(i+1)>=2, every prime factor of M_(i+1) belongs to S.

Then the convergent product prod_(i>=0)(1+1/p_i) is irrational. The original forest application is S={2,5}, with M always even, but the theorem itself does not need this restriction.

Proof. Since M>=2, p_(i+1)-1>=2(p_i-1); after a finite prefix, p_i>max(S) and p_i>2. The infinite product converges to a positive finite value. Let J be the subset of S whose primes occur in infinitely many multipliers. J is nonempty, since the infinite sequence M>=2 uses a finite set S. Delete a finite initial segment after the last occurrence of all primes in S\J and after the labels exceed max(S). Relabel the remaining sequence starting at p_0. The product is rational if and only if its tail is rational, because the deleted finite product is nonzero rational. Now all M use J and each prime of J divides the multipliers infinitely often.

Put B_0=1, B_n=prod_(j=1)^n M_j and s_0=sum_(j>=1) 1/B_j. The sum is in (0,1] since B_j>=2^j. The recurrence gives exactly

    p_n/B_n = p_0-sum_(j=1)^n 1/B_j,
    prod_(i=0)^n(1+1/p_i)=(p_0+1) B_n/p_n.

Consequently the infinite product is (p_0+1)/(p_0-s_0). If it were rational, write p_0-s_0=U/D>0 in lowest terms, U,D positive integers. For each n put

    s_n=sum_(j>n) B_n/B_j = p_n-U*B_n/D in (0,1].

Define D_J=prod_(q in J) q^v_q(D), and d=D/D_J, so gcd(d,prod J)=1. As v_q(B_n)->infinity for every q in J, there is n_0 such that D_J*prod(J) divides B_n for every n>=n_0. Set A_n=U*B_n/D_J and r_n=d*p_n-A_n=d*s_n. For n>=n_0,

    A_n is an integer divisible by all primes in J,
    r_n is an integer in {1,...,d},
    gcd(r_n,prod J)=1.

The coprimality uses prime p_n>max(J) and gcd(d,prod J)=1, not any distributional assumption about primes. This is the missing restriction in the earlier finite-state approach. Since A_(n+1)=M_(n+1) A_n, exact subtraction gives

    r_(n+1)+d=M_(n+1)*r_n.

Define strip_J(z)=z/prod_(q in J) q^v_q(z). Every M_(n+1) has only J-prime factors and r_n has none. Therefore

    r_n=strip_J(r_(n+1)+d),
    M_(n+1)=(r_(n+1)+d)/r_n.                          (1)

The *predecessor* of every tail state is uniquely determined. No forward determinism is assumed. Let V be the nonempty finite set of residues r_n occurring infinitely often. All sufficiently late states belong to V. The predecessor map f on V defined by (1) maps V into itself: if r occurs infinitely often, its unique predecessor also occurs infinitely often. It is surjective: each v in V occurs infinitely often and some successor w in V occurs after v infinitely often, so f(w)=v. Hence f is a permutation of V. On the sufficiently late tail, forward motion is the unique inverse f^(-1), so the residues are periodic. Formula (1) shows that the actual multipliers, not merely their residues modulo some auxiliary modulus, are periodic as well.

Take a starting prime p on this periodic tail. A full period of the recurrence is the affine map x -> C*x-E with C=product of the multipliers in the period, E a positive integer. All prime factors of C belong to J. Since p>max(J), gcd(C,p)=1, so the map is a permutation of Z/pZ. Some positive iterate returns the residue 0 (the starting p) to 0, after at most p full periods. The resulting actual label is a strictly larger prime divisible by p, a contradiction. This proves the theorem. The proof also covers J={2}, d=1, and arbitrary rational product, not only target 2. No assertion of primality from modular tests occurs.

## 2. Entire one-infinite-component, finite-leaf limit excluded (M)

Use ordinary primes p!=2,5 and the intrinsic forest where the children of p are the ordinary prime factors of p+1, each occurring to exponent one. Each vertex has at most one parent; every ordinary child occurs in the forest; p+1=2^h5^t prod(children), h>=1,t>=0. This applies to pointwise limits of actual solution supports. Every vertex has a finite downward closure (labels decrease). Every connected component has a leaf. If the forest has finitely many leaves, its number of components is finite and its number of branching vertices is at most L-1: apply finite-tree leaf counting to a finite union of complete downward closures of branching vertices. Any infinite connected component has an infinite upward parent path and eventually no branches. If there is precisely one infinite connected component, its complement outside such an eventual unary ray is finite (the other components are finite and there are finitely many branch points; all descendants of the ray start are finite). Its product is nonzero rational. By Section 1 with J subset {2,5}, the unary ray product is irrational. Multiplying by the finite rational factor cannot give a rational total.

Thus for arbitrary fixed or varying a,e,X, whenever a pointwise limiting ordinary forest has rational product >1 and is infinite, it must have either infinitely many leaves or at least two infinite connected components. This removes the former R<=10000 restriction entirely. It does NOT show that the product of two individually irrational ray products is irrational.

Apply to divergent sequences of original H2: if X is bounded take a constant-X subsequence; Y=floor(X log2 5) is fixed, e bounded by the earlier fixed-X argument. Binary support limit has rational product 5^X/2^Y>1. If X tends to infinity, then e tends to infinity and total ordinary support limit has product 2. The uniform reciprocal tail estimate from the previous report justifies these limits. In both cases a finite nonempty complete ordinary forest has product 2^H5^T/R with reduced denominator R>1 composed of ordinary primes (telescoping); the empty forest has product 1. Neither target is possible for a finite limit. The new theorem rules out a finite-leaf limit with precisely one infinite connected component in both regimes, independent of its other root product R and of the number of mixed vertices.

## 3. Effective positive gap below a rational target for forests with one high chain (M)

Let B>=3 be a fixed integer, and let T>1 be a rational target. Consider finite complete ordinary forests with distinct primes, at most one parent, and squarefree ordinary factors in each successor, for which all vertices with label>B are pairwise comparable in the ancestor order. Only forests with F(P)=prod(1+1/p)<T are considered. Then there is a computable rational delta(B,T)>0 such that T-F(P)>=delta(B,T). This theorem does not need a bound on the number of vertices, the multiplier exponents, or the roots. It even permits exact equality F(P)=T for forests outside the strict inequality class; equality is never included in the search tree.

Construct the following finitely branching prefix tree. Enumerate all subsets of ordinary primes <=B, retaining exactly complete downward-closed unique-parent forests with product <T. The empty prefix is allowed. A prefix has its set of unused roots (vertices with no parent within the prefix), and last high label p if one has appeared. All high labels in an actual forest can be enumerated increasingly: if high labels are comparable, each next high label is the immediate parent of the preceding high label, since any intermediate ancestor would also be high. Additional children must be unused low roots. If there is no previous high label, a new high label can have any subset of the current unused roots as its complete ordinary child set, including empty subset (a new leaf). Otherwise that child set must include the last high label. Ordinary children cannot be supplied twice. These conditions can be tested by integer factorization of q+1 and primality of q, or by generating q=2^h5^t times the chosen child product minus one.

At a prefix with product F<T, put g=T-F>0. For any extension whose first new high vertex has label q, the subsequent high chain has growth q_next>=2q-1. The finite chain product starting from q is at most (q+1)/(q-1): indeed (v+1)/v <= [p/(p-1)]*[(v-1)/v] whenever v>=2p-1, so consecutive bounds telescope. Thus if the first new q satisfies q>1+4F/g, its entire extension satisfies

    F_final <= F*(q+1)/(q-1) = F + 2F/(q-1) < F+g/2,
    T-F_final > g/2.

It is therefore sufficient to include only child labels q<=floor(1+4F/g), q>max(B,p) (q>B if no previous high vertex), with valid complete children and F*(1+1/q)<T. The branching is finite at each node. A finite complete forest below T is either a visited prefix or is pruned at its first excessive q (then it stays at least half the gap of the preceding visited prefix below T).

This tree is finite. Otherwise König's infinity lemma gives an infinite branch. Along that branch, high labels strictly increase and products increase to L<=T. If L<T, the bound 1+4F/(T-F)<=1+4T/(T-L) would bound all those infinitely many labels, impossible. Therefore L=T. There are only finitely many low vertices; each time an additional low root is attached to the high chain, a previously unused low root is permanently consumed. Hence after finitely many attachments every new vertex has exactly one ordinary child (the preceding high vertex). Its multiplier is 2^h5^t. The limit product of the branch is a finite nonzero rational factor times a unary prime ray product. By Section 1 it is irrational, contradicting L=T. This establishes termination for every B,T, not just experimentally tested cutoffs.

Compute the minimum g over the entire finite tree and set delta=min(g)/2. This is strictly positive rational (at least the empty prefix is present). Every finite forest in the class either has its own gap >=2delta, or is pruned after a visited prefix and has gap >delta. This gives the claimed effective gap. For a large B or target with a small separation, the terminating algorithm may require prohibitively many operations; no resource-independent complexity estimate is claimed. The finite regression implementation explicitly aborts with OPEN on a resource cap and does not call such an abort a certificate.

## 4. Explicitly computable uniform a cap for fixed high cutoff B (M)

Let n=2^a5^e prod_(p in P)p be an actual positive original H2 balance, and suppose all ordinary vertices >B are pairwise comparable in the complete two-source forest. In particular either there are no such vertices or they lie on one high chain in one component. We do NOT impose any upper bound on X,e,a,local charges, or leaf count in addition to this structural condition.

From exact balance, F(P)=2/((1+2^-a)(1+5^-e))<2. Section 3 gives delta_0=delta(B,2)>0. Choose an integer L>=1 with 6*2^-L<delta_0. If a,e>=L, then

    2-F(P) <= 2*(2^-a+5^-e+2^-a5^-e) <= 6*2^-L <delta_0,

contradiction. Hence either a<L, or e<L. In the latter case X<=e<L. For every integer 1<=x<L put y=bit_length(5^x)-1 and T_x=5^x/2^y in (1,2). The complete binary forest D2 inherits high comparability, and

    F(D2)=T_X/(1+2^-a)<T_X,
    T_X-F(D2)<2*2^-a.

Here X>=1 follows from T_X=(1+2^-a)F(D2)>1. For each x compute delta_x=delta(B,T_x)>0 by Section 3. If L=1 there is no such x and the class is empty. Otherwise choose A>=L with 2*2^-A<min_(1<=x<L) delta_x. Then every actual solution in the class has a<A. This is a computable cap on a with no *separate* transfer or five-exponent bound. It generalizes the previous fixed-transfer, single-high-ray separation mechanism to arbitrary mixed charges and unbounded transfer. It does not establish that some fixed B works for all H2 solutions.

Consequently if a_i->infinity along actual H2 solutions, for every fixed B all sufficiently late solutions have two incomparable ordinary vertices >B. This also holds in the unbounded-X case. It is a necessary consequence of the cap, not a contradiction by itself.

## 5. Exact independent verification (C)

`audit.py` uses rational arithmetic, forward smooth multipliers and exact trial primality; `verify.py` independently builds predecessor graphs via repeated division and enumerates candidate integer labels directly. No SymPy or probabilistic primality assumptions. The following checks ran:

* 17,280 rational-tail normalization states (12,711 have labels coprime to the multiplier support), including denominators with nontrivial smooth parts and supports {2}, {2,5}, {2,3,7}. These are deliberately relaxed arithmetic models, not infinite prime sequences.
* 270,385 states and 270,385 edges in exact reverse-remainder graphs for d<=2000 coprime to 10, independent forward/reverse edge enumeration agrees. 2,255 cycles, independently counted by zero-indegree deletion; 15,785 modular return checks for the associated periodic affine maps. The cycles (including those at d=1219) are NOT admissible infinite prime paths; the universal argument proves the periodic-compositeness obstruction for every d.
* 16 examples of the gap search: B in {3,7,13,19}, T in {2,5/4,25/16,125/64}; 238 visited prefixes, 138 edges, independent direct integer enumeration agrees on every row's counts and exact gap. For B=19, delta(B,2)>=1897/165737 and e>=41 implies a<=7. These are examples of the general algorithm, not a claim to exhaust all B or an independently new parity class.

Both programs use only Python standard library. Execute `python audit.py > verification.json`, `python verify.py > independent.json` or `bash RUN.sh` to reproduce. General results are mathematical proofs; the finite checks verify algebra and algorithm implementations but do not substitute for those proofs. Lean/lake not available; no new Lean kernel acceptance or axiom audit. No paper-wide novelty claimed.

## 6. Open cases and scope (O)

The previous one-ray finite-component root-product cutoff is entirely removed. The genuinely remaining limit cases are: infinitely many leaves, or at least two infinite connected components. In particular the product of several irrational prime-ray products could in principle be rational; Section 1 alone does not contradict it. No general theorem forces high comparability for any fixed B across all actual H2 solutions. We have not bounded a over arbitrary ordinary forests or ruled out all divergent exact solutions. The finite-prime-support irrationality theorem is independent of the preceding R<=10000 computation; its application uses only the original exact balance and previously established uniform tail estimates. The absolute upper bound of original H2 remains open. No official submission or assignment change.
