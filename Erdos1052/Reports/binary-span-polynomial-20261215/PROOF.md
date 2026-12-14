# Binary-span rigidity and effective polynomial source-exponent bounds (2026-12-15 JST)

Status: elementary paper proof and executed finite arithmetic regressions. No new official node closed. No unconditional bound on a, L, K or odd charge. No Lean/kernel/axiom verification or submission. The result strengthens the explicit dependence in `even-parity-local-dyadic-20261214`, `signed-binary-runs-20261208`, `source-local-sunit-fermat-20261214` and `local-charge-dominant-antichain-20261215/PROTECTED_BLOCKS.md`. It gives an effective polynomial in the exceptional vertex count for fixed leaf count and logarithmic odd charge, even at high dyadic valuation, with an extension to arbitrary moving repeated odd bases. Targeted archive review; not an archive-wide reproof or novelty claim.

## 1. Statements

For any unitary perfect number n, let a=v_2(n). It is even: if all components were odd, the 2-valuation of the unitary product identity forces exactly one component, which cannot be perfect. Designate 2 and all odd prime bases of exponent at least two as hubs. Ordinary primes are all remaining odd primes and have multiplicity-one supply from exactly one component numerator. Ordinary edges strictly decrease, since an ordinary child divides p+1 and is odd, so the ordinary vertices form forests rooted at hub numerators.

For the binary-source forest F2, write each ordinary row p+1=A_p prod_child q, where A_p is an even hub-smooth integer. Let L be its number of leaves, K the number of nonleaf vertices with A_p!=2, and M the number of leaves, branching vertices and unary vertices with A_p!=2, counted once. Thus M<=K+2L. Let U be the product of all odd hub factors directly supplied by 2^a+1 and all odd parts of A_p in F2, with multiplicity. Define H=bitlength(3U)=1+floor(log2(3U)). Put P=(1+2M/L)^L for L>0, and P=1 for the empty forest. In the single-five target U=5^X, X=v5(2^a+1)+sum_{p in F2}v5(p+1).

**Theorem:** a <= 30 H^3 P^2, for every UPN, with no fixed hub alphabet or chain-length bound. If v2(a)<=1, a<=6 H P. If v2(a)>=2 and the Fermat base F=2^(2^v2(a))+1 has a hub factor, then a<=12 H^3 P. If F has just one ordinary root and no hub factor, a<=9 H^2 P.

In the single-five case with v2(a)>=2, the sharper bound a<=30 H^3(1+2M)^(2L-3) also holds, where necessarily L>=2. Consequently for fixed L<=L0 and X<=X0 (in particular fixed e since X<=e), put d=max(L0,2L0-3), H0=bitlength(3*5^X0). Then

  a <= 30 H0^3 (1+2(K+2L0))^d.                 (1)

Thus a-divergent solutions with bounded X and L require polynomial growth K=Omega_{L0,X0}(a^(1/d)), not merely unboundedness or logarithmic growth. With fixed L and both X+1=a^o(1), K+1=a^o(1), there is no divergent sequence. The assertions are uniform inequalities, not uniform bounds on the parameters themselves.

## 2. Elementary binary-span lemma

For a nonzero integer x write x=sign(x)2^h c, c positive odd. Define w(x)=floor(log2 c)+popcount(c), where popcount counts 1s in the binary expansion. For any indexed minimal vanishing integer sum x_1+...+x_k=0 (no nonempty proper zero subsum),

  max_i floor(log2|x_i|)-min_i v2(|x_i|) <= sum_i w(x_i)-2.       (2)

Proof: first take signed powers of 2 only. A minimal zero sum of d such terms has span of exponents at most d-2. For d=2 the two exponents coincide. For d>2 the minimum exponent occurs an even number of times by reduction modulo 2, and all its terms have the same sign, or else a proper opposite pair cancels. Merge two at the minimum into one at the next exponent. The resulting indexed sum is still minimal; any proper zero subsum would lift. Its maximum exponent is unchanged and the minimum rises by at most one. Induction proves the claim.

Now expand each odd coefficient c_i into its binary digits, retaining the sign and original index of each term. Partition all signed dyadic tokens into minimal zero blocks. Join tokens from each original term, and tokens within each dyadic zero block. This graph is connected, since otherwise a connected component would be a union of complete original terms and complete zero blocks, hence a proper nonempty original zero sum. The interval of token exponents for original term i has length floor(log2 c_i). For each dyadic zero block its exponent interval has length at most its cardinality minus two, by the preceding lemma. Because the graph is connected, the union of these intervals is a connected interval containing every token exponent; its length is at most the sum of interval lengths. If there are m>=1 dyadic zero blocks this yields the stronger RHS sum_i w(x_i)-2m, proving (2). Repeated numerical values are distinct indexed terms. No S-unit theorem, fixed odd alphabet or bound on signs is used.

## 3. Compressed term count, polynomial for fixed leaves

Contract each maximal multiplier-two unary stretch. At an essential node with local multiplier A, children expressions E_j and ell unit vertices immediately above it, its top label is exactly

  1 - 2^(ell+1) + 2^ell A prod_j E_j.

When ell=0 use -1+A prod E_j. All terms are signed integral smooth units. Every term's odd coefficient divides the product of all odd multipliers of that subtree; its absolute value is at most the product D of all multipliers in that subtree. Indeed the constants have magnitude at most 2^(ell+1)<=2^ell A, and the multiplication terms obey the assertion inductively.

The term count N is the weighted antichain count of the compressed skeleton, with at most two choices at each cut node: stopping with one of the constant terms or continuing at all children. A path cover obtained by choosing one child at each nonleaf has exactly L paths, with m_j essential vertices on path j. An antichain intersects each path at most once. Therefore

  N <= prod_j(1+2m_j) <= (1+2M/L)^L.                         (3)

Unlike the earlier 3^M bound, (3) is polynomial in M for fixed L. The count 1 applies to an empty forest. For disjoint subforests, concatenate their covers; if a leaf has been removed, pad with zero-length paths to L. Their total path vertex counts do not exceed M. All these arguments also hold after absorbing the ordinary leaf 3 into its parent's multiplier (a factor 3 is added to the odd-charge budget). In the use below the parent is a true root s and the removed leaf has no descendants. The parent stays essential: it becomes a leaf or has a multiplier containing 3; if it was originally pure unary with only child 3 it would equal 5, which cannot divide a Fermat base with v2(a)>=2. Thus the compressed essential count cannot increase.

## 4. Binary digit lemmas (inherited ideas, rederived)

For a nonnegative integer z count the transitions of its binary word padded with zeros at both ends. Adding or subtracting one power of two (when subtraction is nonnegative) changes this count by at most two: the carry or borrow flips a single constant run and its terminal digit, leaving internal transitions unchanged. Adding all positive terms and then subtracting all negative terms keeps intermediate values nonnegative. Thus a nonnegative integer represented by J signed dyadic terms has at most 2J transitions.

(i) For b>=1 and u odd positive,

  (2^(bu)+1)/(2^b+1) = 1+sum_{j=1}^{(u-1)/2}(2^(2jb)-2^((2j-1)b)).

The intervals of consecutive 1s are disjoint, except the first can adjoin the bit at 0 when b=1. The padded transition count is at least u-1. If its representation has N signed terms with odd coefficients <=3U, expand each coefficient into at most H dyadic terms: u<=1+2HN<=3HN.

(ii) If s>1 odd divides 2^b+1 and V=(2^b+1)/s has a representation by J signed powers of two, then

  b-1 <= ceil(log2 s)(2J+1).                                (4)

Indeed V/2^b differs from 1/s by 2^-b/s. Multiplying by 2^(b-1), the difference is 1/(2s), while the distance of 2^(b-1)/s to the next integer is at least 1/s, so their integer parts agree. The first b-1 fractional binary digits of 1/s thus form a substring of the padded binary digits of V. Any constant run in the binary expansion of 1/s has length at most ceil(log2 s), since the fractional parts of 2^j/s belong to [1/s,1-1/s]. The substring has at most 2J+1 runs by the transition bound. This proves (4). For b=1 it is trivial.

## 5. Combining the protected block with the factor quotient

Write a=bu, b=2^t, t=v2(a), u odd. The binary numerator factors as F Q, F=2^b+1, Q=(2^a+1)/(2^b+1). Their ordinary root subforests are disjoint by multiplicity-one supply, even if they share hub factors. Put N_nb for the compressed term count of the Q forest including its direct smooth factor; multiplication by such a factor does not increase count. Every odd coefficient is <=U. Section 4(i) gives u<=3H N_nb.

If t<=1 then b<=2 and a<=6H N_nb<=6HP.

Now t>=2. If F has an odd hub factor q, it divides U. Expand F/q using the base forest and remaining direct factors, with N_base terms, so J<=H N_base, and ceil(log2 q)<=H. Apply (4): b<=1+H(2HN_base+1)<=4H^2 N_base. Then a<=12H^3 N_base N_nb<=12H^3P by (3).

Otherwise all prime factors of F are distinct ordinary roots. F=2 mod3, so one root s=2 mod3 exists and s+1 is divisible by 3. If 3 is a hub, it already divides the local multiplier. If 3 is ordinary, its unique supplier is s and it is a leaf (3+1=4). Remove it and absorb a factor 3 into A_s, retaining the same ordinary root labels. All resulting coefficients have odd part <=3U. Let N_s and N_r be the compressed term counts for this modified s tree and the rest of the base forest; N_B=N_s N_r. Let A' be the product of all modified base multipliers, D_s the product for the s tree. Cancellation gives A'=F * abundance(modified base forest)<2F and D_s>=s+1. In the compressed expansion of F, because s is a root its expression is -1+A_s prod E_j (no unit stretch above it). Every forest term x not divisible by 3 must take the -1 at s, so |x|<=A'/D_s<2(2^b+1)/(s+1). This is the termwise bound from section 3 and the earlier protected-block proof.

Partition the sum F-1-2^b=0, using the indexed compressed expansion, into minimal zero blocks. Let B be the block containing -2^b. Since b is even, the negative target terms -2^b and optional -1 have nonzero total residue mod3. Therefore B contains a forest term x not divisible by3. Its magnitude estimate gives

  log2(s+1) < b-log2|x|+1+log2(1+2^-b)
             < span(B)+2.

Apply (2): each forest term has weight <=2H-1; the at most two target terms have weight 1 each, and (2) subtracts 2. Thus with W_B=sum_{forest terms x in B} w(x),

  ceil(log2 s) <= W_B+2 <= (2H-1) N_B+2.                    (5)

This is a quantitative, elementary replacement of the previous ESS ratio bound. It bounds log s, not just t, in terms of the actual block's binary digit cost. It assumes no bound on other blocks. If -1 also belongs to B, (2) directly gives b<=W_B.

Now factor s out: F/s is represented by N_r compressed terms of the other root trees, all with odd coefficient <=U. Apply (4) with J<=H N_r and (5):

  b <= 1+((2H-1)N_B+2)(2H N_r+1) <= 10 H^2 N_B N_r.

We used H>=2 and N_B,N_r>=1. This also holds when the other forest is empty. Combining with the u bound gives

  a <=30 H^3 N_s N_r^2 N_nb.                                (6)

The concatenated path covers have at most L paths and total essential vertices <=M. Thus N_s N_r N_nb<=P, N_r<=P, proving the theorem. If s is the only ordinary root, ceil(log2 s)=b+1 and (5) gives b<=3H N_B, hence a<=9H^2P.

For single-five at high t, F is coprime to 5 and 3 is ordinary. The root s has ord_s(2)=2b and hence s=1 mod 2^(t+1). Consequently v2(s+1)=1 and (s+1)/2=1 mod4. It cannot have only the child 3: then (s+1)/2=3*5^w=3 mod4. Its subtree thus has at least two leaves (one of them 3), and removing 3 decreases its leaf count by one. If L_s,L_r,L_nb are the original leaf counts, the weighted path count in N_s N_r^2 N_nb is at most L_s-1+2L_r+L_nb=2L-L_s-1-L_nb<=2L-3. Every path factor is <=1+2M, giving the sharper exponent. Combined with the low-t bound and M<=K+2L this proves (1). If the binary forest is empty, the general theorem uses P=1; in single-five 2^a+1=5^c forces a=2 (a>=3 gives c even modulo 8 and two powers of 2 differing by 2 after factoring the difference of squares, impossible). The exceptional empty case is therefore harmless.

## 6. Dominant block: an additional elementary forced-membership fact

In the UNCOMPRESSED antichain expansion of any complete source packet, include its positive direct hub factor. Let A be the leading product of all multipliers including that factor, D_v the complete subtree multiplier product. The term for cut antichain I is (-1)^|I| A/prod_{v in I} D_v. As in the prior dominant-antichain report, Z=sum 1/D_v < ln 2, since D_v>=p_v+1 and forest abundance <2. All positive terms except A have total at most A(cosh Z-1)<A/4, using all even nonempty subsets as a majorant. For a full source numerator beta^f+1=Q, A<2Q and beta^f>=Q/2>A/4. Hence in EVERY minimal zero partition of the expansion minus 1 and beta^f, the block containing -beta^f contains the indexed leading term A. Moreover every negative forest term with magnitude >=A/4 belongs to that block, because other blocks lack enough positive mass to cancel it. In particular the singleton cut of an ordinary leaf 3, when present in that forest, necessarily belongs to the same block (D_3=4). More generally any negative term of magnitude >A(cosh Z-1) is forced. This is not asserted for arbitrary individually compressed terms; their grouping changes the positive mass. No uniform upper bound on the block length follows.

## 7. Actual verification, provenance, and remaining task

Standard-library check.py was executed in this turn. It returned PASS, with the following exact regression counts: 1982 minimal integer blocks (including sharp chains), 13961 dyadic zero blocks, 24576 addition and 20481 subtraction transition checks, 2112 odd quotient checks, 10191 rational run checks, 206 rational quotient checks, 2197 compressed trees and 450 compressed forests, 5 Fermat arithmetic controls, 3 known single-five UPN controls. SHA256 check.py f67dc42a374250fd8b2fa0302cfadd33f6bfccfb227175b1196c82f18fdca8bb; check.log 5b4432afbf09e27b43dfc582cb771c53a95ad3e34cf6b85998367cb042c824e1. These include synthetic labels not assumed prime; the tests validate arithmetic ingredients, not the general theorem by finite enumeration. No actual high-t H2 example claimed.

Sources: exact official H2 and R2 children read at https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 (R1 and R2 children open); the historical original statement https://www.erdosproblems.com/history/1052 and working report https://www.erdosproblemaday.com/report/1052 (direct original URL unavailable). Graham 1989, Subbarao-Warren 1966; prior signed-binary-runs-20261208 (binary transition and reciprocal-run bound), even-parity-local-dyadic-20261214 (protected prefix and compression), source-local-sunit-fermat-20261214 (paired blocks), local-charge-dominant-antichain-20261215 (antichain norm and protected root s), common-order-spacing, signed-leaf-budget, coherent-frontier and related reports reviewed selectively. ESS Annals 2002 DOI 10.2307/3062133 provides the previous existence results but is NOT used in the new quantitative proof. No unproved 3-Higgs conjecture used. The new polynomial bound is relative: it excludes subpower growth of charge and exceptions at fixed leaves, but gives no unconditional cap on either. Thus the original assigned H2 remains open, as do R2.H1 and R2.H2. No exhaustive nonpublic or archive-wide audit; no claim of worldwide priority.