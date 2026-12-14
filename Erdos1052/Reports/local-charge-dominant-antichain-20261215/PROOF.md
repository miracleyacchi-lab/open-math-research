# Local odd-charge rigidity and dominant antichain subsums (2026-12-15 JST)

Paper-level partial results. Exact arithmetic regressions executed in local container; see attached local code and log hashes below. No Lean/kernel/axiom audit, official submission, closure of H2/R1/R2 or original #1052. No uniform bound on L2, K2 or a. The local source exponent finiteness theorem of source-local-sunit-fermat-20261214 is re-established for single-five by a different argument, avoiding Laurent polynomial irreducibility. The new increments are local odd-charge control for arbitrary sparse binary packets and a dominant-term noncancellation inequality independent of forest complexity. Targeted review, not archive-wide independent reproof or global priority claim.

## 1. Setup

Exact single-five balance:
(2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p,
P distinct odd primes outside 5. Ordinary primes have one supplier with multiplicity one, giving two disjoint forests. A complete subforest T consists of complete descendant trees. For each vertex v with label p_v write p_v+1=A_v prod_child p, A_v=2^h_v5^w_v, h>=1,w>=0. Write F(T)=prod_v(1+1/p_v)<2, R=prod of its root labels. Let M count leaves, branching vertices and unary vertices with A_v!=2, counted once. Contract unit unary stretches of length ell. Their exact expression above an essential node is
  1 - 2^(ell+1) + 2^ell A_v prod(child expressions).
The product of root expressions has at most 3^M signed integral S-unit terms, S={2,5}. Each term contains the factor 5^w_v for a vertex at most once. This follows inductively by 2+prod 3^m_child <=3^(1+sum m_child). The same statement holds when all odd charge factors are independently replaced by formal variables. Compression preserves the polynomial in those charge markers, since a compressed unit stretch has multiplier 2 and no odd charge.

## 2. Dominant-term noncancellation (no complexity bound)

For each complete subtree T_v let D_v=prod_{u in T_v} A_u=p_v F(T_v)>=p_v+1, by cancellation. Let A=prod_{v in T} A_v. The uncompressed expansion of R has a term for every antichain I of vertices (including empty), with value
  (-1)^|I| A / prod_{v in I} D_v.
Indeed choosing the -1 at vertex v cuts exactly its complete subtree, and cut vertices are incomparable. The empty antichain gives the unique indexed leading term A. Other terms may share numerical values.

Set Z=sum_v 1/D_v <=sum_v 1/(p_v+1)<sum_v ln(1+1/p_v)=ln F(T)<ln 2 (empty forest is trivial). Sum of absolute values of all negative terms divided by A is at most
  sum_{k odd} Z^k/k! = sinh Z < sinh(ln 2)=3/4.
The estimate follows by allowing every k-element subset, not only antichains, and expanding Z^k. Consequently EVERY subcollection of uncompressed indexed terms containing the leading term has sum >A/4, regardless of the other signs. For example every upper slice in the total 5-exponent has positive sum >A/4; the maximum charge degree contains the leading term. Compression preserves degree-group sums, hence all these upper-slice bounds also hold for the compressed representation. Multiplication by a positive direct smooth factor preserves this relative inequality. This lemma itself is elementary and holds with arbitrary repeated-prime alphabets (even multipliers), arbitrary branching and depth, as long as actual complete forest abundance <2.

## 3. Odd-charge bound for sparse binary targets

Let a packet Q>0 be a divisor of a binary source numerator, let Q=5^c R for its complete ordinary root subforest, and suppose Q is a sum of at most r signed powers of 2. For any k define C_5(k) to bound the absolute 5-adic valuation of ratios within every minimal vanishing sum of at most k nonzero signed rational {2,5}-units. It is finite: normalize a minimal block by one term and apply Evertse-Schlickewei-Schmidt (ESS), Ann. Math. 155 (2002), 807-836, DOI 10.2307/3062133, to a finite-rank product group. There is no effective height bound asserted for C_5.

Subtract the target's r terms from the compressed expansion, obtaining at most N+r terms, N<=3^M. Partition into inclusion-minimal zero blocks. Each block has 5-valuation diameter <=C=C_5(N+r). Let d_0=0<d_1<...<d_l=c+W be the distinct nonnegative 5-degrees of all terms (including target terms), W=sum w_v. If c+W=0 there is nothing to prove. Any gap >C splits every minimal block entirely into a low or high block. All high terms are forest terms, and their sum is zero. But the high degree slice contains the leading term; by section 2 its sum is >5^c A/4, contradiction. Thus all gaps <=C, and
  c+W <= l C_5(N+r) <= 2^k C_5(3^M+r),
where k is the number of vertices with w_v>0. The last inequality follows because each term's charge degree is c plus a subset sum of those k weights; adding 0 gives at most 2^k+1 distinct degrees. In particular k<=M, so c+W is uniformly bounded by M,r alone. This works for arbitrary exponent heights, signs, repetitions and degenerate total equations.

Independent elementary positivity proof for the special gap needed to bound a large individual vertex charge: set the factors 5^w_v of any chosen nonempty subset of positive-charge nodes to zero. At an erased vertex new value -1 has smaller absolute value than actual p>=3. At any unchanged ancestor, strict decrease in one child's absolute odd value is at least 2, so product of absolute child values decreases by >=2, and |new p| <= A_v(prod old child-2)+1 < p. Thus root product strictly decreases in absolute value. The terms containing an erased marker sum to a strictly positive value. Sorting w_1<=...<=w_k, a gap w_i>sum_{j<i}w_j+C separates all terms involving a vertex i..k from the others and from target terms, so cannot occur. Also c<=C. This independently yields W<=(2^k-1)C and c+W<=2^k C.

A more general form: target terms can be signed S-units with their ell-adic valuations in [0,H0] for a fixed odd prime ell in a fixed alphabet S. The same degree argument, adding H0 as an artificial level when necessary, gives total ell-charge <= H0 + 2^k C_ell(N+r) (if target maximum exceeds forest maximum, bound trivial). Compression and antichain positivity do not require fixed alphabet; the ESS constant does.

## 4. Additional arbitrary-complexity necessary condition

Use the UNCOMPRESSED antichain expansion for any actual binary source, or a sparse binary packet. In EVERY partition of the exact zero sum into minimal blocks, the block containing the indexed leading term must contain a negative target term: without one its sum is strictly positive by section 2 even if all negative forest terms are included. All binary target terms have v5=0. If that block has length b0, then c+W <= C_5(b0). Therefore a sequence with c+W->infinity forces the length of this particular block to tend to infinity in every minimal partition, without any bounds on the total tree size or number of positive-charge vertices. Also, even for the compressed expansion, if all blocks have length <=b0, the degree gap argument gives c+W<=2^k C_5(b0), without bounding M. These are genuine structural obstructions, not upper bounds on the leading block size.

For full binary and five sources define X=v5(2^a+1)+sum_F2 w, Y=sum_F5 h. Telescoping gives Y=floor(X log2 5). The uncompressed leading term of five-source expansion including its direct factor 2 is 2^(Y+1)5^(e-X). Every minimal block containing it must include -1 or -5^e, by the same positive-tail argument, so Y+1 <= C_2(block length). Thus any sequence with X->infinity forces BOTH sources' distinguished block sizes to diverge. For e->infinity, X->infinity too: if X bounded, Y bounded, hence at most Y ordinary five-source vertices; the expansion has bounded term count and all terms are even after including source factor 2. The minimal block containing -1 must include -5^e by parity; ESS bounds e. No contradiction established in the fixed-X, a-divergent regime.

## 5. Arbitrary prime-power packets and simpler binary source-local proof

For any odd u>=1 and m>=1 consider actual packet Q=(2^(mu)+1)/(2^m+1)=5^c R, assumed a divisor of the binary source numerator, with complete ordinary trees of complexity M. First bound u by the paired-block lemma from source-local-sunit-fermat-20261214 (rederived): multiplying the N-term expansion by 1+2^m gives 2N+2 terms, with targets -1,-2^(mu). Join terms within minimal blocks and pair each x with 2^m x. The two targets are connected, since a separate component would give (1+2^m)sum selected integral x=1. A simple path has at most N pair edges (valuation change m) and at most 2N+1 total edges; block edges have 2-adic change <=C_2(2N+2). Thus
  u <= N+(2N+1)C_2(2N+2)/m.
So bounded M implies bounded u, independently of m and W. The alternating geometric expansion of Q has exactly u signed dyadic terms. Section 3 now bounds the total packet five charge c+W uniformly by M alone, independently of m and all other packets. In particular for b=2^v2(a), each odd prime q and j with q^j|oddpart(a), take m=b*q^(j-1), u=q; the result is local to this layer. No assertion that j is bounded or that local M is bounded.

To reprove single-five source-local exponent theorem without Capelli, assume M2<=M0. For the base packet F=2^(2^t)+1, t=v2(a), its total five charge W_base is bounded solely by its M_base, by section 3 with r=2. When t>=2, F is 2 mod3 and coprime to 5, all its prime factors ordinary squarefree. One root s is 2 mod3 and supplies the unique ordinary 3. Its order of 2 is 2^(t+1), so s=1 mod 2^(t+1), v2(s+1)=1. Expanding all other children of s gives
  D=(s+1)/2=sum_{i=1..N} c_i 2^k_i,
  N<=3^M_base, 3|c_i, |c_i|<=3*5^W_base,
and 2^t|(D-1). Sort k_i, k_0=0, H=ceil(log2(1+3N5^W_base)). Every prefix of D-1 containing -1 is nonzero (-1 mod3) and divisible by 2^min(t,k_i), while its magnitude is <=2^(k_(i-1)+H). Hence min(t,k_i)<=k_(i-1)+H. Iterate, including the full nonzero sum if no k_i reaches t, to get t<=(N+1)H. This is the prior protected-prefix argument, now with its previously unbounded charge controlled locally. Hence t bounded by M_base alone, without irreducibility.

For the nonbase packet take m=2^t,u=oddpart(a). The paired-block lemma bounds u by its M_nonbase. Alternatively, bound total X via the full source sparse target (r=2), and expand each 5^w coefficient in binary (at most 3X+1 powers). Adding/subtracting a power of 2 changes the padded binary transition count by at most two. The quotient has >=u-1 transitions (u=1 trivial; for b>=1 its alternating blocks consist of the disjoint intervals of 1s from (2r-1)b to 2rb-1, plus 1 at position 0; at b=1 the first interval joins position 0). Therefore
  u-1 <= 2*3^M_nonbase*(3X+1).
Both t and u bounded imply a bounded. This re-establishes the previous local theorem using only ESS and elementary arithmetic, no Capelli or conjecture on Fermat primes. It does NOT prove uniform M2, L2 or K2, and is not a substitute for the original goal.

## 6. Actual verification and limits

Executed local Python check.py twice, byte-identical:
{"actual_single_five":3,"binary_transition":24576,"charge_split":853,"erasure":1402,"forest_expansion":309,"odd_quotient":918,"positive_tail":1650}
PASS: exact arithmetic regressions only.
SHA256 check.py 7fd1f894aa49cc1b75f4b01c1f460d67bad79f39300feadefe623599d91c8c2f; verification.txt b3f29faa14fd2c5658fac81e42e4ddcde9de5af3e8b4a8d28d89102353af90de.
Independent standard-library antichain_check.py enumerated actual antichains by ancestry, checked exact normalized sums and all subcollections for small term counts:
{"antichains":11673,"profiles":473,"selected_subsums":47948}
PASS: independent antichain arithmetic only.
SHA256 antichain_check.py 831862bb48603575aae5138801ff6335a18b8108a939fe2e0b79508c588551c3; antichain_verification.txt 6ea81b7855497f2e3bfdb0f5b0d1da3baeb3834704681d0b1487dbd53a9211f5.
Synthetic labels are not assumed prime or UPNs; finite tests do not prove ESS or the general theorems. The general proof above is mathematical.

Sources: exact public H2 and all four R1/R2 children checked live on 2026-12-15 JST; all open. https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 . Original erdosproblems.com/1052 direct access failed. ESS https://annals.math.princeton.edu/2002/155-3/p04 . Subbarao-Warren DOI 10.4153/CMB-1966-018-4; Graham 1989, Unitary Perfect Numbers with Squarefree Odd Part. Prior source-local-sunit-fermat-20261214, even-parity-local-dyadic-20261214, signed-binary-runs-20261208 (antichain expansion and digit count credited), adic-ideal-coefficient-budget-20261214, charge-skeleton-branching-20261214, antichain-pruning-20261209, adaptive-positive-antichain-20261205, affine-dependent-antichain-20261210 and common-order-spacing-20261214 checked selectively. No claim of exhaustive archive or other agents' nonpublic audit. No use of unproved 3-Higgs hypothesis. This report is an additive ledger entry, with existing shared files left unchanged.