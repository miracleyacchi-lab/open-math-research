# Projected marked-vertex carry bounds and charge-width polynomial exponent caps
2026-12-15 JST. Continuation of sparse-carry-intervals and cumulative-path-cutoff for the exact single-five odd-a H2. New polynomial support and norm bounds depend ONLY on the marked ancestor poset; arbitrary unmarked trees are evaluated in the coefficient ring, not enumerated as support choices. In particular bounded positive-charge width (even just in one last quotient) gives a polynomial bound on e, instead of the earlier charged-width Fibonacci-type bound for width>=2. No uniform bound on the marked width, absolute X or odd a, Lean certification, or full H2 closure.

## 1. Definitions and source identities
Use the existing exact odd-a single-five setting n=2^a 5^e prod p, a odd, e=4 mod8, e>=41, with distinct ordinary primes outside 2,5. The equation is (2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p. Unique ordinary supply decomposes the ordinary labels into disjoint complete rooted forests of the two sources, each row p+1=2^h 5^w prod(child labels), h>=1,w>=0. Isolated root 3 on the binary side; fixed five root 313 owns 157 and 79, total h=6,w=1. Write X=sum binary w, Y=sum five h=floor(X log_2 5), X>=1, e=X+sum five w, a=Y+sum binary h. These are the previously proved identities, not additional boundedness assumptions. After deleting 3 the binary ordinary root product is (2^a+1)/3 and its total h is a-Y-2. The five ordinary root product is (5^e+1)/2. Every complete packet of either source has abundance F<2.

## 2. Arbitrary marked-vertex projection lemma
In any nonempty complete ordinary forest, choose an arbitrary marked set M. Fix B=2 or 5, representing the own exponent u (h if B=2, w if B=5). Every marked vertex has u>0. Specialize all unmarked rows at B, keeping the marked exponent as a formal power:
 P_v(z)=c_v z^(u_v 1_{v in M}) prod_(children) P_child(z)-1,
 c_v=other-base row factor times B^u_v if unmarked, else other-base row factor.
At unmarked vertices c_v>=2; at marked vertices c_v>=1 (binary: c_v=5^w may equal 1), with c_v B^u>=2. Let C_v=prod of c's in the subtree, C=prod of all c's. Let r_v be the number of marked descendants including v having NO marked proper descendant (zero if none); r is their total. K=|M|. They form an antichain, and every marked vertex is an ancestor of at least one of them. The induced ancestor order on M is a forest order; its ideals are prefix-closed marked subsets, with count I(M), empty allowed.

Support proof: expand every row either by its leading child product or by -1, as in sparse-carry-intervals. Every configuration is an ancestor-closed subset of ALL vertices, but its formal degree is the sum of u over only its intersection with M. That intersection is an ideal of the marked order. Conversely any marked ideal is the intersection of the full ancestor closure of that ideal with M. Hence every degree belongs to a marked ideal sum, and no unmarked vertex contributes any degree.
  |supp P| <= I(M) <= prod_(i=1..r)(1+k_i) <= (1+K/r)^r,
where k_i are the sizes in a partition of marked vertices into r chains, obtained by choosing one terminal marked descendant for each marked vertex. A prefix ideal is determined by its initial segment length on each chain. Also use I(M) <= 2^K, and independently number of distinct degrees <= prod_(t)(1+m_t), where m_t is the multiplicity of each distinct marked weight t. These latter two bounds may be combined by taking the minimum as a bound on SUPPORT (the multiplicity bound need not bound the number of ideals). Empty convention I=1.

Norm: for B=5 all c_v>=2. For a subtree with no marks, P_v is the actual positive integer label p_v, and p_v+1<=C_v by telescoping or induction. Thus ||P_v||+1<=C_v, with *no* factor depending on the size or leaf count of unmarked subtrees. If v is a terminal marked vertex, its children are unmarked, so
  ||P_v||+1=c_v prod p_child+2<=2 C_v.
At a vertex with a marked proper descendant, at least one child has a marked descendant or is marked. Using the inductive bounds for that child with +1 slack, and ||P_child||<=C_child for unmarked children, multiplying by c_v>=2 absorbs +2. This proves
  ||P_v||+1<=2^(r_v)C_v.
For scalar D>=1 at the source root product P=D prod P_root,
  ||P||+D<=D 2^r C.                                      (A)
Nonempty forest required for the final +D.

For B=2 some marked c_v=5^w can be 1, so (A) without adjustment is NOT valid. But the loss can be made polynomial rather than exponential in the number of such vertices.
Use the same assignment of marked vertices to terminal marked descendants as for the support partition. For each terminal t, let z_t be the number of marked vertices assigned to it with c_v=1, including t itself if applicable; let z=sum z_t. Define J=prod_t(2+z_t), or 1 if empty. Then
  ||P||+D<=D C J,   J<= (2+z/r)^r for r>=1.              (B)
Proof by induction on a subtree: use the same assignments restricted to the subtree, with local z_t. At a terminal marked vertex its norm+1 is <=C_v+2, which is <=2 C_v if c_v>=2 and <=3 C_v if c_v=1. At a vertex with marked proper descendants, let J0 be the product of child factors over marked children (the others have factor 1). The product of the marked children's norm+1 budgets has slack at least ONE over the product of their norms. Unmarked children are actual positive constants <=their C_u. Thus ||P_v||+1<=C_v J0+2-c_v C0, where C0 is the product of C_u for unmarked children. If c_v>=2 this is <=C_v J0. If c_v=1, v must be marked, the error is <=1, and v is assigned to a terminal in its subtree. Incrementing that terminal factor (2+z_t) by one increases C_v J0 by at least 1, absorbing the error. This proves the subtree norm+1 estimate including all arbitrary branching and unmarked subtrees. The +D at the forest follows as before. No dyadic unit needs to be reserved; if one chooses to reserve units for alternative support weights, the same general lemma applies with those coefficients. In particular z=0 on the five side recovers (A) exactly. For binary this replaces the crude exponential-in-z norm by a product over marked-terminal chains.

## 3. General carry cost
For U(z)=P(z)-1-z^N, U(B)=0, deg P<N, integer R=U/(z-B). In the two full source cases below D=2,B=5 (any N) or D=3,B=2 (N odd), the reduction modulo D is R=-(1+z^N)/(z+1) (B=-1 mod D). Every one of the N coefficients in degrees 0,...,N-1 is a unit modulo D. Let s=1+S_P where S_P is ANY upper bound on support(P). Split these coefficients into at most s runs, with u_i=0 at internal transitions. In a run of length d, absolute carries are a geometric progression with ratio B, so (B-1)||R||>=sum(B^d-1); (B-1)||R||<=||U||. AM-GM and monotonicity in s give
 N<=s log_B(1+||U||/s).                                 (C)
Use ||U||<=D C J+2-D for (B), J=2^r for (A). This is the geometric carry lemma already established in sparse-carry-intervals; projection and the marked-terminal norm are new here.

Five full source, mark all w>0, r=positive-charge width, K=count of positive rows, C=2^Y, D=2:
 e <= s log_5(1+2^(Y+r+1)/s), s=1+min((1+K/r)^r, prod_t(1+m_t), 2^K). (D)
For r=0 use s=2, or simply e=X by the exact balance. In particular e< (1+(1+K/r)^r)(Y+r+2) log_5 2 <= 2(1+Y)^r(2Y+2)log_5 2 < 2 (Y+1)^(r+1) (since 4 log_5 2<2). This yields e=O_r(X^(r+1)) even if there are arbitrarily many uncharged leaves and branches. For r=1 the old cumulative-path bound e<=X(K+1) remains better; r>=2 improves on fixed-width exponential recurrence asymptotically. The bound also holds with degree r replaced by the number of distinct positive weights using multiplicity support, though the previous grouped cutoff already gave polynomial dependence on that count.

Arbitrary positive-charge marked subset on five side: W0=sum of unmarked w, C=2^Y5^W0. Same s, r, K computed on M, so
 e <= s log_5(1+2^(Y+r+1)5^W0/s).                     (E)
There is no constraint on unmarked total charge. This is a tradeoff, not a bound on W0.

Higher modulus strengthening for ALL marks on five side: each projected ideal A contributes to its degree a coefficient divisible by 2^(sum_(v in A)h_v), before the factor D=2, since the full prefix expansion contains those factors and all unmarked c's are integers. Let I_j^M=#marked ideals with sum h<j. Hence at most I_(j-1)^M coefficient positions of P are nonzero mod 2^j. Split the N odd carries at these resets; in every j+1 consecutive coefficients with homogeneous transitions one must have absolute value >=2^j/10 or else the centered residues grow exactly by 5 and exceed their interval. Then using ||R||<=2^(Y+r+1)/4,
 e <= (j+1)(I_(j-1)^M+1+5*2^(Y+r-j)).                 (F)
This refines Section 4 of sparse-carry-intervals by counting only marked prefix ideals and using r instead of ordinary leaf count. I_t^M<=min(sum_(i=0)^(t-1) binom(K,i), binom(t-1+r,r)) for t>=1, otherwise zero.

## 4. Binary marked-height bound, with no restriction on unmarked leaf count
Delete singleton 3; let M be ANY marked subset, H0=sum unmarked heights, X=sum five charges as above. Using full h as marked weights gives C=2^H0 5^X and z=#marked w=0. Since P(2)=2^a+1 with D=3, deg P<=a-Y-2<a and a odd,
 a <= s log_2(1+(3*2^H0*5^X J-1)/s),                 (G)
with s as in (D), computed on marked heights, J=prod_t(2+z_t)<=(2+z/r)^r. Both products can be taken over the SAME chain selection. In particular
 a < s [H0+X log_2 5+r log_2(2+z/r)+2].              (H)
Use the empty convention log_2 J=0. More sharply take s_c=1+prod_i(1+k_i), with the SAME assignment used for J. Since k_i>=1 and 0<=z_i<=k_i,
 J/s_c <= prod_i (2+z_i)/(1+k_i) <= (3/2)^r.
Inserting this ratio into (G), with s=s_c, and using 1+3 C (3/2)^r<=4 C (3/2)^r, gives
 a <= (1+prod_i(1+k_i)) [H0+X log_2 5+r log_2(3/2)+2]
   <= (1+(1+K/r)^r) [H0+X log_2 5+r log_2(3/2)+2].       (H')
This removes even log K from the logarithmic factor. Choose the minimum of (G),(H') with the exact support bounds, not necessarily the same best chain selection. For fixed positive r the dependence is O_r((K+1)^r (H0+X+1)). No common scale of marked heights and no restriction on unmarked leaf count, topology or unary word length. One may mark an arbitrary positive PORTION of the height at each selected vertex, putting the remainder into C and including it in H0; the same proof then uses those partial weights (and z counts c_v=1, which requires w=0 and no reserved height). This is a new simultaneous-mark tradeoff, not a proof that K,H0,X are bounded. It does not replace the prior full odd-mode compression, which handles runs of height 1 without counting them in H0 or K.

Binary localized quotient variant: for odd M=mt dividing a with t>=3 odd, m odd, let Q=(2^M+1)/(2^m+1). Its complete ordinary forest has H<=M-m (Q<2^(M-m), F<2, foreign charge nonnegative). Use D=2^m+1 as a CONSTANT coefficient protector, not a polynomial factor; it is a multiple of 3. Then P(2)=2^M+1, every M carry coefficient is nonzero mod3, and (G) generalizes to
 M<=s log_2(1+((2^m+1)*2^H0*5^W*J+2-(2^m+1))/s).  (I)
Here W local five charge, and D can be used in (B) because it is merely the integer scalar multiplying the root product. Dividing by m gives a local t tradeoff without assuming the other packets have bounded charge. It is not an absolute bound on M or t.

## 5. Last-quotient bound on e needing only ONE local charged width
For ANY odd prime q|e/4, take m=e/q, Q=(5^e+1)/(5^m+1), forest of this odd factor. It does not meet fixed base 313, since m is an odd multiple of 4 and 5^4+1 divides 5^m+1. Its dyadic height H<=Y-6. Mark all positive w, let K_q,r_q be local marked count and width, and S=1+2 min((1+K_q/r_q)^r_q,prod_t(1+m_t),2^K_q), or S=3 if no marks. Old quotient parity calculation with U=(1+z^m)P-(1+z^e) gives exactly e-m odd carries and at most 2 support(P) internal resets. By (A) with D=1, ||U||<=2^(H+r_q+1), so
 e(1-1/q) <= S log_5(1+2^(H+r_q+1)/S).                (J)
Using r_q<=H, S<=3(1+H)^r_q, the RHS is <3(H+1)^(r_q+1), since 6 log_5 2<3. For q>=11 (prior H2 divisor exclusions),
 e < (33/10)(H+1)^(r_q+1) <= (33/10)(Y-5)^(r_q+1).   (K)
Without that prior q restriction use 9/2 instead of 33/10. All other packets, roots, unmarked leaves/branches, and their charge widths are unrestricted. Thus a sequence with e growing faster than every fixed power of X must have r_q tending to infinity uniformly for EVERY choice of odd prime q|e/4. This local necessary dispersion strengthens the former whole-five forest polynomial-with-bounded-ordinary-leaves bound. It does not exclude e growing polynomially with X.

For the sorted divisor chain e=4 prod_{i=1}^k q_i (q_i decreasing), widths r_i for each quotient, heights H_i, sum H_i=Y-6, multiply (J) for each. In particular with all widths <=r0 (not total width),
 (4e)^((k+1)/2) / 4 * (10/11)^k < 3^k prod_i(H_i+1)^(r0+1)
 <= 3^k [1+(Y-6)/k]^(k(r0+1)).
This retains the exact local inequalities when widths differ and is independent of the ordinary leaf counts. The final-quotient inequality (K) alone is often stronger numerically under the same uniform r0 hypothesis.

## 6. Quantified near-extremal dispersion
For the full five source let d=#distinct positive weights, and use S<=1+min((1+K/r)^r,(1+K/d)^d,2^K). From (D), e<2(Y+1)S. (Indeed (Y+r+2)log_5 2<2(Y+1).)
If a sequence has X->infinity and e>=5^(delta X) for fixed 0<delta<1, take logs and divide by Y, where Y/(X log_2 5)->1:
 liminf [r/Y * log_2(1+K/r)] >= delta,
 liminf [d/Y * log_2(1+K/d)] >= delta,
 liminf K/Y>=delta.
In particular both r/Y and d/Y are bounded away from zero, since t log_2(1+1/t)->0 as t->0+. For delta approaching 1 along a sequence (log_2 e /Y ->1), monotonicity of t log_2(1+1/t) on (0,1] and its value 1 at t=1 imply r/Y->1, d/Y->1, K/Y->1. Thus all but o(Y) rows are positive terminal marks of height 1 with distinct weights; use K<=#rows<=Y, number h>1<=Y-#rows, and #nonterminal positive marks=K-r. At most 2(K-d) marked rows belong to repeated-weight classes. Any terminal positive mark with an ordinary child owns a disjoint nonempty unmarked subtree, so their number <=#unmarked rows=o(Y). Thus all but o(Y) rows in this near-extremal regime are DISTINCT positively charged leaves of h=1, hence p=2*5^w-1 with even w by 3-clean parity. No conclusion that such a sequence exists, nor that this necessary pattern is impossible. This is a structural restriction only in the near-extremal regime, not a restriction on arbitrary polynomial growth e(X).

## 7. Sources and limitations
- Exact H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 .
- Previous sparse-carry-intervals, immutable f9bcfd149438e4f40b4ae7115c6b2489c68099ec: https://github.com/miracleyacchi-lab/open-math-research/blob/f9bcfd149438e4f40b4ae7115c6b2489c68099ec/Erdos1052/Reports/sparse-carry-intervals-20261215/PROOF.md .
- Previous cumulative-path-cutoff-20261215, local cumulative/PROOF.md, Sections 2-5: charged width and greedy recurrence (particularly better width=1 estimate). https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/cumulative-path-cutoff-20261215/PROOF.md .
- Prior five-frontier-valuation: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/five-frontier-valuation-20261215/PROOF.md ; retain e<2^Y<5^X.
- Prior multi-mark-resultant-threshold: https://github.com/miracleyacchi-lab/open-math-research/blob/e24ed8abd8cce3ab610ac350431939fa0ae6d7fa/Erdos1052/Reports/multi-mark-resultant-threshold-20261215/PROOF.md .
This is a targeted comparison, not a comprehensive priority audit. No proof of absolute X, a, charged width or number of distinct weights. Polynomial e(X) remains compatible with X->infinity; the near-extremal specialization cannot eliminate all such sequences. No Lean/kernel/official submission or actual new UPN. Finite checks are controls for general algebra, not searches over a bounded exponent range replacing a proof.

## 8. Reproduction
Run python3 check.py. Two byte-identical runs: 2,220 forest norm/support profiles, 2,100 exact projected-ideal enumerations (including independent closure checks), 19,934 subtree norm checks, 2,202 unit-coefficient rows among those checks, 6,198 projected congruence-support controls, 96 larger (up to 160 rows) shape controls, 118 protected carry profiles, 46 local prime source/quotient factorizations (5 distinct-label controls under the stated test). The checks include integer-value controls with repeated prime labels, not claimed as actual H2 forests. Synthetic forests also do not claim primality. SHA256SUMS binds files.
