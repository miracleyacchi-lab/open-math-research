# Effective finiteness with unbounded isolated bad checkpoints at exponent 1/25

2026-12-10 JST. M/C/O: new mathematical conditional theorem, executed arithmetic regressions, original H2 OPEN. Start main bef69c5626e4e022aade7173ab8dd211929463e8, ledger 0790e7b2e64065d0fba0efddf2c581029914cd0e. Latest observed main before publication 3a3d94a856567aa5ee789c04578e76afe22d15b9. Workflow, verification, source pointer, adjacent-bad, two-block-switch and exceptional-defect-checkpoints records reviewed. Official PR169273 rechecked merged (merge 2d4d65e7a174a7b5b4c91becba28b861bb367b9c). Both e parities and every original H2 filter retained; our conditional theorem applies to the broader exact two-source balance. No archive-wide reproof or worldwide priority assertion.

## 1. Setup and main theorem

Exact E: (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, a,e positive, distinct ordinary primes outside 2,5. Unique supply gives the complete binary/five forests D2,D5, X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1), 1<T=5^X/2^Y=(1+2^-a)F(D2)<2, 2X<=Y<3X, F(S)=prod_S(1+1/p). Downward-closed binary prefixes have state k=Y+H(S), Q=remaining odd charge times frontier product, d=Q-2^k>0 odd, g=d/2^k=T/F(S)-1 in (0,1), and final k=a,d=1. A new ordinary p=2^h b0-1 consumes old divisor b0 of Q; d_next=2^h d-Q/b0. Pure unary means b0 is exactly one existing frontier prime. All labels distinct; no reuse. An admissible history may be auxiliary (no completed E required), with positivity at all states.

Fix integer D>=1, alpha=1/25, call a state GOOD if d<=D*2^(alpha*k), equivalently d^25<=D^25*2^k; otherwise BAD. Let J_adj count adjacent pairs of bad prefixes, including empty prefix if bad (overlapping pairs counted). Terminal is good.

THEOREM: For every integer D>=1,J0>=0 there is a computable uniform A(D,J0) with a<=A(D,J0) for every exact E admitting a bottom-up order with J_adj<=J0. There is NO bound imposed on the number of isolated bad states or the size of ANY intermediate defect. We prove an explicit finite recurrence for A. This is a new conditional criterion at exponent .04, not a universal bound on J_adj or original H2. Compared with adjacent-bad-checkpoints-20261209, which only bounded X,e,leaves at exponent .15, the new theorem eliminates arbitrary unbalanced pure multi-ray tails at the stricter .04 envelope. It also implies the .025 (1/40) criterion by monotonicity.

## 2. Universal short-return bounds

Use K=10^6*(1+ceil log2 D), d0=ceil log2(2D), b=.04001. All terminating decimals below are EXACT rational numbers. For k>=K, log2 D<=k/10^6, d0<=k/10^6. Assume a GOOD start k and a GOOD end k' after <=2 rows, with no intermediate envelope. Inherited finite-jump theorem (exceptional-defect-checkpoints-20261209 §2, valid with rho=1-alpha=24/25) gives
  (24/25)k' <= 4k+9+d0, k'<4.17k.
Consequently d<=2^(b k), d'<=2^(.167k), and any new label p>2^((1-b)k). Indeed positive g_next and g-g_next=(1+g)/(p+1) imply p>1/g, and g decreases. These inequalities apply after reordering any independent pair: both rows remain available, labels not reused, and intermediate positivity follows from the product identity because its F is smaller than the positive endpoint's F.

No late short return introduces a pure leaf ell=2^t-1. If ell remains on the endpoint frontier, then t>(1-b)k, ell|Q', so d'=-2^k' mod ell and d'>=2^(t-1)-1>2^(.167k), contradiction. If consumed by the second row, it was the first row: H=2^h, J=2^j, further old consumption c|Q, d1=Hd-Q, d2=Jd1-Q/c. Positive d1+d=Hd-2^k is divisible by 2^min(h,k); h>(1-b)k implies d1>=2^((1-b)k-1)>d2. Thus Jc<=2Q/d1<2^(b k+3). But
  0<c*d2+(Jc+1)d = HJc*d-(Jc+1)2^k =0 mod 2^min(h+j,k),
while c*d2+(Jc+1)d<2^((b+.167)k+5)<2^((1-b)k). Contradiction. This rederives the short-leaf obstruction at .04 without the previous .15 proof.

## 3. Independent pure unary pairs impossible, with NO root balance hypothesis

Suppose Q=Cqr=2^k+d and distinct frontier primes q,r are independently updated to p=Hq-1,s=Jr-1, H=2^h,J=2^j. Let d1=Hd-Cr, d2=Jd1-Cp. Then
  d2=HJd-C(Hq+Jr-1),
  (Jd-Cq)d1=C*2^k+d*d2,
  q*d2+Jd-Cq=0 mod 2^min(h,k),
  qr*d2-d=0 mod 2^min(h,j,k).
The second identity is the new cancellation used to control severely imbalanced roots. Write x=log2 q,y=log2 r (unnormalized); by reordering we may take either row first. We have x+y<k+1, h>(1-b)k-x, j>(1-b)k-y.

### 3.1 Refined endpoint exponent in sorted order
If p<=s (so x belongs to the first new label), then
  k'<=4k-2x-y+8.                                       (R)
Indeed if g2>g0/2 then (1-alpha)k'<k+d0, already giving (R), since 4k-2x-y+8>2k. Otherwise g0-g2>=g0/2>=2^(-k-1); also g0-g2<=4/(p+1), so h+x<=k+3. If g2<=g1/2 then g1-g2>=2^(-k-h-1) and g1-g2<2/(s+1), so j+y<=k+h+2. Adding gives (R). If g2>g1/2, (1-alpha)k'<k+h+d0<=2k-x+3+d0; since 4k-2x-y+8>3k-x+7, (R) again follows (0.88k+0.04x+3.72>d0). In particular for EVERY independent pair, regardless of its order,
  d2<=2^(.16001k).                                     (D)
This uses log2 D<=k/10^6, k>=10^6, alpha=.04, k'<=4k+8.

### 3.2 Both old roots must be large
Assume x<=.127k (put this root first, whether or not this is the sorted order). If y<=.335k, then min(h,j,k)>.62499k, while qr*d2<=2^(.62201k), d<=2^(b k). Congruence qr*d2-d=0 modulo 2^min gives qr*d2=d, impossible since qr|Q and gcd(Q,d)=1, qr>1.

Otherwise y>.335k. Positive q*d1+d is a multiple of 2^min(h,k), so
  d1>=2^((1-b)k-2x-1)
because d<=2^(b k)<2^(min(h,k)-1). From the cancellation identity,
  0<Jd-Cq=(C*2^k+d*d2)/d1<2^((1+b)k+x-y+3).
Here d*d2<=2^(.20002k)<2^k<=C*2^k and C<2^(k+1-x-y). Thus
  0<q*d2+Jd-Cq<2^(.83201k+4)<2^(.83299k)
contradicting its divisibility by 2^min(h,k), with min(h,k)>.83299k. By symmetry,
  x,y>.127k.                                          (L)

### 3.3 Eliminate both balanced and unbalanced pairs
Let x<=y (older smaller root q), so y<.873k+1. Then C<min(H,J), because h-log2 C>y-bk-1 and j-log2 C>x-bk-1. We prove d2<min(H,J) too. If y<=.79k this follows directly from (D), since min(h,j)>.16999k.

If y>.79k, then x<.21k+1. Put the smaller old root first for the cancellation estimate of §3.2 (this is NOT necessarily sorted by new labels). Its positive d1>=2^((1-b)k-2x-1), because min(h,k)>(1-b)k-x> b k+1. Hence the same cancellation gives
  Jd-Cq<2^((1+b)k+x-y+3), J<2^((1+b)k+x-y+4).
Now there are two possible orders by NEW labels. If p<=s and g2<=g0/2, h+x<=k+3 as above; combining yields k'<(3+b)k-y+7. If g2>g0/2, the latter bound follows directly from (1-alpha)k'<k+d0 and y<.873k+1. If s<=p, use (R) with names reversed: k'<=4k-2y-x+8. Therefore in either case
  log2 d2<= log2 D + alpha*max((3+b)k-y+7,4k-2y-x+8).
Compare with (1-b)k-y, a lower bound for min(h,j). Using (L), y<.873k+1 and log2 D<=k/10^6, the two differences are at least
  .0003086k-1.24,  .001909k-1.24,
both strictly positive for k>=K. This proves d2<min(H,J) in the entire imbalanced regime too.

Finally d2=C mod min(H,J) by the expansion, and both positive numbers are below the modulus, so d2=C. As C|Q', C odd, this implies C|2^k', hence C=d2=1. Since h,j> .08699k-1>2 and p,s are actual primes >3, both p,s are 3 mod4. But p*s=2^k'+1: odd k' implies 3|p*s; even k' implies each prime divisor is 1 mod4 (a square root of -1). Both impossible. This rules out EVERY independent pure unary two-row block between late .04-good endpoints. No intermediate defect bound, cofactor bound, root-balance bound, or forest-width bound was imposed.

## 4. Same-root block eligibility and no switching between blocks

Suppose a pure block of 1 or 2 rows updates only root q. Let A0=Q/q, x=log2 q, U=2^S total height factor, B0=1 (one row) or J+1 (two rows, second height j). Then q'=Uq-B0 and
  d'=U d-B0 A0,   q*d'+B0*d=U*q*d-B0*2^k>0.
We prove q>2^(.43k). Assume x<=.43k. If S<=k, last positive expression is divisible by U, hence >=U. Multiply by d and use Ud=B0 A0+d' to get Q<=q*d^2+q^2*d*d'/B0. Now d'<=2^(.08001k) since k'<=2k, so RHS<=2^(.51002k)+2^(.98002k)<2^k, contradiction.

If S>k, the positive expression is a multiple of 2^k. For one row q*d'+d<=2^(.597k)+2^(b k)<2^k by §2. For two rows d1=Hd-A0; h>(1-b)k-x, so d1>=2^((1-b)k-2x-1). A0>=2^(k-x)>d' and Jd1=A0+d'<=2A0, hence J<2^(b k+x+3). Therefore q*d'+(J+1)d<2^(.597k)+2^(.51002k+4)<2^k. Contradiction again. This proves eligibility q>2^(.43k) without any intermediate defect constraint.

Consider two consecutive good-to-good pure blocks (each <=2 rows), with different roots q then r. The independent-pair theorem ensures each block updates only one root. Let x=log2 q>.43k. The first row's new label exceeds 2^((1-b)k), so the next checkpoint has k'>(2-b)k-x. The unchanged r must satisfy y=log2 r>.43k'. Thus
  x+y > .43*(2-b)k+.57*x >1.0878957k > k+1,
contrary to qr|Q<2^(k+1). Hence NO switch between consecutive such late blocks, regardless of how many arbitrarily high isolated peaks occur.

## 5. Explicit single-ray interval cap (no infinite-tree shortcut needed)

Start a pure unary stretch at exponent s and a good endpoint at exponent t, with one fixed ray q and odd cofactor A0, all intermediate defects positive, no upper envelope there. Initially q,A0<2^(s+1). Every row d_next=2^h*d-A0. As long as defects lie in [1,A0], positive odd, h=v2(d_next+A0) uniquely determines predecessor and multiplier; 2^h<=2A0. At most A0 such states. In a walk with unique predecessor, the first repeated state must be initial (otherwise its predecessor repeats earlier). Its first return defines a cycle of length <=A0. Any later return to the cycle forces the preceding walk to follow it by backwards uniqueness; once the walk exits it, all later states are distinct. Each full cycle applies the same affine word p->2^L p-B to the ray label, a permutation mod the initial prime q. After at most q cycles it returns 0 mod q, giving a larger composite. Thus the number of rows with all defects <=A0 is at most A0(q+2), each h<=s+2. Put P(s)=s+(s+2)2^(s+1)(2^(s+1)+2).

If d>A0 at any state, then d_next-A0>=2^h(d-A0), so positivity of d-A0 persists and its growth is at least the total dyadic multiplier. If already at initial state, final goodness gives (1-alpha)t<=s+log2 D. Otherwise let k0<=P(s) be immediately before the first crossing, with height h. If 2^h>=4A0 then new d-A0>=2^(h-1), so (1-alpha)t<=k0+1+log2 D. Else h<s+3, and new d-A0>=1, giving (1-alpha)t<=k0+s+3+log2 D. If no crossing, t<=P(s). All cases, including empty stretch, are covered by the monotone integer function
  U(s)=ceil[(25/24)*(P(s)+s+4+d0)].
No constraint on the count or size of isolated bad states in this pure stretch. The argument also proves termination of an infinite final one-ray tail, but the explicit finite bound is stronger.

## 6. Full conditional uniform exponent bound

Fix D,J0 before all exact E. The first good prefix appears by J0+1 rows, since each additional initial bad row creates an adjacent bad pair. It is also .15-good. Use the explicit first-good Matveev bound in exceptional-defect-checkpoints-20261209 §3 with J=J0+1:
  r=2(J+1), C_J=ceil log2(4 max(1,J)),
  L0=2*10^12*(2+6r), M0=1+L0+C_J, A_M=L0*M0^J,
  X<X_*:=max(2D,4 A_M^2), Y<3X_*.
This inherited bound is a paper theorem relying on Matveev; not re-formalized here.

After first good, between consecutive good prefixes a block of m>=3 rows consumes m-2 adjacent bad pairs, so <=J0 such blocks, <=3J0 total rows. Short blocks starting k<K number <=K and contain <=2K rows. All remaining short blocks have no pure leaves (§2); nonpure leaves spend >=1 of X charge. Therefore L2<=L_*:=4J0+1+2K+X_*. Each merge decreases frontier count by >=1, so total merges <=L2. Nonpure rows cost >=1 of X, so <=X_*. Mark as exceptions every long block, early short block, or block containing nonpure or merge row. At most
  B_*=J0+K+X_*+L_*
exceptional blocks. Every one has <=J0+2 rows. Every other block is pure unary on a single ray (§3), and consecutive nonexceptional blocks stay on that same ray (§4).

Put C=ceil log2(4 max(1,J0+2)) and
  V(s)=ceil[(25/24)*(2^(J0+2)(s+C)-C+d0)].
The inherited finite-jump theorem bounds any exceptional block's final exponent by V(s) from its initial exponent s, and also bounds the first good prefix by V(3X_*). Alternate pure stretches (bounded by U) and exceptional blocks (bounded by V), permitting empty stretches. All functions monotone, >= identity. Explicit uniform cap:
  s0=V(3X_*), W=V composed with U,
  **a <= U(W iterated B_* times at s0).**
This avoids assuming a finite depth, width, X, e, prime-size cap or total number of bad prefixes. The only additional condition is bounded adjacent bad pairs at the .04 envelope. The recurrence is enormous but computable, no need to enumerate all candidate trees. In particular any a-divergent family has min_order J_adj(D,.04)->infinity for EVERY fixed D>=1. The proof of bounded adjacent pairs at .15 itself is still incomplete; one cannot replace alpha=.04 by .15 in the numerical margins.

## 7. Generalization and remaining obstruction

The local arguments only use an odd frontier product and positive odd defects, prime rows, distinct labels and dyadic multipliers; they work for arbitrary odd initial charge. For a fixed finite repeated-odd-base alphabet, inherited first-good Matveev bound (exceptional-defect-checkpoints §5) bounds Y and initial charge, with sum of valuations replacing X in the count argument. Thus the same conditional uniform a bound holds for general UPN with this fixed alphabet and bounded adjacent bad pairs at .04; bounded a bounds number of odd components and Subbarao-Warren fixed-component theorem then gives finite n. No bound on the alphabet or universal adjacent-pair count is established.

The unrestricted .15-adjacent-bad problem and both unrestricted original H2 regimes (bounded X, unbounded X) remain open. At .15 the congruence modulus versus final-defect comparison used in §3.3 can fail, so this proof must not be presented as that stronger result. The first-good Matveev inequality still forces the initial bad run to grow at least (1-o(1))*ln X/ln ln X when X diverges. No contradiction for arbitrarily many adjacent bad pairs, no original H2 completion or completion percentage.

## 8. Verification status

Executed Python standard-library checker twice, byte-identical stdout. SHA256 source a086f063d38fd493860be2cf271a27d2860e8d300541a11acaed0586c429ce93; stdout c2b3947113768dd6f901776c97b69f8d6e9f2b93460b05948009f861e25772bd.
Output:
{'actual_orders': 212, 'actual_prefix_rows': 1472, 'affine_return': 1176, 'distinct_prime_local_independent': 71, 'exact_margin': 25, 'exact_plus_power_starts': 10, 'full_E_outside_H2': 3, 'good_endpoint_independent': 8, 'independent_identities': 13080, 'leaf_nested_identities': 12360, 'nested_identities': 12360, 'positive_independent': 12750, 'positive_nested': 12199, 'prime_local_nested': 15, 'same_ray_cofactor': 2117, 'unique_predecessor_edges': 2080}
Counts overlap; local prime fixtures are not full solutions; 3 known E are outside H2. Large exact plus-power starts may have composite factors. The finite tests are not proof of the all-size inequalities; the proof is §§2–6. The analytical Matveev dependency is inherited, not certified by these tests. Lean/lake not installed in current container; no active Lean module, kernel/axiom result, official checker/submission or old-fork mutation. Public problem page not accessible via web in this turn; classical fixed-count reference Subbarao-Warren 1966 DOI 10.4153/CMB-1966-018-4. Official merge is rechecked but not claimed as solution.

Sources: ../exceptional-defect-checkpoints-20261209/PROOF.md §§1–3,5; ../adjacent-bad-checkpoints-20261209/PROOF.md; ../two-block-switch-20261209/PROOF.md (earlier one-ray periodicity); ../all-length-fibonacci-20261209/PROOF.md; https://github.com/lefttosolve2/open-math-agents/pull/169273 ; Matveev DOI 10.1070/IM2000v064n06ABEH000314; Subbarao-Warren DOI 10.4153/CMB-1966-018-4.
