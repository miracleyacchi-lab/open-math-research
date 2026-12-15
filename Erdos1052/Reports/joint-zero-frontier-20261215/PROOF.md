# Exact-zero frontier factorization, denominator-prime amplification, and exterior escape
2026-12-15 JST. Continuation of joint-rational-peeling (f4573c9605611c76ee4572fb25a946d40e4b435f). All-size necessary conditions on genuine exact-zero grouped prefixes in assigned odd-a single-five H2. General open-block factorization, stronger prime-return at EVERY denominator prime, sharp single-open denominator, exterior label gap and mass amplification, exclusion of terminal or all-modal exterior. Not absolute X,a,e bound; multiple open blocks and nonmodal exterior remain.

## 1. Inherited setting and genuinely actual cut
Use n=2^a 5^e prod p with odd a, e=4 mod8 and the previous exact identities. Remove the fixed isolated binary 3 and five component 313->157->79, all other labels distinct primes 1 mod3 outside 2,5 and distinct from 313. The total remaining smooth product is Dtot=2^(a-8)5^(e-1); the two components used height 8 and five-charge 1. The total remaining normalized product f_all satisfies (939/640) f_all=E=(1+2^-a)(1+5^-e)>1. Use the grouped-scale folded representation on p<=2^X from the preceding report. Suppose a group prefix f_l=640/939 exists.

At a restored base row, its scale D exceeds every descendant's closing scale (all smooth multipliers >=2). Thus its descendants are completely restored, and its value is the actual normalized subtree. At a block whose first correction is restored, its lower subtree has closed, for the same scale reason. Before the residual, the j direct restored terms correspond precisely to the first j actual rows and the normalized value is the actual subtree up to that row. After closing all corrections of a block it is the actual subtree at its top. After residual before closing it is OPEN: its value is (q_i-U_i/G_i)/D0_i, where q_i is actual bottom label, M_i period product, V_i translation, theta_i=U_i/G_i=V_i/(M_i-1) reduced, 0<U_i<=G_i, gcd(U_i,G_i)=1, G_i odd. In fact theta_i<1: equality is possible only if all multipliers are 2 (finite word with V_i=M_i-1), so G_i=1; such a block may be open but its virtual value then uses theta_i=1. Every ancestor of an open block is unrestored, since its first correction scale exceeds that block's closing scale. Unrestored nodes multiply child values, and an unrestored unary block passes its child. Thus open blocks are pairwise incomparable. These facts also apply at ties because the scales are strictly larger for an ancestor's first correction than descendant closing scales. The actual cut after filling all open blocks to their actual top is downward-closed, not necessarily an actual source-root cut.

Let A be product of all actual cut roots not on open blocks (empty product=1). Let D be smooth product of all cut rows except the repeated rows of open blocks, INCLUDING their lower trees. For each of r open blocks, k_i>=2 because a block with k=1 opens and closes in same group; put C_i=G_i q_i-U_i>0 and actual top p_i=(C_i M_i^k_i+U_i)/G_i. The exact zero yields
 939 A prod_i C_i =640 D prod_i G_i.                       (A)
There is at least one open block, since otherwise den(f_l) smooth. No assumptions on actual future roots or absent labels. For every odd prime s!=5, this forces
 sum_i v_s(G_i) = v_s(939 A)+sum_i v_s(C_i).
As gcd(C_i,G_i)=1, any nonsmooth denominator primes not belonging to 939A require cross-block cancellation. In particular if every open block carrying a given s also accounts for all open blocks, at s=3 or313 the sum of their denominator valuations is exactly one (no C_i can supply s). If two blocks carry s=3 or313, at least one different open block not carrying s must have C_i divisible by s, because A distinct ordinary primes and avoids 3,313. This strengthens separate pole occurrence to exact multiplicity and cross-support.

## 2. General prime-return at EVERY denominator prime
For ANY actually repeated block (not necessarily a zero state), if prime s divides its reduced G then M=1 mod s, and copy-end labels satisfy q_j=q_0-jV mod s for j=0,...,k.
If s!=2,5 and s is not allowed anywhere in that block (e.g. fixed 3,313 or a different actual subtree's root), then k>=s-1 forces V=0 mod s: otherwise these s first labels contain a multiple of s. If s is merely an arbitrary prime divisor of G, k>=2s-1 suffices, since there are two distinct multiples of s among the first 2s labels, impossible for distinct primes. With s|G and s|V one has v_s(M-1)>=v_s(G)+1.
In particular, for a forbidden-prime set F drawn from divisors of G and any repetition count,
 G * prod_{s|G, s forbidden, s<=k+1} s
   * prod_{s|G, s not forbidden, 2s<=k+1} s | M-1.          (B)
Here 5 can be included as a forbidden ordinary label if it divides G; 2 never divides G. For the not-forbidden case 2s<=k+1 is equivalent to k>=2s-1. This is purely local, no assumption of a simple SCC or a primitive root. The prior 313 translation test is the special case s=313. If all blocks with 313|G but 313 not dividing V are expanded as in the preceding report, all residual 313 poles satisfy 313^2|M-1.

## 3. Sharp single-open divisor and amplification
Now r=1; omit subscripts. Equation (A) and gcd(C,G)=1 show G=939A, C=640D exactly. Proof: for s outside {2,5}, any s|C would force s|G by (A), impossible; hence C is smooth. If 5|G, then 5 does not divide C but (A) has RHS v5>=1, impossible. G is odd, hence equality of valuations at every odd prime outside 5 gives G=939A, and division proves C=640D. In particular G squarefree, because A is product of distinct actual cut root primes and excludes 3,313.
G>1 implies 0<U<G strictly, so this single open block cannot be pure all-doubling. ALL prime divisors of G are forbidden in the block: fixed 3,313 plus disjoint actual cut roots. Therefore (B) simplifies to
 939 A * prod_{s|939A, s<=k+1} s | M-1.                  (C)
If k>=max_{s|939A}s-1 then (939A)^2 | M-1. Each word multiplier m_j=-1 mod3, so t even when 3|G, and translation V is divisible by3; hence M=1 mod9 regardless of k. After low-order-313 expansion it also satisfies M=1 mod313^2. For any actual zero on the chosen prefix, p=(C M^k+U)/G >= (q-1)M^k+1 <=2^X, so
 2^X > (q-1) [939 A prod_{s|939A, s<=k+1}s+1]^k.       (D)
This is a repetition-versus-cut-root tradeoff for arbitrary k and A, not an absolute bound.
For L=9*313^2=881721, the minimum even 2,5-smooth integer M>1 satisfying M=1 mod L is exactly M0=2^78*5^60 (proved by finite exact search of all h>=1,w>=0 with 2^h5^w<=M0; checking this bounded domain suffices for the MINIMUM, no assumption on actual M). Since q>=7 and k>=2, after expansion any single-open zero requires 2^X>=6*M0^2+1 and therefore X>=438. Also the concrete arithmetic simultaneous-pole word of prior report has v3(G)=6 (v3(M-1)=7,v3(V)=1), hence cannot occur as the UNIQUE open block of any zero state, regardless of prime admissibility. This is not a general exclusion of all such words or multiple open states.

## 4. Exact exterior identity and escape (arbitrary number of open blocks)
Complete each open block through all k_i copies and keep the rest of the actual cut. Its smooth product Din=D prod_i M_i^k_i. Let Dout=Dtot/Din be smooth product of omitted ordinary rows (not merely omitted from the small-prefix representation: ALL remaining rows of the actual nonbase forests). Let Fout be abundance product of precisely these omitted labels, so Fout>=1, and E>1 as in Section 1. As the completed partial normalized product is f_in=(640/939) prod_i(1+U_i/(C_i M_i^k_i)), telescoping the remaining abundance gives
 E Fout = prod_i(1+T_i), T_i=U_i/(C_i M_i^k_i)>0.        (E)
No assumption that omitted rows are full forests, no bound on their shape or count.
Also f_in<=1 gives prod_i(1+T_i)<=939/640. For any omitted prime b, 1+1/b<=Fout<prod_i(1+T_i), so
 b>1/[prod_i(1+T_i)-1]>=(640/939)/sum_i T_i.
The last step follows from 1-1/prod(1+T_i)<=sum T_i. This is a joint tail gap with exact formula (E).

For r=1 put p=(640D M^k+U)/G. Then (E) becomes E Fout=1+U/(640D M^k).
Each omitted prime b satisfies
 b>640 D M^k/U >640 D M^(k-1).                           (F)
Furthermore 640D M^k/U=(p-theta)/theta>p-1, and b integer, b>=p; since p is already used, b>p. Every other actual cut root s divides A<=D and so b>s. Thus the completed cut is precisely an initial segment of the actual nonbase labels in ascending order, irrespective of original group-scale order. After high-order 313 expansion, (F) yields b>640*8*M0>2^229 for any omitted prime (q>=7 implies D>=8). This is a compulsory huge missing-label gap, NOT a proof that no label above it exists.

Using E-1=2^-a+5^-e+2^-a5^-e and Fout>=1 gives
 U>=640 Din (E-1) = (5^e+2^a+1)/(2 Dout).
Since U<G<=M-1<M, and using 5^e+2^a>=2 sqrt(2^a5^e), and 2^a5^e=1280 Din Dout, obtain
 Dout > (5^e+2^a+1)/(2M),
 Dout >1280 D M^(k-2).                                   (G)
In particular omitted mass exceeds 1280 D and cannot be empty. If b is a minimal omitted label not consuming p as a child, then all children are actual cut roots (any descendant smaller than b is in the completed cut); their product <=A. Its own multiplier therefore m_b=(b+1)/prod children>640 D M^(k-1)/A>=640 M^(k-1). This holds for EVERY omitted row all of whose children are in the cut and none is p; no constraint on other omitted ancestors.

## 5. Exclude the entire single-open modal-exterior regime
Assume ALL omitted ordinary rows are modal (unary with multiplier 2). Since no omitted leaf or branch exists, the omitted part is disjoint unary chains attached to the actual cut roots. No chain can start at an A-root s, because its first omitted label 2s-1<=2D-1 contradicts (F). Thus the only possible exterior is a unary multiplier-two chain above p, of arbitrary length ell>=0. Its top r=2^ell(p-1)+1, and Din*2^ell=Dtot. Using G=939A and C=640D, the actual full normalized source equality is exactly
 939 A r =640 D M^k 2^ell + (5^e+2^a+1)/2,
 but substituting r yields
 (5^e+2^a+1)/2 = G -2^ell(G-U) <=U<G<M.
On the other hand (5^e+2^a+1)/2 >sqrt(2^a5^e)=sqrt(1280 D M^k 2^ell)>M (k>=2), contradiction.
More generally if every omitted vertex is on a single unary chain above p and its multipliers m_j keep the shadow phase theta_j=m_j theta_{j-1}-1 in (0,1] starting theta_0=U/G, then with L=prod m_j, V'=translation, the same source computation yields
 (5^e+2^a+1)/2=L U-G V'=G theta_final<=G<M,
where sqrt(1280 D M^k L)>M as above. Thus no such complete exterior, of any length. The first actual exit from shadow interval cannot be <=0: the actual partial normalized product would be <=640/939, whereas every actual downward-closed partial forest has normalized value >=f_all>640/939. Any such exit must exceed 1. If other omitted components or branching occur, this single-chain argument does not apply.

Consequently every single-open zero state in an actual solution must have at least one omitted critical vertex (leaf, branch, or unary multiplier !=2), obeying (F). It cannot be resolved merely by lengthening any multiplier-two chain. This is all-size exclusion of the modal-exterior regime. This does not bound how many further critical vertices or their scales can occur.

## 6. Scope and sources
All deductions use the actual odd-a assigned H2 identities and unique prime supply. No unconditional upper bound on X,a,e or complete proof. Multiple open blocks may cancel by cross factors per (A); high nonmodal exterior not excluded. No Lean verification. No exhaustive priority claim.
- Joint rational peeling: https://github.com/miracleyacchi-lab/open-math-research/tree/f4573c9605611c76ee4572fb25a946d40e4b435f/Erdos1052/Reports/joint-rational-peeling-20261215
- Joint prefix complexity: https://github.com/miracleyacchi-lab/open-math-research/tree/7264e8c54d3e2c998b88fe12455feb0592a23621/Erdos1052/Reports/joint-prefix-complexity-20261215
- Previous single-source exact cancellation and auxiliary period methods: cancel_period/PROOF.md; mixed_ray_irrationality/PROOF.md; here source ratio is the joint fixed 640/939 and denominator is cut-root product, not previous single-source cancellation.
- Official H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Exact checker verifies finite minimization and algebraic identities; no finite search treated as general UPN proof.
