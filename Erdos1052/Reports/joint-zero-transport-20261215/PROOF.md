# Smooth-resource transport between arbitrary joint exact zeros
2026-12-15 JST. Continuation of joint-zero-return (d8cfcf09fb27f2a105938832bb2760e8757ddbfd). New exact balance between successive (or any two) grouped joint zero states, including a bottom-subtree cancellation and mandatory ancestral transfer after period-width-dependent expansion. Applies to arbitrary numbers of open blocks. Not an unconditional X,a,e upper bound.

## 1. Setting and monotonic actual completion
Same actual assigned odd-a single-five H2, isolated binary 3 and fixed five 313->157->79 removed; all remaining ordinary labels are distinct primes >=7, excluded 313, with unique supply, p+1=m_p prod children, m_p=2^h5^w, h>=1,w>=0. Work on downward-closed prefix p<=B=2^X, with any fixed folded representation (base rows and disjoint unary repeated blocks) as in joint-rational-peeling. For block j, let M_j period product, k_j repetitions, theta_j=U_j/G_j=V_j/(M_j-1) in lowest terms, G_j odd, q_j bottom actual prime, C_j=G_jq_j-U_j>0, p_j=(C_j M_j^k_j+U_j)/G_j actual last label. T_j=U_j/(C_j M_j^k_j). Each block is open over one contiguous scale interval (k_j>=2); at an open state complete the block through all actual repeats to define the actual cut. Before opening, exactly the initial b_j<t_j direct rows (if any) have been restored; after closing, all rows are restored. Ancestor first corrections have strictly larger scales than descendant closing scales. Consequently actual completed cuts are downward-closed and nested monotonically as grouped scales increase. Open blocks at a state are incomparable.

Fix ANY two distinct grouped joint zeros, f^*=640/939, in increasing scale order in this SAME representation. Let C1 subseteq C2 be the completed actual cuts, O1,O2 their open sets, I=O1\O2 closed opens and J=O2\O1 new opens. Let D=C2\C1 denote newly added actual vertices, and F_D=prod_{p in D}(1+1/p), D_D=prod_{p in D} m_p. Distinguish D (set) from D_D (integer smooth product). Write P_s=prod_{j in O_s}(1+T_j) for s=1,2. At each zero the completed inverse abundance equals (640/939)P_s. Thus EXACT
 F_D=P_1/P_2=prod_{i in I}(1+T_i)/prod_{j in J}(1+T_j).       (1)

## 2. Both closing and opening compulsory, strict decrease of correction
If I is empty but J is nonempty, (1) gives F_D<1, impossible.
If J is empty but I is nonempty, v2(F_D)=sum_{p in D}h_p>=0, whereas v2(1+T_i)=-(k_i v2(M_i)+v2(C_i))<0 because numerator G_i p_i is odd. Contradiction.
If I,J both empty, (1) gives F_D=1, hence D empty. No distinct grouped states can have identical open sets AND identical completed cuts: each intervening restored correction either adds actual rows (base/direct/opening) or closes an open; a newly opened and then closed block adds its actual rows permanently. At a tie each affected row or block moves forward, not backward. Therefore I,J both nonempty for every pair. J nonempty guarantees D nonempty since some remaining repeated rows were absent at the first state (before opening j only first <=t_j-1 direct rows). In particular P_1>P_2. This is stronger than mere distinctness of open sets: neither includes the other. Each block enters and exits at most once among the zero states, so if there are z>=1 zeros and b0 original blocks, z<=b0-|O1|+1. At each transition g1-g2=P2(F_D-1)>1/B (each new p<=B and P2>1).

## 3. Exact 2,5-smooth resource identity
For integer n>0 define s(n)=2^v2(n)5^v5(n), and for positive rational n/d extend s(n/d)=s(n)/s(d). It is multiplicative, independent of reduction. Define
 mu_j=M_j^k_j s(C_j)/s(G_j)>M_j^(k_j-1)>1
for every open block, since s(G_j)<=G_j<M_j. Then s(1+T_j)=1/mu_j because p_j is outside 2,5 and numerator G_j p_j. Also s(F_D)=D_D because each p in D is outside 2,5. Taking smooth parts in (1) gives
 D_D prod_{i in I} mu_i = prod_{j in J} mu_j.              (2)
At each zero with completed smooth product D_in, same argument gives D_in=prod_{j open}mu_j/640, since s(640/939)=640. Hence the open smooth mass strictly increases along zeros although real correction P strictly decreases.

For j in J let Mpre_j be product of those initially restored direct multipliers at the FIRST state (empty product 1). These are an initial portion of one copy of the word; Mpre_j<=M_j, and in fact <M_j. New actual repeated rows of j have smooth product M_j^k_j/Mpre_j. New opens are disjoint. Let D_other be the smooth product of newly added actual rows excluding these remaining repeated rows of all j in J (so includes newly completed lower subtrees and other new rows). Then (2) cancels all NEW repeated-copy products:
 D_other prod_{i in I} mu_i =
    prod_{j in J} [Mpre_j s(C_j)/s(G_j)].                   (3)
In particular
 ln D_other + sum_{i in I}(k_i-1)ln M_i
    < sum_{j in J} (ln M_j + ln G_j + ln q_j).             (4)
This is all-size and independent of the NEW repetition counts. For each val separately, (3) also states, with H_j=v2(M_j), W_j=v5(M_j):
 H_other+sum_I(k_i H_i+v2 C_i)=sum_J(v2 Mpre_j+v2 C_j),
 W_other+sum_I(k_i W_i+v5 C_i-v5 G_i)=sum_J(v5 Mpre_j+v5 C_j-v5 G_j).
The latter summands are signed: no assertion that v5 credits are individually positive. Combined mu is always >1. D_other includes exactly rows outside new repeat interiors, not necessarily ALL exterior of the first cut.

If there are z>=2 successive zeros, sum (4) over their transitions. A block enters J at most once and exits I at most once since opening interval contiguous. Therefore
 sum_transitions ln D_other + sum_{all exits i}(k_i-1)ln M_i
    < H0=sum_{original j}(ln M_j+ln G_j+ln q_j).
This caps aggregate closed-repeat cost and non-new-repeat exterior expenditure independently of EVERY k_j (but depends on periods and bottoms).
Expand every original block with (k_j-1)ln M_j<=H0 into actual base rows. Every surviving zero-to-zero transition would contain at least one closed open i with cost>H0, impossible by (4). Hence at most ONE grouped zero in the expanded representation. Number of base rows increases at most factor max(1,ceil(1+H0/ln2)) in K. This is not zero-free; one zero still obstructs ordinary rational peeling. This is a structural reduction without invoking Matveev.

## 4. Bottom-subtree cancellation and ancestral link condition
Refine (3) to avoid original bottom heights on the RHS if no nesting. Fix j in J and let x_j be actual label after its Mpre_j initial direct rows, or q_j if none. Finite affine recursion with multipliers >=2 implies
 x_j >= (q_j-1) Mpre_j +1, hence Mpre_j q_j <= (7/6) x_j.
For justification theta_pre in (0,1] when nonempty, and x_j=Mpre_j(q_j-theta_pre)+theta_pre; also q_j>=7.

The complete descendant subtree of x_j is in C2. Its intersection with C1 is downward-closed, with maximal component roots precisely some roots of C1: no ancestor outside that subtree can have been restored in C1. Indeed if any such ancestor had been restored, x_j's block would be fully closed at the first state by scale order, contradicting j newly open. If Mpre empty, x_j=q_j may have been only partially included; if x_j in C1, x_j must itself be a cut root, since the next direct row of its block is not restored. All new rows in this descendant subtree belong to D_other, NOT new remaining repeated rows of j. Because new open blocks are incomparable at C2, these subtrees are disjoint and no remaining repeat rows of another new open belong to them.

Let D_below,j be smooth product of subtree rows newly added between cuts, and R_old,j product of included C1 roots in that subtree; empty products 1. By cancellation of actual rows,
 x_j F_{new subtree}=D_below,j R_old,j, hence x_j<=D_below,j R_old,j.
Let D_below=prod_J D_below,j | D_other. At first zero write A1 for product of non-open cut roots, so existing 939 A1 | prod_{i in O1}G_i. Let L subset I denote old CLOSED opens whose actual top p_i is in one of these x_j subtrees (ancestral link from i to new j). An old surviving open cannot occur there by incomparability at C2. Thus prod_J R_old,j <= A1 prod_{i in L}p_i. Use C_j<=G_j q_j and write Gflat_j=G_j/s(G_j). Equation (3) gives
 (D_other/D_below) prod_{i in I\L} mu_i prod_{i in L}(mu_i/p_i)
   <= (7/6)^|J| A1 prod_{j in J} Gflat_j.                 (5)
This bound cancels potentially very large new q_j and below-subtree weights, explicitly exposing every old closed open that feeds a new one.

If L empty, then
 (D_other/D_below) prod_{i in I} M_i^(k_i-1)
   < (7/6)^|J| A1 prod_{j in J}G_j
   <= (7/6)^|J| prod_{i in O1} G_i prod_{j in J}G_j /939
   < (7/6)^b0 prod_{original j} M_j /939.                 (6)
No lower/bottom primes or exponent parameters on RHS except original periods. Let S0=sum_original ln M_j and K original representation complexity. Expand every original block with (k_j-1)ln M_j<= S0+b0 ln(7/6) into actual rows. Because at each transition I nonempty, (6) contradicts survival of all closed opens if L empty. Hence EVERY pair of distinct zeros remaining in expanded representation requires at least one ancestral link from a closed original block to a newly opened original block. Expansion complexity factor <=max(1,ceil(1+[S0+b0 ln(7/6)]/ln2)). If original blocks are pairwise ancestry-incomparable, L must be empty, so at most one zero after this cheaper expansion, even with huge bottom primes. Without expansion, (5),(6) apply directly. This result does NOT assert existence of a single nested chain through all transitions (links can use different blocks). No general lower bound on mu_i/p_i>=1: such a step would be invalid because nonsmooth C_i may be large. No inference that exterior prime count or transfer X is absolutely bounded.

## 5. Scope and sources
These transport equations control replenishment BETWEEN exact-zero states. A first zero can remain, after which the actual forest can have many omitted labels but no further exact zero; the bounds do not preclude that case. Arbitrary nonmodal exterior and arbitrarily many nested blocks remain possible at the level of current necessary inequalities. No proof of H2 closure, absolute X,a,e bound or Lean check. 
- Joint zero return: https://github.com/miracleyacchi-lab/open-math-research/tree/d8cfcf09fb27f2a105938832bb2760e8757ddbfd/Erdos1052/Reports/joint-zero-return-20261215
- Folded cut and grouped scale order: https://github.com/miracleyacchi-lab/open-math-research/tree/f4573c9605611c76ee4572fb25a946d40e4b435f/Erdos1052/Reports/joint-rational-peeling-20261215
- Actual cut completion and 939A divisibility: https://github.com/miracleyacchi-lab/open-math-research/tree/8974f33e4c15d186acf79a3a0a2c81417a7be6d8/Erdos1052/Reports/joint-zero-frontier-20261215
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
