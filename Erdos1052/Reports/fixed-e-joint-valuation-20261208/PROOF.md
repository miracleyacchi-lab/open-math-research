# Fixed-e joint valuation cone and bounded-seed periodic suffix rigidity

2026-12-08 JST. Status M/C/O: paper theorem, exact finite regression; general fixed-e finiteness and H2 remain open.

## Continuity and scope

Start ledger f9f31e10342707e7a89b27c397d13f68f6d75d3d (1,554,862 characters, 4982 lines) retrieved; exact H2 declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985 read unchanged, both e parities and all original filters. Prior fixed-e periodic valuation cone proof 085802a0ca61e34b344ee9f218f860721efae63c read in full; earlier fixed-e compression, source-core, adaptive alphabet, path/quotient and prime-reuse results compared by relevant ledger sections. Workflow/source/verification read. Not archive-wide independent reproof or world-priority claim. Public #1052 https://www.erdosproblems.com/1052 and Formal Conjectures research-open checked; outside working report https://erdosproblemaday.com/report/1052 retains fixed-count equivalence. Subbarao, Cook, Newberry, Weber, On Unitary Perfect Numbers, Delta 3 (1972), pp22–26, https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf, text and printed p24 image checked: finite exclusions for v2(n) and component count, not fixed-e general finiteness; corrects an earlier product comparison. Previous broader literature audit inherited. No external deep theorem used below.

## 1. Joint valuations of an active antichain

Assume positive exact E, all parities, distinct ordinary primes outside {2,5}. Keep definitions D2,D5,X,Y,c,H,W from prior proof: W(D2)=X-c, H(D2)=a-Y, T=5^X/2^Y, Y>=1 and X<=e. Fix ANY decomposition into individual marked vertices and disjoint pure unary periodic blocks. Block j is k_j>=1 repetitions of positive integer height word h_1,...,h_d, with A_j=2^s_j, B_j=sum of powers of 2 at proper suffix sums, f_j(p)=A_j p-B_j. Input p_j is an actual ordinary prime just below the block, with complete original subtree T_j. Set H_j=H(T_j), W_j=W(T_j), D_j=(A_j-1)p_j-B_j>0 and

mu_j=v2(D_j)-H_j,
nu_{ell,j}=v_ell(D_j)-v_ell(A_j-1) for odd prime ell.

Use the previous exact dyadic cluster system, including slack y_j>=s_j where y_j=k_js_j. Any nonzero nonnegative kernel direction yields the inherited rational limit identity

T=F(C) prod_(j in I) p_j(A_j-1)/D_j
 = 2^H(C) 5^W(C) prod_(j in I)(A_j-1)/(R_0 prod_(j in I) D_j),

where C is a fixed downward-closed subset of original genuine forest, I consists of active blocks (input and every word height fixed, y grows), and R_0 is the product of roots of C other than active inputs. I is a nonempty antichain of input vertices: active input subtrees T_j are disjoint and contained in C, since any ancestor of a growing output cannot stay fixed. No primality assumed along real deformation; all actual labels below are original genuine primes.

Taking exact valuations gives

sum_I mu_j = Y+H(C)-sum_I H_j >=Y,
sum_I nu_{5,j}=W(C)-X<=-c,
sum_I nu_{ell,j}=-v_ell(R_0) in {0,-1} for every ordinary prime ell.

The ordinary sums equal zero for ell absent from D2 (in particular ell in fixed D5), or ell contained in any active input subtree. These are simultaneous constraints on one antichain, not merely existence of a bad five-valuation block. For finite nonnegative weights lambda_ell on odd primes, let score_j=mu_j-sum_ell lambda_ell nu_{ell,j}. Then every direction requires sum_I score_j>=Y+lambda_5 c. If the maximum weight of an antichain of candidate active inputs is smaller, no nonnegative direction. Negative scores may be omitted (empty antichain allowed). Exact antichain maximum via bottom-up DP: at a candidate vertex choose max(0, its score, sum of best child values); at a noncandidate vertex sum child values. If several candidate blocks share an input (not needed for disjoint decomposition) take maximum score there. Ordinary valuation zero at primes absent from D2 also permits arbitrary signed lambda at those primes. Local control p=19,H=2,W=1, word [1] twice (37,73 prime), has mu=-1,nu5=0: five-only bad, but harmless to the mu antichain test. Not a whole E solution.

## 2. Exact backward-word reconstruction with bounded seed

For ANY actual block with mu>0, write H=H_j,W=W_j,p=p_j, omit j. Since F(T)>1, p<2^H5^W. Let infinite suffix sums of repetitions of the word be 0,t_1,t_2,... strictly increasing (periodic increments read backward). Let t<H be the largest suffix sum strictly below H, and let h0 be the full height just before the final suffix of height t. Put u=H-t, 1<=u<=h0, eta=h0-u. Form g by the shortened first height u followed by that full suffix of height t, so g(x)=2^H x-C_g, where C_g=sum_(suffix sums <H) 2^t, 0<C_g<2^H. The full suffix including h0 is ghat(x)=g(2^eta x). Let f_* be the cyclic rotation of the period starting at the first step of ghat, with same multiplier A and intercept B_*.

The condition mu>0 is 2^(H+1)|(A-1)p-B. As A=2^s, modulo 2^(H+1), p is minus the truncated series sum_(i>=0) A^i B (convergent 2-adically; disjoint binary bits at suffix sums). Its bits below H form C_g; bit H is 1 iff eta=0. Consequently b=(p+C_g)/2^H is an integer and

p=g(b), b=ceil(p/2^H), 1<=b<=5^W<=5^X,
b odd iff eta=0 (else b even).

In particular pure input W=0 gives b=1, eta=0, and H exactly a suffix sum of the periodic word. Because f o ghat = ghat o f_* (identical concatenated periodic words),

D=2^H delta, delta=(A-1)b-2^eta B_*>0.
mu=v2(delta), nu_{ell}=v_ell(delta)-v_ell(A-1) for odd ell.

Thus the potentially obstructive starting subtree is encoded by a seed in the FIXED finite set {1,...,5^X}, an exact word suffix and possibly one shortened initial step, no bound on H, height, word length, number of leaves or topology required. This is a forced structure of any block with positive mu, not a claim that arbitrary pure subtrees have this representation. For pure input, delta=f_*(1)-1=sum_i (2^h_i-2)2^(sum of following heights) in the rotated word; at least one h_i>1. The smallest nonzero 2-adic valuation occurs at the last h_i>1. Therefore mu=1+number of trailing unit heights (h=1) in that rotation, in particular 1<=mu<=d.

## 3. Modular orbit transport and absolute small-seed period constraints

Let ell be any odd prime. The cyclic period map f_* is a permutation mod ell. Start the phase-labelled orbit at rational seed xi=b/2^eta, whose residue is defined because ell is odd. It is periodic from the start, with period at most ell full copies. The actual starting p=ghat(xi) is a later point at the phase of f. If the phase orbit ever hits zero, any ell consecutive full copies of the actual word contain a positive-time zero. If p>=ell then all such future labels are strictly larger than ell and cannot be prime. Hence k<ell. This also holds when ell is excluded from the ordinary forest (e.g. 5 or ell in D5), without p>=ell. Without either condition use k<2ell, since two distinct future zero labels cannot both equal ell.

If b has an odd prime factor ell, seed xi is zero mod ell, so k<ell<=5^W<=5^X (p>=b>=ell since g steps increase or stay at1). If b is a power of two, write b=2^v. The first shortened step gives 2^(v+u)-1; if that is1 then b=1,u=1, and choose the first subsequent nonunit step of g (exists since p>=3). In either case a number M=2^j-1>=3, j<=max(word heights)+v, occurs at a phase in the full orbit from xi, and M<=p. Every prime factor ell of M then gives k<ell. In particular ALL positive-mu blocks satisfy

k < 2^(max(word heights)+3X).

For pure input b=1,eta=0, M=2^h_star-1 where h_star is the first nonunit height in the rotated period; it occurs before p in the suffix from1. Thus k<P^-(2^h_star-1), P^- least prime divisor. If h_star composite, its least nontrivial divisor d0 gives k<2^d0. No primality of artificial backward labels required.

Sharper pure-input classification: if any period height is even, starting from1 mod3 all preceding odd multipliers fix1 and the first even one sends1 to0. Thus k<3. If all heights odd but some h=3 mod4, start1 mod5. Heights1 mod4 fix1 until the first height3 mod4 sends1 to2. Next height3 gives0; next height1 gives3, which remains3 under height3 until the next height1 sends3 to0 (periodicity guarantees this next height1). Thus the orbit hits0 and k<5. Therefore **mu>0,W=0,k>=5 implies every h_i=1 mod4**. If also nu5<=0 then d=0 mod4, since f(p)=p mod5 on this residue1 orbit, and if 4 does not divide s then A-1 is a 5-adic unit and nu5>0. This removes all long pure-input periods of length1,2,3 from the JOINT bad (mu>0,nu5<=0) class; it does not imply individual nu5 constraints for other blocks or exclude all active sets. All cases allow arbitrary heights; no imposed numerical cutoff on a or e.

## 4. Improved effective cone bound with an antichain hitting set

Use N=m+sum(d_j+1), L=N+r, K=L^ceil(L/2), J=2N+3X+3 from prior proof. Let S be ANY subset of positive-mu blocks such that the maximum sum of mu over antichains outside S is <Y. Such S always exists (all positive-mu blocks); may be empty even with many five-bad blocks. Every nonzero nonnegative direction requires an active block in S by Section1. For any current equations with RHS bounded by B, choose nonnegative kernel direction of maximal positive support. Coordinates zero in this direction are zero in every nonnegative kernel direction, hence <=KB by prior support elimination/Cramer lemma. Pick active j in S. Its word heights are fixed and <=KB. By Section3 actual k_j<2^(KB+3X), hence actual y_j<=NKB*2^(KB+3X). Add equality freezing this actual y_j. At most |S| iterations suffice, no previously frozen block can be active. With

B_0=J, B_(i+1)=N K B_i * 2^(K B_i+3X),

a<=Y+N K B_|S|.

This improves the previous exponent NK B_i inside the iterated power by removing N, and permits a much smaller set S than all five-bad blocks in some representations (no uniform comparison of their cardinalities asserted). The weighted all-prime antichain test gives direct a<=Y+NKJ whenever its threshold holds. For blocks whose actual k bounded by K0 (e.g. odd seed factor case with K0=5^X, short periods), one may add homogeneous y=k sum h, making that block inactive in every direction. Coefficients now bounded by M0=max(1,K0), so replace K by M0^(L-1)L^ceil(L/2) in the same Cramer bounds. No assumption on the number of such blocks. For direct bound use only candidate active inputs not so constrained. In any direction the number of active charged-input subtrees <=X (disjoint), and for pure inputs sum mu<=sum word lengths, so if none charged active then total pure active period length >=Y. This is a simultaneous count constraint, not a bound on whole forest.

## 5. Limitations and verification

General fixed-e finiteness remains OPEN: no uniform bound on N or arbitrary nonperiodic pure complexity, no forced antichain certificate for all forests, and no exclusion of all possible period seeds/words satisfying the remaining inequalities. Even proving a finite cap for a at each e would not give absolute H2 cap as e varies. No percentage increase, no official submission or lease/role/automation/old-repo changes.

Local Python3/SymPy1.14.0 audit.py executed twice, byte-identical outputs. Primary counts: 4059 constructed suffix controls (162 pure),3955 arbitrary labels,5988 positive-mu reconstructions (385 pure,4440 split initial step),8414 modular phase controls (6545 transported zero collisions),129 pure and477 charged complete prime trees with labels<20000,697 local mu-positive candidates,20 actual admissible local words (2 with >=2 full copies),15 pure local Mersenne caps,4 charged dyadic seed caps,1 charged odd seed cap,18 local words with mu>0 and nu5<=0,1000 exact rational valuation identities,600 antichain DP vs exhaustive checks,3 genuine E outside H2/4 pure block controls. ZERO long (>=5 copies) pure mu-positive local examples, no H2 witnesses; finite computations do not prove nonexistence or the general theorem. Local obstruction example p3,H2,W0, word[2] twice (11,43 prime), mu1,nu5=0, showing positive mu and nonpositive nu really can occur locally. Same implementation replay, not independent full verification. Local Lean/Lake unavailable; no new kernel/axiom audit.

Audit SHA256 27a9ede78f5d30788cee894904452e410cd3a76a7ac02779bff6bc184eb86453, Git blob 95885f3c436f3e09a7b45fe416a8ec2845d97518. Verification SHA256 3ae81ee44597dcd47bacd90488477b5acc2867e1cd6ddad6af6aaaa75d8aa2e8, Git blob 1782b072479010702e503367319f24cc481b2d5b. Full local scripts retained; no reliance on finite tests for universal deductions.
