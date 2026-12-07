# Signed ordinary-charge cores and the derivative numerator (2026-12-07 JST)

M: elementary paper proofs and deductions from identified prior paper results. C: exact finite controls. O: literal H2 and the original Erdos 1052 remain open. Starting main 4f1c3c28c7fa98854922a304841c095fc3aca890, ledger 476de074781e71a3a68c3964ac00ff5b94e6d89a. Target is the original H2, with both e parities, e>=41, 8 not dividing e, and all saved filters unchanged. No absolute numerator or exponent bound is asserted.

## 1. Notation and inherited inputs

Exact E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
a,e>=1, P distinct primes outside {2,5}. Complete ordinary rows p+1=2^h_p 5^w_p prod_child q give two disjoint complete source forests D2,D5 with unique ordinary supply. F(S)=prod_(p in S)(1+1/p), H(S)=sum h, W(S)=sum w. Put c=v5(2^a+1), X=c+W(D2), Y=H(D5). Then H(D2)=a-Y, W(D5)=e-X, Y=floor(log2(5^X)), and
(1+2^-a)F(D2)=5^X/2^Y, (1+5^-e)F(D5)=2^(Y+1)/5^X.
In particular X>=1. For 8 not dividing e, D5 contains the complete base forest of 5^1+1, 5^2+1, or 5^4+1 according to the dyadic layer of e. Their abundances are 4/3,16/13,320/313, respectively. Thus F(D2)<313/160.

Use derivative-denominator-20261207/PROOF.md: the integer k_p=5 P_{p,U}(2,5)-W(T_p)p for a complete root tree T_p obeys 0<=k_p/p<39/100, and k_p>0 exactly when W(T_p)>0. With epsilon_U(D2)=N/D in lowest terms (zero is 0/1),
D=prod_(charged roots p) p, N=sum_(charged roots p) k_p D/p.
Consequently a root in the complementary charged group contributes at least the product of any disjoint selected group. Also N>=sum_root W(T_p)=X-c. For r>=2 charged roots, N>=max p and AM-GM gives N^r>=r^r D^(r-1); in particular N^2>=4D.

The earlier signed-charge-cores-20261204/PROOF.md is odd-e only. Its pure gap at 5/4 is reused, but the even-e signed order argument below is new relative to that report. The earlier signed-all-parity-20261205/PROOF.md proves positive TOTAL charges in both halves; direct 5 charge alone had not been eliminated there. We rederive the required positivity of ordinary charge for the large branch.

## 2. Both signed halves have positive ordinary charge on every e parity

Assume a=2s, s=2m+1 odd, m>=16 (a>=66), 8 not dividing e.
Set A_d^eps=2^d+eps*2^((d+1)/2)+1 for odd d, chi(d)=(-1)^((d^2-1)/8), B_d=A_d^(-chi(d)), C_d=A_d^chi(d).
The signed factors are odd, coprime, and B_d C_d=2^(2d)+1. B_1=1,C_1=5; B_3=13,C_3=5; B_5=41,C_5=25.
For odd t, A_d^eps divides A_(dt)^(eps chi(t)). Indeed set x=2^d,y=2^((d+1)/2) modulo A_d^eps, so x^2=-1,x+eps*y+1=0. For t=1,5 mod8 the transported numerator reduces to x+eps*y+1, for t=3,7 mod8 to -x-eps*y*x+1=x^2+1. Thus B_d and C_d divide their respective halves at s whenever d|s, and all 5 factors are in C_s.
The binomial expansion of 4^s+1 modulo25 gives c=1 when 5 does not divide s, and modulo125 after writing s=5t gives c=2 when 5 exactly divides s. If 25 divides s, both 41 and101 divide 2^50+1, hence 2^a+1; both rows supply 3, impossible. Consequently c=1 or2.

For a signed half E_d=A_d^eps put f_d^eps=E_d/2^d=1+eps*x_d+x_d^2/2, x_d=2^(-(d-1)/2). Complete root-factor decomposition and telescoping give U_E=f_s F(S(E_s))=5^(direct+ordinary charge) 2^(H-s). Each U_E is >1/2 and <2 because x_s<=2^-16 and (1+2^-16+2^-33)*313/160<2.

### B_s cannot be pure

If B_s has zero ordinary charge (it has no direct 5 charge), U_B must equal 1. Its sign must be minus. Then H(S(B_s))=s, F(S(B_s))=1/f_s^-. Every pure leaf 2^h-1 obeys 2^-h<=1-f_s^-<2^-m, so h>=m+1. Since 2(m+1)>s, exactly one leaf is possible and the whole forest is one path, with prime root B_s.
Minus B_s implies m=0 or3 mod4. Its forced child is q0=(B_s+1)/2=2^(2m)-2^m+1. If m=3 mod4, q0>3 divisible by3. Otherwise m=0 mod4; forced labels q_j=2^(m-j)(2^m-1)+1 for 0<=j<m follow since q_j+1=2q_(j+1), q_(j+1) odd and 5-free. If 5 divides m, putting u=2^(m/5) gives proper divisor u^2-u+1 of q0=u^10-u^5+1 (u^3=-1 modulo that divisor). Otherwise m mod20=4,8,12,16 gives respectively j=1,4,5,4 with 11|q_j>11. These j<m since m>=16. Contradiction. This reproduces the prior minus-half argument for the present domain. B_s has a charged ordinary root tree.

### C_s cannot have only its direct 5 charge

If its ordinary charge is zero, U_C=5^c 2^(H-s). Since U_C>=f_s>1-2^-16 and U_C<2, the only possibilities are U_C=5/4 for c=1 and 25/16 for c=2.

If c=2, 41 belongs to B_s since B_5=41 and 5|s. Its complete tree uses 3 and7, so C_s is 3-free. The inherited pure 3-free cap from zero-charge-quotient-rigidity-20261207/PROOF.md section2 is F<=767725404160/576249850323<4/3. But F(S(C_s)) >= (25/16)/(1+2^-16+2^-33)>4/3. Contradiction.

If c=1, F(S(C_s)) must be in [L,U] where
L=2147483648/1718013133, U=16384/13107, U<4/3.
Thus 3 is absent even when e is even. The prior odd-e pure-gap proof applies to this HALF using only its 3-freeness, not to the whole D2. Here are its elementary exact bounds. In a pure 3-free forest all labels are 1 mod3, all h are odd, and leaves can only be 7,31,127 or Mersenne primes of exponent>=13. Select one child at each nonleaf; disjoint paths start at distinct leaves, and a path starting at p contributes at most (p+1)/(p-1) by p_next>=2p-1. The high leaves together contribute <=V=3072/3071 using sum 2^(1-h) over odd h>=13.
- 13 absent: continuation of7, if any, >=223 (unary 13 absent,55 composite; branching other child>=19); upper (8/7)(224/222)(16/15)(64/63)V=134217728/107377515<L.
- 13 and31 present: lower (16/13)(32/31)=512/403>U.
- 13,103,127 present and31 absent: lower (128/103)(128/127)=16384/13081>U.
- 13,103 present,31,127 absent: continuation above103 >=823 (205 composite or larger unary/branch); upper (128/103)(824/822)V=524288/420727<L.
- 13 present,31,103 absent: continuation above13 >=1663 (25,415 composite,103 absent; other branch has leaf>=127). If127 is present its continuation >=3301 (253,1015 composite; another child cannot be7 already supplied by13, hence >=13). Upper (16/13)(1664/1662)(128/127)(3302/3300)V=872415232/701800275<L.
The five cases exhaust membership. The unary links 13->7 and103->13 are exact complete rows, so selected paths preserve those links. Missing continuations or absent optional leaves only decrease upper bounds. Contradiction.

Thus BOTH halves contain an ordinary root whose complete tree has W>0. This applies to all e parities allowed by 8 not dividing e and uses no cap on a,e,X, leaves or degree.

## 3. An exact signed order core on all parities, and a linear numerator bound

For any ordinary root p of 2^(2s)+1, ord_p(2)=4 d_p for some odd d_p|s. It divides its own signed half at d|s iff d_p|d: this follows from the order criterion for 2^(2d)+1 and the signed divisibilities and coprimality just proved. The ordinary source roots are squarefree by unique supply, so the quotient of the signed factor at s by that at d has precisely the additional roots and disjoint complete descendant trees.

We record a local pure signed-quotient lemma. Let d|s, d<s, d>=7, x=2^(-(d-1)/2), y=2^(-(s-1)/2)<=x^3/2. Let R=f_s^eta/f_d^eps be its normalized integer quotient value. Then 1-x<R<1/(1-x). If this quotient has zero DIRECT AND ordinary charge and R F(Q)<2, its dyadic normalization R F(Q) is exactly 1 (the lower bound exceeds1/2). If eps=-, R>1, impossible. If eps=+, the exact elementary inequalities give
1/(1-2x/3)<F(Q)=1/R<1/(1-x).
For example (1-2x/3)f_d^+ - f_s^+ >= x/3-x^2/6-5x^3/6-x^6/8>0 for 0<x<=1/8. The upper bound excludes3 since x<=1/8. Pure leaves have distinct odd prime exponents h>(d-1)/2. In the absence of a leaf h=(d+1)/2, all such odd h are at least (d+3)/2, and the disjoint path product bound yields F(Q)<=1/(1-2x/3) by summing 2^(1-h). Contradiction. In particular eps=+ requires (d+1)/2 to be an odd prime. This is the inherited signed quotient mechanism with its normalization hypothesis explicit.

### Case c=1

The ordinary product of all binary true roots is (2^(2s)+1)/5 =1 mod3. At most one root can be 2 mod3 since each such root supplies3, and root3 cannot divide 2^(2s)+1. Hence every root is 1 mod3, including in the even-e branch. Thus B_d=1 mod3 for every d|s. Direct calculation gives B_d=1 mod3 iff d=1 or3 mod8.

Let R_B be the charged ordinary roots of B_s. Define d_B=lcm_(p in R_B) d_p. It divides s. B_1 has no ordinary roots and B_3 has only the pure tree13->7, so d_B>=9 (possible residues 1,3 mod8). If d_B<s then B_s/B_(d_B) has no ordinary or direct charge, since every charged root already belongs to B_(d_B).

The pure quotient's normalized value R F(Q) is <2: for d_B>=13, use F(D2)<313/160 and R<64/63; for d_B=9, f_9 F(S(B_9)) >=(481/512)(16/13)=37/32>1, and U_B<2; for d_B=11, f_11>1 and F>=1, again U_B<2. This includes every remaining d_B. The local lemma forces B_(d_B) to have plus sign and (d_B+1)/2 odd prime. But plus sign for d_B=1 or3 mod8 occurs only at3 mod8, giving even (d_B+1)/2>=6. Impossible. Hence
s=lcm_(p in R_B) ord_p(2)/4.
This extends the earlier odd-e order-core identity to c=1 with either parity of e on the stated large branch.

Since C_s also has a charged root, the numerator formula implies N>=prod_(p in R_B)p>=4 prod_(p in R_B)d_p+1>=4s+1. Thus a<=(N-1)/2.

### Case c=2

Here 5 exactly divides s. The unique root 2 mod3 is41 (already a true B_5 root); all other roots are 1 mod3. For every d|s divisible by5, B_d contains41 and B_d=2 mod3, hence d=5 or7 mod8. Define R_C as charged ordinary roots of C_s and d_C=lcm(5,{d_p:p in R_C}). It divides s and exceeds5, since C_5=25 has no ordinary roots and R_C is nonempty. Thus d_C>=15. If d_C<s, the quotient C_s/C_(d_C) has no ordinary charge and no direct charge: both direct valuations equal2 because 5|d_C and25 does not divide s. The normalized value is <2 by x<=1/128 and F(D2)<313/160. The local lemma forces plus sign for C_(d_C) and odd prime (d_C+1)/2. For d_C=5 or7 mod8, C plus occurs only at7 mod8, so (d_C+1)/2 is even>=8. Contradiction. Hence
s=lcm(5,{ord_p(2)/4:p in R_C}).
This case does not assert that ordinary roots of C_s alone capture the factor5 of s.
The charged B_s supplies a complementary term of N, so N>=prod_(p in R_C)p>=4 prod d_p+1>=4s/5+1. Therefore a<=5(N-1)/2.

Both inequalities are universal on the stated signed branch, not a uniform bound on N.

## 4. Bounded-numerator escape can only remain in two exponent shapes

Here retain the full literal H2, including both parities of e. Use the prior packet results, not a new claim to reprove them: direct-root-charge-20261207/PROOF.md M1,M2 for odd a; divisibility-transfer-20261205/PROOF.md high-dyadic packet criterion and charged-order-quadratic-20261205/PROOF.md high-dyadic prime-power layers. Their hypotheses are exact E and the stated literal filters, which we keep. A binary packet Phi_(2bd)(2) with a=b*u,b=2^v2(a),d|u has disjoint complete roots and ord_p(2)=2bd. Odd-a squarefree nonbase packets and prime-power packets are charged. At b>=8, every squarefree packet (including base d=1) and every even-radical packet is charged; no two consecutive prime-power layers are pure. None of those facts bounds an arbitrary root order.

Odd composite a: if at least two distinct prime factors, select a charged root from each maximal prime-power packet and another from squarefree packet q1 q2. The latter is distinct and provides the complementary numerator term. Thus N>=prod selected maximal-prime-power roots>=2^omega(a)*a+1. If a=q^j with j>=2, the top and lower prime-power packets both charge, giving N>=2a+1.

High dyadic b>=8 with u>1: if u has >=2 distinct prime factors q_i, choose indices d_i=q_i^j_i q_(i+1) cyclically, retaining distinct indices only. These have even radical and their lcm is u. Select a charged root in each; the base packet supplies another charged root. Hence N>=2bu+1=2a+1. If u=q^j and its top packet is charged, the base again gives N>=2a+1. If the top is pure, j>=2 and preceding packet charged, so N>=2b q^(j-1)+1 and ab<=((N-1)/2)^2. This is a necessary estimate, not a solution of the pure-top case.

The literal H2 excludes v2(a)=2. Signed a<66 and a=1,2 are bounded already. It follows that if N<=K (K>=1) then every a other than odd primes and pure powers of2 satisfies
a<=max(64,5K/2,K^2/32).
The high-dyadic quadratic term uses b>=8. This is an explicit conditional bound without any new bound on K. An unbounded-a sequence with bounded N must eventually consist of the two remaining exponent shapes, and may be thinned to either one.

Also X<=N+c<=K+2 (for nonsigned a direct charge c=0). Thus Y bounded. For completeness the elementary fixed-count argument gives a very coarse e bound: the components consisting of 5^e and all D5 primes have count m<=Y+1 and product of abundance factors T5=2^(Y+1)/5^X<2. In increasing order x_i, each incomplete prefix product is strictly below T5, with gap at least 1/(5^X B_i) where B_i=prod of prefix x_i. Gap is <2m/x_(i+1) by elementary product comparison. So B_(i+1)<2m5^X B_i^2, giving
5^e <= (2(Y+1)5^X)^(2^(Y+1)-1).
This is a reconstructed fixed-count argument, not claimed sharper than prior fixed-transfer e bounds. In particular bounded N forces bounded e and transfer, but does not by itself exclude the two binary shapes.

## 5. Structure of the one-root residual with bounded numerator

The following new path formula is for arbitrary genuine complete ordinary trees. For a charged vertex v in a tree rooted at p, the exact rootward recurrence p_next=m_i p_i-1 (m_i=(p_next+1)/p_i>=2) gives
p=A_v v-B_v, A_v=prod m_i, 0<=B_v<A_v.
For v=p use A_v=1,B_v=0. The path abundance is A_v(v+1)/p by telescoping. The inherited derivative formula consequently becomes the exact integer identity
k_p=sum_(v:w_v>0) w_v(A_v+B_v).
Therefore A_v<=k_p/w_v and v>=p*w_v/k_p. If two charged vertices u,v are incomparable, their product <=p, since a parent label exceeds the product of its ordinary children. Consequently p<=k_p^2 for any such pair. If p>k_p^2, ALL charged vertices are on one ancestor path, and the entire ancestor closure of the lowest charged vertex r is just that path. Each off-path child of an ancestor strictly above r has label<=k_p, because its label divides that step's m_i<=A_r<=k_p. Off-path components there are pure, hence their complete descendant labels bounded as well. The path has length <=floor(log2 k_p). The only unrestricted pure child product of the charged footprint is at the bottom r. This is not a claim all pure roots of the full source are small.

For a sequence of actual H2 with a->infinity, N<=K, the earlier charged-order quadratic theorem forces D unbounded. More explicitly a*2^v2(a)<=max({10} union {ord_p(2)/2:p|D})^2; if there are at least two charged roots then each p<=N and a bounded. Thus eventually there is exactly one charged root p=D->infinity, k_p=N<=K. All its positive-charge vertices tend to infinity at least as p/K, and for p>K^2 form the path above. There are finitely many possible rootward multiplier words (each integer>=2 with product<=K), their off-path labels, and their own charges. After thinning, fix the word A,B and the bottom positive charge w<=K. The source root then has exact form
p=A 2^h 5^w J-(A+B),
where J is the full ordinary pure-child root product at r. All other unrestricted full-source components are pure. The unbounded J is not assumed to be a smooth number or bounded.

In the pure-dyadic residual a=2^t, ord_p(2)=2^(t+1), so p=1 mod2^(t+1). Thus
2^min(t+1,h+v2(A)) divides A+B+1.
Since 0<=B<A<=K, A+B+1<=2K. For sufficiently large t, this forces h+v2(A)<=floor(log2(2K)). Hence if the bottom charged vertex is a leaf (J=1), p<=2K^2 5^K, contradiction to divergence. On that residual with bounded numerator the bottom must be internal, and its pure-child root product must diverge; its own binary height and all upper charged-path multipliers are bounded. Odd prime a is not eliminated.

The conditional numerator analysis is NOT a proof that N itself is bounded. The original H2 also permits N->infinity, unrestricted pure components, and all preceding gaps. No new solution or completion percentage is asserted.

## 6. Sources and verification

Prior inputs at starting snapshot: derivative-denominator-20261207/PROOF.md (blob b062d633f902221b7f2a99e55b8438a0d346190b), charge-footprint-20261207/PROOF.md (a587debed554c85a897d5a1895c0d93f71fedfc1), signed-charge-cores-20261204/PROOF.md (401c64b533396744af226521780a36efbc7d22c3), signed-all-parity-20261205/PROOF.md, zero-charge-quotient-rigidity-20261207/PROOF.md (1688297e2e37cb7c242ff30cb8b10e3c79ff975f), direct-root-charge-20261207/PROOF.md (652d9ceabfa8fdd846d8c893754ab13c0fa8bf72), divisibility-transfer-20261205/PROOF.md, charged-order-quadratic-20261205/PROOF.md (d1078203b3ba69b27e8f7e42204b5361d77cb6a5), plus targeted ledger comparisons. The earlier pure 5/4 gap and quotient estimates are reproduced, not counted as new worldwide theorems. No claim archive-wide reproof. Public source search https://www.erdosproblems.com/1052 and formal-conjectures current search remain OPEN; https://arxiv.org/abs/2605.20475 abstract expressly does not prove finiteness. No new external analytic theorem invoked.

Executed standard-library Python exact controls: verify.py SHA256 6f35b5c84d51ed0ca37b77f3aa3a85920702e545bc73a948b980a12592442f6a, exact output SHA256 8fc9e2e23f8aa603e5d26169895b612099591419ce869edc90ab154aa70649e3. 2663 local genuine trees,2331 charged,3542 marked-path identities,272 incomparable charge pairs,769 p>k^2 cases,75 bottom charged leaf cases among them;100 disjoint forests,92 multi-charged,1476 signed transports,216 signed ratio inequalities,6 abstract exponent covers,20 modest signed-source factorizations. Only 5 locally admitted signed sources within abundance/charge filters, all below the theorem's a>=66 range; explicitly ZERO full source controls in its large domain and ZERO H2 witnesses. The known Wall a18,e4 is outside H2. Finite controls check identities and constants, not the universal theorem. The full local executable and output are supplied to the user; compact record is stored here. No independent external review, no Lean/Lake executable, no new kernel checking or formal acceptance. All universal proofs are paper-level. No official submission, old-repo, role/lease or automation changes.
