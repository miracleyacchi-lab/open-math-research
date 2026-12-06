# Switch-corrected two-source phase comparison — 2026-12-07 JST

Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, exact saved declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985. Start ledger 9791a3c91e6b07710bcdb7647f025301cd9895b2. Targeted comparison of joint-phase-loss, joint-uncoloured-core, leaf-retention and completion audit; not archive-wide reproof or a literature-priority claim.

## Exact comparison
Use positive a,e and exact E: (2^a+1)(5^e+1)prod_(p in P)(p+1)=2^(a+1)5^e prod_P p, distinct ordinary primes outside 2,5. Unique ordinary supply gives disjoint complete source forests D2,D5. Write F(S)=prod(1+1/p), H=sum v2(p+1), W=sum v5(p+1). Inherited X=v5(2^a+1)+W(D2),Y=H(D5),T=5^X/2^Y, Y=floor(X log2 5), a>=Y,e>=X>=1, 1<T<2, F(D2)=T/(1+2^-a),F(D5)=(2/T)/(1+5^-e).

Compare arbitrary two exact balances. Let A=D2 intersect D5', B=D5 intersect D2', U_i=D_i minus P', V_i=D_i' minus P. A,B are disjoint downward-closed sets, because children of a retained vertex are fixed and inherit its new colour. For any downward-closed S, cancellation F(S)=2^H(S)5^W(S)/R(S), R(S)=product of intrinsic roots. Put R_A=R(A),R_B=R(B),R=R_A R_B, K=F(B)/F(A), Z=T'/T,Q=Z/K, b=max(2^-a,5^-e), M=max(F(U2),F(U5)).
Exact identities:
Q=F(V2)/F(U2)*(1+2^-a')/(1+2^-a)
 =F(U5)/F(V5)*(1+5^-e)/(1+5^-e').
Therefore 1/[(1+b)M]<=Q<=(1+b)M, and |Q-1|<=(1+b)M-1, b<=2*5^-X. This uses ONLY genuinely absent old labels, not all same-colour losses. If P subset P', every old parent and child are retained, so switches are unions of complete old components; R_A|2^a+1 and R_B|5^e+1.

## Arbitrary pair separation
d=|X'-X|,z=|Y'-Y|. z<=3d and max(5^d,2^z)<2*5^d (also true d=0). K=(2^H(B)5^W(B)R_A)/(2^H(A)5^W(A)R_B) has numerator and denominator <2R by F(A),F(B)<2. R_A,R_B coprime ordinary integers. Q=1 forces K=Z a smooth rational, hence R_A=R_B=1, A=B=empty, then X'=X. Conversely those conditions imply Q=1. In every other case an unreduced denominator of Q is <4R5^d, so
**4R5^d ((1+b)M-1)>=1.**
For uncoloured containment, R>=5^(X-d)/8; equivalently X<=d+log_5(8R). No size, parity, transfer, leaf or depth cap. For d>=1 Matveev rational theorem with t<=3, field degree 1, A_2=1,A_5=2,A_K=1+ln(2R), Bexp=3d and conservative constant 10^12 gives
|Q-1|>exp[-10^12(1+ln(3d))(1+ln(2R))].
In particular containment implies X<[ln2+10^12(1+ln(3d))(1+ln(2R))]/ln5. This permits switched labels to grow, but if R bounded, distinct transfer gaps must grow exponentially; if ln R=O(X^theta), theta<1, at least stretched exponentially. For d=0 with switch use the elementary bound, not the log formula.

## Algebraic phase obstruction with moving switches
Let X_j->infinity and T_j->A0. For arbitrary pairs assume ell_j=limsup_k(M_jk-1)=o(5^(-X_j/2)) and for each j, all sufficiently late k have R_jk<=C_j, ln(2C_j)=o(X_j/ln X_j). K_jk has numerator/denominator <2C_j; at fixed j choose a constant K_j subsequence in k. Then |A0/(T_j K_j)-1|<=b_j+ell_j+b_j ell_j=o(5^(-X_j/2)). If A0 algebraic, Matveev over fixed real field Q(A0), at most 4 factors 2,5,A0,K_j, yields nonzero gap >exp[-C(A0)(1+ln(3X_j))(1+ln(2C_j))]=exp[-o(X_j)], contradiction. Equality impossible for irrational algebraic A0. For rational A0, equality fixes ordinary numerator and denominator of K_j and thus R_A,R_B; then K_j has bounded height and at most finitely many equality transfers. Hence A0 transcendental. This is conditional, does not derive convergence or a contradiction solely from transcendence.

## Effective finite-cardinality separation (no switched-label bound)
Let d>=1,L>=1, Z either orientation of 5^d/2^z with z=floor or ceil(d log2 5). Let disjoint downward-closed A,B with F(A),F(B)<2 and |A|+|B|<=L, arbitrary prime labels. Put C_0=1,C_(i+1)=32 L 5^d C_i^2=(32 L 5^d)^(2^(i+1)-1). Then
**|Z/K-1|>1/(16*5^d*C_L)=eps(d,L).**
Proof: sort labels increasingly. Truncations A_i,B_i remain downward closed. Let P_i be product of first i labels, K_i=F(B_i)/F(A_i); integer separation above gives |Z/K_i-1|>=g_i=1/(4*5^d*P_i) since intrinsic root product<=P_i and Z!=1. If next label q>=2L, then ratio E_i=K/K_i lies between (1+1/q)^(-L) and (1+1/q)^L; binomial geometric bound gives |E_i-1|<=2L/q. Suppose |Z/K-1|<=eps. Induct P_i<=C_i. If q>32 L 5^d P_i, both |E_i-1| and |Z/K-1|<=g_i/4, so |Z/K_i-1|<=g_i/2+g_i^2/16<g_i, contradiction. Hence q<=32 L 5^d P_i and P_(i+1)<=C_(i+1). Complete truncation at i<=L gives gap>=1/(4*5^d*C_L)=4eps, contradiction. This proves the positive uniform gap for arbitrary labels, not a finite-box search. Essential d>0; no claim for Z=1.

## New absolute bound in a pair class and genuine uncoloured witness
k=H(B)+H(U5) is total dyadic charge leaving old five forest, counting switches and true loss. Exact Y'-Y=H(A)-H(B)+H(V5)-H(U5) implies H(A)<=3d+k,H(B)<=k and |A|+|B|<=3d+2k (each ordinary vertex spends >=1 dyadic unit).
For fixed D>=1,K0>=0, 1<=d<=D,k<=K0, set L=3D+2K0, C=(32 L 5^D)^(2^L-1), eps0=1/(16*5^D*C). Then (1+b)M-1>eps0. For P subset P', M=1, and **5^X<32*5^D*C**, hence
**X<D+3+(2^L-1)(D+3+L).**
This excludes unbounded-old-X nested pair sequences with bounded transfer difference and bounded outgoing five dyadic charge, without any cap on switched root labels or their five charges. One-way binary-to-five switching in nested pairs has k=0. Does not bound a at bounded X.
For arbitrary incomparable pairs, if 5^X>=8/eps0 and M-1<=eps0/4, then b<=eps0/4 gives (1+b)M-1<=eps0/2+eps0^2/16<eps0, impossible. Inherited uniform ordinary-label tail from joint-phase-loss: if all lost labels >2^m,m>=16, ln F(U)<=(2m^2+10m+9)/2^m<=4*2^(-m/2); F(U)-1<=2 ln F(U). Choose m=max(16,2 bitlength(32/eps0)). Thus for 5^X>=8/eps0 some genuinely lost ordinary prime <=2^m (not a mere colour switch). For sequences of pairs with bounded nonzero d, X->infinity and M->1, outgoing k MUST diverge; no exponential overlap rate needed. M->1 follows if uncoloured supports of both members stabilize together on every fixed cutoff. Neither bounded d nor this overlap nor bounded k is established for general H2.

## Limits
Cross-charge accounting alone gives H(A)<=Y',W(A)<=X,H(B)<=Y,W(B)<=X', so R<=2^(Y+Y')5^(X+X'), which is exponentially large and does not supply the needed sublinear logarithmic bound. At bounded X earlier five-side finite enumeration permits fixed e,D5, but uncoloured loss on binary side is uncontrolled. General bounded-X and unbounded-X divergence open. No universal a,e,X upper bound, no percentage increase. No formal proof of the main forest/analytic statements, no official submission or role/lease action.
Sources: exact target and previous Reports/joint-phase-loss-20261207/PROOF.md, Reports/joint-uncoloured-core-20261206/PROOF.md. Matveev rational version Languasco et al., DOI 10.1007/s12188-025-00293-9 Theorem 2.1; real-field version Jeong--Park Math. Commun. 30 (2025) Thm 2, DOI 10.64785/mc.30.2.2, original DOI 10.1070/IM2000v064n06ABEH000314. Public erdosproblems.com/1052 and Formal Conjectures still list original problem open. Full local proof and executable independent regressions in artifact; remote text condensed.
