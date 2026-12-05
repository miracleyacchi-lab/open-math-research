# Uniform reverse-charge coefficient tails and protected support gaps (M/C/O)
2026-12-06 JST. Start ledger 66e034e8880e4ee303a5dcc746ce6ea1f9ad5bce. Exact H2 saved type b4cacd7f1dd8fc29de375938c713eb77fdb3a623, workflow/verification, localized-cofactor-carry 7fff88487979e8e1a64d668b418d890d29450fd1, cumulative-charge-frontier, joint-carry-width and targeted earlier records reviewed. Previous localized report already committed with audit. Targeted continuity, not archive-wide reproof or literature-priority claim. Public erdosproblems.com/1052 and Formal Conjectures list OPEN at retrieval. Subbarao-Warren 1966 DOI10.4153/CMB-1966-018-4 consulted bibliographically/introduction; no new external analytic theorem.

## 1. Reverse-charge antichain polynomial
Assume exact E, finite distinct ordinary prime labels outside {2,5}, positive a,e. Ordinary valuations give unique supply and disjoint complete descendant trees. The following analytic estimates also hold for any finite collection of complete actual ordinary prime trees with globally distinct labels, whether or not its roots come from the same source. Let beta=2 or5, gamma=7-beta, h_v=v_beta(p_v+1), w_v=v_gamma(p_v+1), H_v=sum subtree h, W_v=sum subtree w. Define P_v(Z)=gamma^w_v Z^h_v prod_child P_u(Z)-1, P=prod root polynomials, H,W total charges. Induction gives P_v(beta)=p_v, degree P_v=H_v and positive leading coefficient: if H_v>0 the constant subtraction does not affect the leading coefficient; if H_v=0 it is the actual positive label. Constant term nonzero: for beta2 it is -1 at each vertex since h>=1; for beta5 it is odd since gamma^w is even. This includes empty forest P=1.

Set L_v(Z)=Z^H_v P_v(1/Z)/gamma^W_v. Then
L_v=prod_child L_u-Z^H_v/gamma^W_v.
Thus L=prod_root L_i=Z^H P(1/Z)/gamma^W equals the sum over all antichains A, including empty, of (-1)^|A| Z^sum_A H_v / gamma^sum_A W_v. Overlaps of equal powers are combined with signs. This formula follows by choosing either the single root cut or a collection of antichains in its child trees. It is the complementary-antichain expansion of the earlier ancestor-ideal expansion.

## 2. Uniform weighted norm for every forest
For 0<z<1 put b_j=[Z^j]L and Wgt_v=z^H_v/gamma^W_v. Triangle inequality and all-subset majorization yield
sum |b_j|z^j <= prod_v(1+Wgt_v) <= exp(sum_v Wgt_v).
Partition vertices into disjoint paths from distinct original leaves by selecting one child at every internal vertex. From child to parent, Wgt_parent/Wgt_child<=z for beta2 (h_parent>=1), and <=1/2 for beta5 (w_parent>=1), since all sibling factors are at most one. The leaf p+1=2^h5^w with h>=1,w>=0 has a distinct pair (h,w) by distinctness of labels. For beta2 leaf-weight sum<= (5/4) z/(1-z), so path sum<= (5/4) z/(1-z)^2. For beta5 leaf-weight sum<=1/(1-z), so path sum<=2/(1-z). Consequently
**||L||_z<=exp(5z/[4(1-z)^2]) (beta2), ||L||_z<=exp(2/(1-z)) (beta5).**
No cap on charges, count, depth or branching, and no primality beyond the exact ordinary label setup is used in this weighted estimate.

For each integer T>=0 choose m=max(2,ceil((T+1)^(1/3))) for beta2, m=max(2,ceil(sqrt(T+1))) for beta5, and z=1-1/m. Use -ln z<=2/m and m<=2(T+1)^(1/3) or 2 sqrt(T+1). Then
sum_(j<=T)|b_j|<=z^-T||L||_z<=exp(E_beta(T)),
sum_(j>=T)|b_j|beta^-j<=(beta z)^-T||L||_z<=beta^-T exp(E_beta(T)),
where E_2(T)=7(T+1)^(2/3), E_5(T)=6 sqrt(T+1). Here beta z>=1, including equality. These bounds are uniform even for enormous total charges. For example in an exact source Q=C P(beta), the normalized value of Q is approximated by the top T coefficients with this explicitly decreasing asymptotic error. The bounds are not a claim that the coefficients or their denominators are fixed across different forests.

## 3. Actual source support gap with arbitrary cofactor
As in localized-cofactor-carry, take Q=beta^n+1, or Q=(beta^n+1)/(beta^m+1), n/m odd>=3. Q divides actual source. Keep arbitrary subset of its ordinary root trees; C=Q/prod kept roots>=1. A=1 (m=0 for full source) or 1+Z^m; B=AP, degree L0=H+m, D=n-L0. Then C B(beta)=beta^n+1. If C>1, or C=1 and W>0, previous cancellation shows D>0: beta^H gamma^W=Q F/C with F<2; binary C>=3 or gamma^W>=5, five C>=2 or gamma^W>=2; quotient Q<beta^(n-m). Also M=C gamma^W<3 beta^D by same cancellation (quotient <2 beta^D). Full-source transfer gives the sharper <2 beta^D. Reverse B by L0 and normalize by gamma^W, denoted B*=A* L with A*=1 or1+Z^m. Its norm<=kappa exp(S_beta(z)), kappa=1 or2, S_beta from section 2. Its support includes 0,L0.

Let u<v be consecutive nonzero support degrees of B*, g=v-u. Define integer tail J=C sum_(j>=v) [Z^(L0-j)]B beta^(L0-j). Then J=1 mod beta^(L0-u). If J!=1, |J|>=beta^(L0-u)-1. In particular all gaps satisfy this when C>1 since C divides J. Bounding the tail by the weighted norm yields, for beta z>1,
g ln(beta z) <= ln(M kappa/(1-beta^-(L0-u))) - u ln z + S_beta(z).
Subtract D ln(beta z), use M<3 beta^D and 1-beta^-(L0-u)>=1-1/beta:
(g-D) ln(beta z) < ln(3 kappa/(1-1/beta))+(u+D)(-ln z)+S_beta(z).
Take B0=u+D+1. For beta5 m0=max(2,ceil sqrt B0), z=1-1/m0; m0<=2 sqrt B0, ln(beta z)>=ln(5/2); numerator<=ln(15/2)+6 sqrt B0, less than 10 sqrt B0 ln(5/2). For beta2 m0=max(3,ceil B0^(1/3)), m0<=3 B0^(1/3), ln(beta z)>=ln(4/3); numerator<=ln12+(2+45/4)B0^(2/3), less than 60 B0^(2/3) ln(4/3). Thus whenever J!=1,
**g<=D+60(u+D+1)^(2/3) (beta2); g<=D+10 sqrt(u+D+1) (beta5).**
These are near-leading support-gap bounds in terms of actual deficit and location, no global shape assumption.

## 4. Handle the C=1 obstruction without omitting a root
When C=1,W>0, let G be the set of first vertices with w>0 along root-to-vertex paths (closest-to-root charged vertices), an antichain. Define Hcross=sum_(v in G) H_v. Among all antichains whose omitted cross charge is W, minimum omitted own charge equals Hcross: every such union of cut subtrees contains all positive w vertices and hence every subtree rooted at G; G itself covers them all. Therefore for u<Hcross every integer coefficient of reverse B at degree <=u is divisible by gamma, since any term omitting all W would require own deficit>=Hcross. Extra factor 1+Z^m does not change this implication. The upper prefix evaluated at beta is divisible by gamma, so J-1=beta^n mod gamma is nonzero. Hence the gap theorem applies to ALL gaps starting below Hcross, even in a binary source without direct five factor. For other gaps use exact test J!=1; zero-carry cases J=1 are not claimed excluded. C=1,W=0 is not covered by the general deficit claim.

## 5. Actual full-source consequences, no assumed upper cap
For exact E write X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1). Valuation/cancellation gives binary H=a-Y, five H=e-X, 2^Y<5^X<2^(Y+1), X>=1. For full five source C=2, D=X, every gap is covered. Since u+D+1<=n, if s is the number of support gaps,
**s_5 >= (e-X)/(X+10 sqrt(e)).**
For full binary with direct C>1, D=Y,
**s_2 >= (a-Y)/(Y+60 a^(2/3)).**
For C=1 use Hcross>0 and the first gap reaching Hcross; the number of protected gaps is at least
**Hcross/(Y+60 a^(2/3)).**
For any arbitrary subset with C>1, the general count s>=L0/(D+K_beta n^theta) holds; here D includes omitted own charges and is not assumed bounded. These show e.g. bounded transfer with unbounded a and C>1 forces at least order a^(1/3) distinct reverse coefficient gaps, without assuming a forest shape; analogous lower count if C=1 and Hcross is a positive fraction of a. For five e->infinity with X<=sqrt(e), support gap count grows at least order sqrt(e). No guarantee these regimes exhaust escaping solutions. Older global norm/width bounds can be sharper when actual width or transfer is small; this result concerns localized near-leading gaps and uniform weighted coefficient tails, not blanket numerical dominance.

## 6. Verification and limitations
Actual local Python/SymPy exact audit.py run twice, byte-identical (cmp). 161 locally admitted distinct-label trees F<2, 385 polynomial/antichain expansions including packet subsets, 298 first-charged minima, 1925 weighted norm and subtree sum comparisons each, 21 actual locally admitted full/quotient packets, 58 cofactor subsets under hypotheses, 200 covered gap checks including 19 protected C=1, 31 C=1 nonzero unprotected, 5 actual zero-carry gaps retained outside protection, 51 full support count checks, 3 known exact E balances outside H2. All checks use integer/Fraction arithmetic; no numerical root or logarithm comparisons substituted for proof. Independent expansion via antichain enumeration compared with original recursive polynomials, shared fixture generation. These are finite regressions, not actual H2 solutions or proof of the universal claim by testing. No new Lean kernel acceptance or official submission. Original H2 OPEN: no uniform bound on a,e,X, nor proof of bounded support or Hcross. The uniform coefficient tail alone does not prohibit growth of the total number of nonzero coefficients. Need an arithmetic contradiction from exact supply and the new support constraints, not a hypothesized fixed support cap. No completion percentage increase.
