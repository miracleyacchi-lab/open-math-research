# Order-weighted own charge of true roots (2026-12-14 JST)
M: paper proof; C: finite exact regression; O: original H2 open. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Parent/four children and agent brief inspected. Observed E1052 head c834e44ed0d0c90ab386ef9a8113742ac3398bb3, ledger 6066 lines. Related [root-coefficient-mass](../root-coefficient-mass-20261209/PROOF.md), short relation, BCZ leaf gcd and distinct-child argument credited. Not a global priority claim or full archive reproof.

## Local lemma
For integers q>=3,A>=2,w,N>=1, if m=A q^w-1 divides q^N+1, size implies w<=N. Write N=k w+r, 0<=r<w. Then m divides q^r+A^k. If A^k<q^w, this positive sum is <=q^(w-1)+q^w-1<2q^w-1<=m, contradiction. Hence q^w<=A^floor(N/w), w^2<=N log_q A. This bounds own charge, not full root log size. For a prime p|q^e+1, use N=ord_p(q)/2|e.

## Exact single-five E
Assume (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p, a,e>=1 and P distinct primes outside 2,5. The unique supplier of each ordinary prime defines two disjoint forests F2,F5, true roots dividing the corresponding source. Orient supplier -> child (ordinary labels decrease). Write p+1=2^h_p 5^w_p J_p where J_p is child product. X=v5(2^a+1)+sum_F2 w_p, Y=sum_F5 h_p, W_N=sum of w_p over NONROOT F5 vertices, S=X+W_N. Sum_F5 w=e-X; F(F2)=5^X/[2^Y(1+2^-a)], F(F5)=2^(Y+1)/[5^X(1+5^-e)], where F(T)=prod_T(1+1/p). Hence 1<=S<=e, Y=floor(X log2 5), Y log5 2<X.

Let R be true F5 roots with w_p>0 and a nonempty child set, r=|R|, A_p=2^h_p J_p, nu_p=ord_p(5)/2, M=sum_R nu_p. Let L be positively charged true leaf roots, T(e)=log5 gcd(2^e-1,5^e+1). Any positive true root has h=1: h>=2 gives p=3 mod4,p=-1 mod5, and quadratic reciprocity makes 5 a quadratic residue of odd order, impossible. Thus positive leaf p=2*5^w-1 has even w (otherwise 3 divides p>3). Raising 2*5^w=1 mod p to e gives 2^e=1 mod p; distinct such p have product dividing the gcd in T. As p>=5^w, W_L=sum_L w<=T(e)<=e log5 2.

For each complete ordinary subtree rooted at z, z F(subtree)=2^H 5^W. Disjoint true-root descendant subtrees therefore give sum_R log5 A_p <=Y log5 2+W_N<S. Cauchy and the local lemma yield
    (e-S-T(e))_+^2 <= (sum_R w_p)^2 <= S M <= S e r.    (A)
The left inequality also holds with R empty. The order-weighted inequality applies to either e parity and 8|e; if every nu<=e/D, then M<=er/D.

delta=1-log5 2>1/2. (A) implies (delta e-S)_+^2<=Ser. If e>2S, (e/2-S)^2<Ser, hence e<4(r+1)S; if e<=2S it is immediate. Distinct ordinary children of the r roots have product >=prod_{i=1}^r(2i+1), less than 5^S. Hence r log5 r<=2S (r>=1). For S>1 split r>sqrt S or <=sqrt S, using log5 S<=sqrt S, to get r<=4S/log5 S. Thus
    e < 16 S^2/log5 S+4 S (S>1).
S=1 forces r=0 (A_p>=6) and e<2. In particular W_N=0 gives effective e=O(X^2/log X) with no bound on width, leaf count, branch depth or number of roots. The earlier even-e root-coefficient bound has related order for suitable subclasses.

BCZ (Math Z 243 (2003),79-84, DOI 10.1007/s00209-002-0449-z) gives T(e)=o(e) because gcd divides gcd(2^(2e)-1,5^(2e)-1). The factorial lower bound yields r log5 r<=S+O(r), hence r<=(1+o(1))S/log5 S as S->infinity. For e->infinity, S->infinity by effective estimate. On subsequences with e/S bounded, e log5 S/S^2->0; on those with e/S->infinity, (A) gives (1-o(1)) e^2<=Ser. Consequently
    limsup_{e->infinity} e log5 S/S^2 <=1,
    W_N >= (1/sqrt(2)-o(1))*sqrt(e log5 e)-X.
The second bound follows first from S>=c sqrt(e) and then substituting log5 S >=(1/2)log5 e+O(1). BCZ onset is ineffective. This note's increment is the direct own-charge/order weighting, explicit all-parity nonroot-charge localization and asymptotic coefficient, not a new proof of the existing root-mass theorem.

## Arbitrary UPN extension
Treat 2 and all repeated odd prime bases as hubs. For an odd hub q of exponent e, take F_q its ordinary descendant forest, D_{q,l}=v_l((q^e+1)prod_Fq(p+1)), W_R,W_N its direct-root and nonroot own-q charges, Z=sum_{l!=q} D_{q,l} log_q l. Telescoping gives Z+W_R+W_N-e=eta=log_q((1+q^-e)F(F_q)), 0<eta<log_q 2. For all positively q-charged true roots p=A_p q^w-1, A_p>=2. Their disjoint child-subtree budgets give sum log_q A_p<=Z+W_N. Thus
    W_R^2 <= (e-W_R+eta) sum_{p: positive root} ord_p(q)/2.
No bound on repeated-base count or forest complexity. Fixed-five leaf/count strengthening not asserted for moving foreign alphabets. For a sole fixed odd repeated base q, the analogous asymptotic coefficient follows from leaf p=2q^w-1, product dividing gcd(2^(2e)-1,q^(2e)-1) and BCZ. The effective version uses delta_q=1-2log_q 2>0 for q>=5.

## Verification and limitations
Executed twice-identical exact Python regressions locally: 325000 modular trials,417 divisibility hits (not necessarily prime),13 even-w leaf hits,1 small prime leaf hit,15679 cofactor-count profiles; all three known single-five balances (a,e)=(2,1),(6,1),(18,4). No actual H2 witness; not finite-search proof. No Lean, kernel, official checker, submission, lease change or node closure. No absolute a/e/L/K/X bound, general fixed-e finiteness or unrestricted transfer proof. Both parities and sibling covered. Targeted previous proof/ledger review only.