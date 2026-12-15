# Successor inheritance and forced signed-packet splitting in Wall-nested extensions
2026-12-15 JST. Paper proof and exact arithmetic certificate; H2 and the unconditional absolute upper bound on a remain open. No Lean or official submission. Targeted comparison, not archive-wide priority audit.

## Statement
Assume genuine exact single-five UPN n=2^a 5^e prod(P), ordinary P distinct odd primes other than 5, a=18u,e=4v with u,v positive odd. Use prior Wall-nested-six-root-exclusion-20261215 (969282a6b81e664994b7f16bca1a27faaff60d49): any nontrivial extension has u,v>1, gcd(u,15015)=1, and added ordinary true-root count R'>=6(tau(u)-1)+tau(v)-1. Every prime q|u is >=17.

Put k=(q-1)/2, x=2^k, sigma=-1 for q=1,7 mod8 and +1 for q=3,5 mod8. Let B=2^q+sigma*2^((q+1)/2)+1 be the five-free signed integer factor of Phi_(2q)(4). Define D as the number of distinct q|u satisfying at least one of:
(i) q=5 or7 mod8;
(ii) q=3 mod8 and v3(k)<=5;
(iii) q=1 mod8 and (v2(k),v3(k)) lies in the fifteen pairs below.
Then every such B is composite and
 R'>=6(tau(u)-1)+tau(v)-1+D.
If every added ordinary tree has depth <=1 (each true root has only leaf children, or none), every B is composite and the inequality holds with omega(u) in place of D. In particular R'<=7 and depth<=1 imply the original Wall number a=18,e=4. Also R'<=7 excludes every nontrivial extension with D>=1. These are absolute exclusions of restricted structural subfamilies, not unconditional H2.

## Proof of splitting
The exact balance (2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod(p) gives each ordinary prime exactly one supply of multiplicity one. The old Wall source factors force P0={3,7,11,13,19,37,79,109,157,313} and its suppliers. No added ordinary vertex can be an old core label; no new edge can enter P0.

Inherited signed transport from signed-leaf-budget-20261212 and the prior Wall theorem shows B is exactly one of the signed factors of Phi_(2q)(4), with lower sign factor 1. All factors of B are distinct ordinary primes in the added binary forest. In particular assuming B prime forces its successor and all descendant labels. The identity B+1=2(x^2+sigma*x+1) is exact.

If q=5 mod8, k even and sigma=+1; if q=7 mod8, k odd and sigma=-1. In both cases x^2+sigma*x+1=0 mod3, contradicting the old supply of 3. In the remaining cases Q=x^2+x+1 for q=3 mod8, or Q=x^2-x+1 for q=1 mod8. Here Q is odd and coprime to 3 and5, so if B prime all factors of Q are its ordinary children.

For q=3 mod8 and s=v3(k), a prime r of order 3^(s+1) for base2 has ord_r(2^k)=3, so divides Q. The following exact witnesses begin with such an r and end at an old core label; each arrow indicates a prime divisor of the predecessor plus one:
s=0: 7;
s=1: 73->37;
s=2: 262657->11;
s=3: 2593->1297->11;
s=4: 16753783618801->10103633->3;
s=5: 80191->7.
Every path yields an ordinary supply collision, even when k and q arbitrarily large. Thus a prime B in this case requires 3^6|k.

For q=1 mod8, t=v2(k)>=2, s=v3(k). A prime r of exact order 2^(t+1)*3^(s+1) has ord_r(2^k)=6, hence divides Q=x^2-x+1. The fifteen witness pairs are:
(2,0):241->11; (2,1):433->7; (2,3):1297->11; (2,5):139969->13997->3;
(3,0):97->7; (3,1):577->17->3; (3,3):10369->17->3;
(4,0):193->97->7; (4,1):1153->577->17->3;
(5,1):3457->7; (6,0):769->7; (7,1):18433->13;
(8,1):101377->173->3; (10,0):12289->1229->3; (10,1):147457->17->3.
Primality, exact orders, and each edge were checked with standard-library exact integer arithmetic. The order formula ord_r(2^k)=ord_r(2)/gcd(ord_r(2),k) proves the inheritance for every k with the specified valuations. The ordinary supply contradiction then forces B composite.

## Nonleaf child of a prime B
Credit the earlier successor-nonleaf-order-20261212 and high-dyadic obstruction in prime-index-root-mass-20261215; the application here is to the Wall reservation of P0, permitting arbitrary other packets and both source exponents.

Negative sign q=1 mod8: every r|Q has v2(ord_r(2))=v2(k)+1>=3, so r=1 mod8. If it were a leaf, r+1=2*5^w,w>=1. QR gives (5/r)=1 (r=-1 mod5), LTE gives v2(r-1)=3+v2(w), so v2(ord_r(5))<=2+v2(w). But 2=(5^w)^(-1) mod r gives v2(ord_r(2))<=2, contradiction. EVERY child is nonleaf.

Positive sign q=3 mod8: ord_r(2)|3k and does not divide k. A pure Mersenne leaf r=2^h-1 has h prime and ord_r(2)=h, so h=3,r=7, reserved. Thus if all children were leaves, all would be charged, congruent -1 mod5. Their product would be +/-1 mod5. Instead k odd gives x=2 or3 mod5, Q=2 or3 mod5. Contradiction. At least one child is nonleaf.

Hence any prime B in an actual extension has a descendant at distance >=2. If all added depth<=1, all B composite. Distinct q give disjoint signed factors already counted once in 6(tau(u)-1). Each forced split supplies at least one extra ordinary root, by squarefreeness and unique supply. Sum to get the stated bounds; nontrivial u,v imply R'>=8 if depth<=1 or D>=1. R'=7 without these hypotheses remains unresolved (it forces u,v prime and D=0).

## Actual verification and failed global packing route
check.py ran twice with byte-identical logs: 200 signed identities/congruences, 567 order-inheritance arithmetic controls, 21 exact witnesses with deterministic trial primality and exact order verification (including the large s=4 witness), and 2 small charged-leaf controls. No actual new UPN. SHA256 check.py 67afb61edafed076f18baefab58066abe32c5db581c5d6ca2fd460fe60edb30b, check.log 2ec44cffadbdf3eb66787e18f4d30d8467f4cf0bdfa510aeede0c9f480b3c0b9. The all-size argument is the proof above, not the finite regression.

Separately, exact disjoint-leaf-mask packing of intrinsic complete trees below 10^6, with a rigorous geometric tail for larger labels, did not close the e=2 mod4 cases with supplier of 3 in {11,23,29,47,59}. The 313-root/3-isolated ordinary-forest relaxation gives upper 2.002700516... matching the earlier independent-path upper. Its maximizing finite complete forest (25 roots including 3,313) already has ordinary abundance 2.002580137... >2 even without tail or source factors. It is not a UPN. This rules out obtaining a uniform upper cap <2 for that source-free relaxation alone. It does NOT rule out a strict-below gap, or a stronger source-aware bound. Packing scripts and logs in local archive; no new closure claimed.

## Scope and sources
No bound on total roots, leaves, depth, a,e,X or q for unrestricted H2; no complete Wall-nested exclusion or even full R'=7 exclusion. Original absolute-upper-bound goal remains unfulfilled. Direct live Left to Solve/original problem pages unavailable this turn; archived exact H2 used. Public Formal Conjectures still labels #1052 research open: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean . Prior Wall-nested-six-root-exclusion-20261215, successor-nonleaf-order-20261212 (4d68e6b0...), signed-leaf-budget-20261212 (ddf92eab...), prime-index-root-mass-20261215 (0c8eb77b...); C. R. Wall, The Fifth Unitary Perfect Number, DOI 10.4153/CMB-1975-021-9. No Lean/kernel/official PR. Immutable report, no rewriting shared ledger.
