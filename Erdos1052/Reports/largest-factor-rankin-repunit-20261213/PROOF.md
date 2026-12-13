# Largest-factor Rankin sieve and repunit returns (2026-12-13)

Paper-level partial results, not an official proof. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and its R2.H1/H2. Initial research main 26663172fe359c7b0b180556a190066db85c0dcd. Official R3 PR42923 patch and current R2 main blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 read: only repeated odd base 5, e>=41, Odd e implies e%6=1, all literal small residue exclusions for a,e, 8 not dividing e, 11497/18013/11071 not dividing e. R2 counts actual leaves and nonleaf vertices whose complete 2,5-smooth multiplier !=2. Both parities retained. PR42923 and PR169273 merged reductions, not proofs of children.

## A. Degenerate compressed returns

Use exact binary-source prefix Q=CR=2^k+d from [exception-only-rank](../exception-only-rank-20261213/PROOF.md), C remaining total foreign transfer (including direct source-row transfer), R frontier product. Row p+1=HuJ with H=2^h, u foreign transfer, J child product has Q'=Ap, A=(C/u)(R/J), d'=H d-A. Thus A after a row is remaining C times other frontier primes, gcd(A,p)=gcd(A,d')=1. On a unary path consecutive exceptional rows separated by r unit rows obey the prior compressed x+z-y=1. Its degenerate case has v=1, equal after-defects, h>=2 at consuming row, g=h-1 divides P=h+r, k=1 mod P at starting after-state (prior exact congruence classification). Write P=t*g, t>=2. The prior A=(2^P-1)/(2^g-1), d=(2^P-2^h+1)/(2^g-1) become
 A=1+2^g+...+2^((t-1)g), d=A-2, r=(t-1)g-1.
Starting p=(2^k+A-2)/A with k=1+P*ell, ell>=1. In single-five binary source C_after=5^w divides A, so LTE gives v5(A)<=1+v5(P) (zero unless 4|P). Hence **5^w<=5P<=5(a-k)**. Other frontier primes all divide 2^P-1. More generally for any foreign odd prime q, v_q(C_after)<=v_q(2^ord_q(2)-1)+v_q(P) if ord_q(2)|P, else zero. This uses actual residual charge rather than a hypothesized cap; no absolute bound on X or number of nondegenerate rows.

Consecutive degenerate transitions keep A,d fixed and pure transfers. Binary support of A determines g,t uniquely. If t=2 (minimal gap r=g-1=h-2), let B=2^g. The last unit vertex before consuming exception (starting vertex itself if r=0) is
 p_r=1+2^r(p-1)=(B^(2ell+1)+1)/(B+1).
It is an ordinary prime. If m=2ell+1>=3 composite, any proper odd divisor 1<b<m gives nontrivial factor (B^b+1)/(B+1), so m prime. Consecutive degenerate transitions increase ell by one. Four consecutive odd integers >=3 cannot all be prime; three only 3,5,7. Thus any run of minimal-gap degeneracies has <=3 transitions, independent of all heights and ranks. If g odd, m=3 impossible because 3 divides A and quotient, violating gcd(A,p_r)=1. If g=2 mod4, m=5 similarly impossible. In these cases <=2 transitions.

For single-five with a or e odd, 3 is already supplied by a hub, so v3(n)=1 and all ordinary primes except3 are 1 mod3. Pure consuming p'=2^h p_r-1 forces h odd: p_r=3 gives a forbidden 2mod3 prime and p_r=1mod3 with even h gives a larger multiple of3. Hence g even. For t=2, A=2^g+1=2mod3, with all other ordinary frontier primes 1mod3 (3 cannot divide A). Therefore v5(A) odd positive, g=2mod4, <=2 transitions. Both-even case retains unconditional <=3 and refinements above.

If after the consuming endpoint all remaining binary ordinary rows are unit updates on the same path, let number j>=0. Exact final d=1, so A-2^(j+1)=1; binary support forces t=2,j=g-1=r,a=g(2ell+3). Terminal prime (B^(2ell+3)+1)/(B+1) adds one consecutive odd prime exponent. Terminal run <=2 transitions generally, <=1 for g odd or g=2mod4 (in particular a or e odd). In latter branch a even with v2(a)=1; odd a or odd e with 4|a excludes this terminal shape. These are restrictions on actual degenerate compressed transitions, not a bound on all internal exceptions. Nonminimal gaps, nondegenerate transitions, bad prefixes, and intervening other rows remain.

## B/C. Largest-prime-factor Rankin sieve

For any finite set H of odd primes let C(t)=sum_{q in H,q<=t}1/q, C=C(infinity). All candidate leaves l have l prime and l+1 even supported on {2} union H. With absolute constants and natural logarithms, for B>=3 we prove
 sum_{l>B}1/(l+1) << B^-1 + sum_{j>=1} exp(C(2^(j+1)))/j^2 * exp(-log_2(B)/(4(j+1))). (1)
In particular O(exp(C)/ln B), improving (1+C)^2 exp(C)/ln B from [harmonic-hub-tail](../harmonic-hub-tail-20261211/PROOF.md).

Pure powers of 2 contribute O(1/B) geometrically. Otherwise let q largest odd divisor prime of l+1, q in (Y,2Y], Y=2^j, j>=1; write l+1=Aq, A even, odd support in H up to 2Y. Ford Sieve Methods Lecture Notes (Spring 2023), Theorem 2.5 pp19-20 (https://ford126.web.illinois.edu/sieve2023.pdf), uniform in A,Y for two distinct primitive admissible forms q,Aq-1:
 # {q<=2Y : q and Aq-1 prime} << W(A)Y/(ln Y)^2,
 W(A)=prod_{r|A,r odd}(r-1)/(r-2).
At prime r the root count is 1 if r|A and 2 otherwise; at2 it is1 since A even. Singular factor at2 is2; at odd r not dividing A it is <=1; at odd r|A it is (1-1/r)^-1<= (r-1)/(r-2). The theorem has constants depending only on number of forms. Chebyshev and partial summation give sum_{r<=T} ln r/r << ln T.

Set theta=1/(4 ln(2Y)), r^theta<=exp(1/4) for r<=2Y, theta<1/4. Exact weighted cofactor sum over even A with truncated support:
 sum_A W(A)/A^(1-theta) = [2^(-1+theta)/(1-2^(-1+theta))] prod_{r in H,r<=2Y}(1+((r-1)/(r-2))*r^(-1+theta)/(1-r^(-1+theta))).
Binary factor bounded. For odd r each log factor <= r^(-1+theta)+O(r^-2) uniformly (r^(-1+theta)<1/2, W(r)=1+O(1/r)). Since r^theta-1<=exp(1/4)*theta*ln r, Chebyshev bounds the excess sum by O(1). Product is therefore O(exp(C(2Y))). For l>B its indicator <=(A*2Y/B)^theta; leaf reciprocal weight <=1/(AY). Apply pair sieve and sum cofactor weights, obtaining shell contribution << exp(C(2Y))/(ln Y)^2 * exp(-ln B/(4 ln(2Y))). The factor exp(1/4) absorbed. This proves (1); largest-factor assignment unique, summing a superset of possible A harmless. With global C, sum_j j^-2 exp(-N/(4(j+1)))=O(1/N) for N=log_2 B>=1 by dyadic splitting at j~N.

For UPN n let H={odd q:q^2|n}. Exact valuation implies ordinary odd exponent-one vertices have unique supplier and strictly smaller ordinary children. Select one child per nonleaf to partition into disjoint upward paths starting at distinct leaves, p_next>=2p-1. For integer B>=4 paths from leaves <=sqrt B each contribute <=2/B to sum_{p>B}1/p, at most sqrt B such paths; remaining paths contribute <=2/(l-1)<=4/(l+1). Repeated odd powers z>B contribute O(B^-1/2), splitting bases at sqrt B; binary contribution <=1/B. Thus for all prime-power components x,
 sum_{x>B}1/x << B^-1/2 + sum_{j>=1} exp(C_n(2^(j+1)))/j^2 * exp(-log_2 B/(8(j+1))). (2)
In particular <=constant*exp(C_n)/ln B. No cap on a,e,L,K or moving hubs. Original single-five stronger elementary smooth tail already exists; this is not new A cap.

## Sharper local saturation

Diagonalize distinct UPNs by prime-power membership. If persistent finite-component core is finite, its abundance F_* is strictly <2 (fixed core eventually occurs simultaneously and all distinct terms eventually have an extra component). Choose integer B_i increasing slowly so components <=B_i equal core. Tail sum >=delta=ln(2/F_*)>0. Write N_i=log_2 B_i. If for every t>=2^sqrt(N_i) the profile C_{n_i}(t)<=ln ln t-(1+epsilon)ln ln ln t holds, split (2) at j+1=sqrt(N_i). Below it Mertens gives exp(C)<=O(j+1), sum O(ln(N_i+2)exp(-sqrt(N_i)/8)); above it sum O_epsilon(sum_{j>=sqrt(N_i)-1}1/[j(ln j)^(1+epsilon)])=O_epsilon((ln N_i)^(-epsilon)). Contradiction. Hence eventually there is t_i>=2^sqrt(N_i) with
 C_{n_i}(t_i)>ln ln t_i-(1+epsilon)ln ln ln t_i.
Improves 3+epsilon in [local-harmonic-profile-dyadic-screen](../local-harmonic-profile-dyadic-screen-20261211/PROOF.md). Missing odd-prime harmonic mass <=(1+epsilon)ln ln ln t_i+O(1), at selected scales only. A uniform profile with this deficit for all sufficiently large t forces uniform component tails. More generally uniformly vanishing tails of sum_j exp(C_n(2^(j+1)))/j^2 suffice by (2) and Mertens for finitely many j; even deficit ln ln ln t+(1+epsilon)ln ln ln ln t suffices. No claim all infinite UPN families have finite core, no exclusion of saturation/infinite cores.

## Status
Both e parities and 8|e sibling included. No absolute L,K,a cap or official closure. External Ford sieve/Chebyshev/Mertens, inherited paper-level forest and compressed classification; no Lean/kernel/checker/submission. Targeted official R3/R2 and relevant ledger/prior proofs read; complete tree, authenticated lease, PR/notes and archive-wide priority not established. No exact 50/30/20 timing. Local Python and Node twice byte-identical on their own output: Python 396 profiles,107 charge,2140 terminal,154 quotient,20 Euler,472 residues; independent Node 90 repunit/charge,810 cycles,2070 terminal,45 factors,756 residues,70 Euler. These synthetic arithmetic cases are not H2 witnesses; neither analytic sieve nor universal proof inferred from finite tests.
