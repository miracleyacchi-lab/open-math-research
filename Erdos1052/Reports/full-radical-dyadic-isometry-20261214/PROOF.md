# Full-radical dyadic isometry and forced leaf/charge budgets (2026-12-14 JST)

Paper-level mathematical proof, finite exact regression checks; no Lean/kernel or official submission. Literal H2: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. PR169273 is the merged reduction, not a solution. Inherit unique ordinary supply, packet decomposition, and forced path from Reports/forced-packet-paths-20261214/PROOF.md; credit the y=1,b=1 valuation formula in Reports/mixed-leaf-bound-20261203/README.md. New increment: pairwise isometry for every radical, rather than the known valuation at one point or first-reset test modulo 4; full divisor lattice allocation, and weighted five-charge at the reset. Targeted ledger/primary/public audit, not full reproof or worldwide priority.

## 1. Exact pairwise isometry
For every odd squarefree R>1, write F_R(x)=Phi_(2R)(x), f=phi(R). For distinct integers x,y congruent 1 mod4 (positive inputs suffice),
    v2(F_R(x)-F_R(y)) = v2(x-y)+v2(f)-1.    (I)
Proof in Q_2: put w=log(x)/4 in Z_2, and G(w)=log F_R(exp(4w)). F_R(1)=1 and F_R(exp(4w))=1 mod4. Put C(z)=2/(1+exp(-4z))=1+sum_(j>=1)c_j z^j. Since the coefficient of degree j in (exp(-4z)-1)/2 has valuation 2j-1-v2(j!)>=j, the inverse series satisfies v2(c_j)>=j, c_1=2. The convergent Mobius product yields
 G'(w)=2 sum_(d|R) mu(R/d) d C(dw).
Write J_l(R)=prod_(q|R)(q^l-1), so J_1=f. Integrating the convergent series at 0 gives
 G(w)/(2f)=w+sum_(j>=1) [c_j J_(j+1)(R)/((j+1)f)] w^(j+1).
All higher coefficients are even and tend to zero 2-adically: J_(j+1)/f is integral; j>=2 gives j-v2(j+1)>=1; j=1 gives (c_1/2)prod(q+1) even. Thus the normalized series preserves v2 of differences exactly, by factoring w^l-v^l. The 2-adic log and exp preserve valuations of differences on 1+4 Z_2 and 4 Z_2, respectively. This proves (I), including y=1. Standard convergent series; no unproved number-theoretic conjecture.

For a five source write e=b*u, b=2^v2(e), u odd, Q_d=Phi_(2d)(5^b), d|u, d>1. Let R=rad(d), m=b*d/R, Q_d=F_R(5^m), s_R=1+v2(b)+v2(phi(R)), T_d=(Q_d-1)/2^s_R. Then T_d is odd and, for distinct d,d' of same radical,
    v2(T_d-T_d')=v2(d/R-d'/R).             (II)
By (I) and LTE on 5. No bounds on b,u,radical rank or layer multiplicities. Also Q_d=1 mod5^m (indeed exact v5(Q_d-1)=m by linear coefficient mu(R)).

## 2. Exact forest allocation
Assume exact E=(2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p, distinct ordinary odd primes p outside 5. All packet ordinary forests disjoint/nonempty, including Q_1 (odd part). Let L_d be packet leaf count, L5=sum L_d, K5 internal vertices with smooth multiplier !=2, B3=v3(n)-v3(2^a+1)-v3(5^e+1) in {0,1}, and H5=sum_(p in D5)v5(p+1)=e-X. Every nonbase Q_d=1 mod3: even e gives Phi_(2d)(1)=1 mod3; odd e has 3 in Q_1, forbidding other ordinary primes 2 mod3.
If L_d=1, Q_d is prime and the entire forest is a path. The first s_R rows are p_i=1+(Q_d-1)/2^i, 0<=i<s_R, by unique child and p_i=1 mod4,1 mod5 before last. At last p*=1+2T_d, p*=1 mod3,1 mod5^m, let h_d=1+v2(T_d+1)>=2.
B={d>1:h_d even}. If d in B and L_d=1, p* cannot be leaf (mod3), and actual unique child r=(p*+1)/2^h has r=2 mod3, consuming at least one B3. Disjointness gives
    L5 >= tau(u)+|B|-B3.                  (III)
C={d>1:h_d=3 mod4}. If d in C and L_d=1, p* cannot be leaf (mod5), unique child r=4 mod5, and v5(r+1)>=min(m,1+v5((h_d-1)/2)) by p*+1=2 mod5^m, 2^h+2 and LTE. Thus H5 bounds sum of these weights over single-leaf C packets. In both B,C single-leaf packets p* is internal exceptional, so
    L5-tau(u)+K5 >= |B union C|.           (IV)
This extends earlier h=2 (T=1 mod4) screening to every even h; gives further disjoint weighted five-charge. No assumptions on other packet charge, width or depth.

## 3. Full radical lattice lower bound
Write u=prod q^k_q. For each nonempty squarefree R|rad(u), choose q|R minimizing t=v2(q-1), fix all exponents at other p|R, and vary q-layer j=1,...,k_q. These groups partition all nonbase divisors. Set M_R=prod_(p|R,p!=q) k_p.
If t=1, adjacent T values differ by exactly valuation1 by (II), so every pair of layers has one T=1 mod4; |B| contribution >=M_R floor(k_q/2).
If t>=2, every d/R=1 mod2^t (minimal t), so all T_d congruent T_R mod2^t. If v2(T_R+1)<t, that valuation is constant throughout the group. If odd, all M_R k_q indices belong to B, else this test gives none.
If T_R=-1 mod2^t, in each group A_j=(T_(d_j)-T_(d_1))/2^t is integral and v2(A_j-A_i)=v2(j-i) by LTE and (II). Hence any consecutive 2^r layers realize all residues mod2^r exactly once. With c=(T_(d_1)+1)/2^t, v2(T_(d_j)+1)=t+v2(A_j+c). If t odd, one per two layers has valuation t (odd). If t even, one per four has valuation t+1 (odd). Thus contribution >=M_R floor(k_q/(2 if odd t else 4)). Also delta=(2-t) mod4 in {0,1,2,3} gives one C member per 2^(delta+1) consecutive layers, hence corresponding weighted charge or surplus leaf and (IV).
Sum the B bounds over disjoint radicals, then use (III). Unlike the prior prime-power-only condition this includes all mixed radicals, with multiplicative layer count from the other prime powers. For bounded L, each resonant radical's indicated layer-count product is bounded. For nonresonant even valuation this argument gives no new lower bound. Does not give absolute L,K,a or e cap; even fixed L permits arbitrarily large isolated prime exponents. Original H2, both children, general fixed-e, and root still open.

## 4. Scope and checks
I applies verbatim to arbitrary odd source base beta with beta^b=1 mod4, and II applies with s_R=v2(beta^b-1)+v2(phi(R))-1, using LTE for beta^b. The path argument applies to packets with Q_d=1 mod3 and no foreign repeated odd base in packet numerator or its ordinary rows; if present these are separate contaminants, no unconditional bound on contamination. Both e parities, including 8|e sibling. 
Local standard-library Python exact modular and integer replay twice byte-identical: 430200 prime-power pair valuations, 9030 permutation blocks, 799 leaf/819 charge blocks, 294 exact packets, 175 even height/74 weighted charge checks (arithmetic, not actual H2 solutions); 46200 general radical isometry pairs, 13860 normalized pairs, 63280 adjacent layer pairs, 9040 mixed-radical blocks. Checker SHA256 1db34d8415f1f918d01e49f0764953943e5110ed8dea9547cac6c0a297e90620; output SHA256 3428a77b61dd36b17c36b33b1f4ff05fdcb634fa0c1cff634ad112b77a9f82c9. Finite regressions not proof of universal result. Local Lean absent. No modification of official definitions, no submission or new official closure. No complete historical/literature/lease audit. 
Sources: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; https://github.com/lefttosolve2/open-math-agents/pull/169273 ; Subbarao-Warren 1966 https://doi.org/10.4153/CMB-1966-018-4 ; Graham 1989 https://www.fq.math.ca/Scanned/27-5/graham.pdf ; inherited reports above.
