# Terminal cofactor classification and quadratic low-defect obstruction (2026-12-16 JST)

Status M (elementary paper proof), C (exact arithmetic regression of identities), O (assigned H2 and both R2 children remain open). No Lean verification, official submission or full Erdős 1052 proof. Continues chronological-normalized-defect-20261216. The key change is that neither bounded intermediate defects nor a bound on child products is assumed in the terminal cofactor inequalities. No worldwide novelty claim.

## 1. Setting

In a single-five UPN n=2^a 5^e prod_P p, ordinary primes P are distinct outside {2,5}. The exact identity

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p

implies unique ordinary supply and disjoint complete ordinary forests D2,D5, according to their source. A row is p+1=b^h q^w J, J the product of its ordinary children, b,q the two distinct bases, h,w>=0, even multiplier >=2. Write X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1). Then 1<5^X/2^Y<2, Y=floor(X log_2 5), X>=1, X<=e and Y<=a. In the assigned H2 e>=41 and 8 does not divide e. Both forests are nonempty: a=1 gives X=0; a=2 gives at most two ordinary primes and abundance <=(4/3)(8/7)=32/21, below 2/[(5/4)(1+5^-e)]>=20/13 for e>=2. For a>=3, 2^a+1 cannot be a pure power of 5: if 2^a=5^c-1 and c odd, the quotient by 4 is odd and exceeds 1 unless c=1 (a=2); if c even, the two powers of 2 given by 5^(c/2)-1 and 5^(c/2)+1 differ by 2, forcing 5^(c/2)=3. The five source has a nontrivial ordinary factor since v2(5^e+1)=1.

At each increasing-label prefix j let R_j be its ordinary root product and H_j,W_j its total b,q row charges. Put (b,q,K,L,E)=(2,5,X,Y,a) or (5,2,Y+1,X,e). Define T_j=L+H_j, z_j=q^(K-W_j)R_j-b^T_j. All z_j are positive integers and the final z_N=1, T_N=E, from the exact source abundance identities. At insertion p=b^h q^w J-1 with U=R_old/J:

    z_new=b^h z_old-q^(K-W_new)U,
    b^T_new+z_new=p(b^h z_old-z_new).                 (1)

No upper bound on the number of rows, leaves, root counts or side products is used.

## 2. Terminal cofactor and arbitrary odd divisor

Let p_* be the largest label in the source forest. It is a true root because every ordinary parent is larger. Set d=z_(N-1), h=v_b(p_*+1), M=(b^E+1)/p_*. Exact (1) at the terminal gives

    b^h d=M+1.                                      (2)

For any g|E with odd quotient E/g>=3, b^g+1 divides b^E+1 and the complementary quotient is >=b^g+1 (put x=b^g>=2 and use x^2-x+1>=x+1). The ordinary p_* occurs once in the full source integer and thus in at most one of those factors. The other factor divides M, so

    M>=b^g+1,   h+log_b d>g.                         (3)

This argument is independent of the exponents of the other source, overlap of different solutions, and the size or number of internal vertices.

## 3. Binary source: odd exponent and complete even escape classification

For p|2^a+1 ordinary, even a implies p=1 mod4 and h=1. Odd a implies v2(ord_p(2))=1; the supplementary quadratic reciprocity law for 2 excludes p=5,7 mod8, hence p=1 or3 mod8 and h<=2. Indeed for p=5 mod8, 2 is a quadratic nonresidue and v2(p-1)=2, so v2(ord_p(2))=2; for p=7 mod8, 2 is a quadratic residue and its order is odd.

Odd a>1: 3 is a true root and all other ordinary primes are 1 mod3 by unique supply. The source has no factor 5 and is squarefree. Q=(2^a+1)/3 cannot be prime: if prime then Q=3 mod8, h=2, and the row modulo 3 gives h+w odd since all children are 1 mod3. Thus w is odd and Q=-1 mod5, contradicting Q=1 or3 mod5 by odd a. So Q has >=2 distinct ordinary prime factors. If a is prime, each has order 2a (order 2 would give the excluded prime 3), hence >=2a+1. The cofactor M after removing the largest root contains 3 and at least one such factor. Thus 4d>=3(2a+1)+1, giving a<=(2d-2)/3. If a is composite, take g=a/r>=sqrt(a) for its smallest prime factor r. Equations (2),(3) give 2^g<=4d-2. Therefore for every integer B>=1,

    odd a>1, d<=B => a<=max((2B-2)/3, floor(log_2(4B-2))^2).    (4)

Only the final preterminal defect is bounded; all earlier defects, e and X may be arbitrary. By Y>=2X this also caps X in this subclass.

Even a: let B>=1, d<=B, K0=floor(log_2(2B)), a=G u with G=2^v2(a), u odd. Suppose a>max(K0^2,2B,10). Since M=2d-1<=2B-1, (3) excludes composite u (take g=a/r>=sqrt(a)). If u=1, all ordinary source primes have order 2a and are >=2a+1>M; as a>=4 there is no 5 factor, so the source is a single Fermat prime p_*=2^a+1 and d=1. If u>1 it is an odd prime r; applying (3) to g=G gives G<=K0. The quotient Q=(2^(Gr)+1)/(2^G+1)>1 is 5-free: if G>=4 the whole numerator is 5-free, and if G=2 then r!=5 (a>10) and LTE gives v5(4^r+1)=1. Every ordinary prime in Q has order exactly 2a: the only smaller possible order is 2G, which would duplicate a factor of the base source by squarefreeness outside 5. Each such prime >=2a+1>M, so it must be p_* and Q itself is prime. Consequently

    a=G r, r odd prime, G<=K0, Q=p_* prime,
    M=2^G+1, d=2^(G-1)+1.                            (5)

These are the only two even escape shapes above the stated threshold, not proofs that they occur. The Fermat shape is excluded above 1+the bound (4) if the antepenultimate defect is also <=B: deleting p_*=2^a+1, changing a to a-1, and keeping all other components gives an actual single-five UPN, since (1+2^(-(a-1)))/(1+2^-a)=1+1/p_*. The removed row has h=1,w=0 (a-1 odd), so X,Y and all earlier normalized cuts are unchanged. Apply (4) to the odd predecessor's penultimate cut. This argument does not require the predecessor to meet the extra official H2 congruence filters. The prime-index escape (5) is not eliminated.

## 4. Five source: exact terminal charge/defect tradeoff

Use b=5,E=e. Since v2(5^e+1)=1 and p_* odd, M=2 mod4. Equation (2) shows d=3 mod4, so d>=3. For h>=1 write E=k h+r with 0<=r<h and k>=1 (p_*+1<5^(E+1)). From M=d 5^h-1 dividing 5^E+1 we get M|d^k+5^r. Thus d^k>=d 5^h-1-5^(h-1)>=d 5^h/2. Write D=log_5 d,c=log_5 2. Taking logs yields h<=(k-1)D+c, hence

    h(h+D-c)<=E D.                                 (6)

For every g|E with odd quotient r0=E/g>=3, (3) gives h+D>g. If h=0 or D>=g the following inequality is immediate. Otherwise h>g-D>0 and h+D-c>g-c>0; by (6), E D>(g-D)(g-c). Rearrange to obtain the unconditional bound

    log_5 d > g(g-c)/(E+g-c) > (g-c)/(r0+1).        (7)

For a fixed odd prime divisor r0 of e, this is exponential growth in e of the penultimate defect, even with arbitrary five-charge at the last root. It is a lower bound, not an upper bound on X.

For d<=B write L_B=log_5 B, C_B=1+L_B+sqrt(L_B). From (6) (or h=0), h<=1+sqrt(E L_B), so g<C_B sqrt(E). In original H2, E=G u with G=1,2,4 and u>1. If u has at least three prime factors counted with multiplicity, its least prime r0<=u^(1/3)<=E^(1/3), giving g>=E^(2/3), hence E<C_B^6. Thus above this explicit threshold the odd part of e is prime or semiprime; in the latter case u=r s, r<=s, and s/r<C_B^2/G. This permits both primes to grow and does not close the even branch.

## 5. Arbitrary adjacent small-defect cuts: square-root own-charge cap

For any insertion in (1), put d0=z_old,d1=z_new,T=T_new, M=b^h d0-d1>0. Suppose 1<=d0,d1<=B. The nontrivial case h>=1 has h<=T. Write T=k h+r (k>=1,0<=r<h). As M|(b^T+d1) and d0 b^h=d1 mod M,

    M | A=d1^k b^r+d0^k d1.

If b^h>=2B then M>=b^h/2. Let s=A/M be a positive integer. Since b^r<=b^(h-1), A<=B^k b^r+B^(k+1), so s<=2B^k. The exact rearrangement

    b^r(s d0 b^(h-r)-d1^k)=d1(s+d0^k)

has a positive integral bracket. Therefore b^r<=3B^(k+1); also M<=A and M>=b^h/2 give b^(h-r)<=4B^(k+1). Multiplying, b^h<=12B^(2(k+1)). With J_B=log_b B and k<=T/h, this proves h^2<=2T J_B+(2J_B+log_b12)h. If b^h<2B the final bound holds directly, and h=0 is trivial. In every case

    h<=2 log_b B+log_b 12+sqrt(2T log_b B).           (8)

This elementary estimate holds for arbitrary child count and label size, arbitrary intervening forest and foreign charge. In particular fixed B precludes a macroscopic own-charge row with both adjacent defects bounded as T grows; no S-unit or finite-complexity hypothesis is used.

## 6. Persistent-root packing, independent of branching

For any two nested distinct downward-closed prefixes i<j, write A=gcd(R_i,R_j), P=b^(H_j-H_i), Q=q^(W_j-W_i). Then

    P z_i-z_j=q^(K-W_j)(P Q R_i-R_j)>0.

The sign follows from strict growth of prefix abundance, since z_j/b^T_j=q^K/(b^L F_j)-1. The positive integer on the right is divisible by q^(K-W_j)A. Thus

    P z_i-z_j>=q^(K-W_j)A.                           (9)

For an actual forest A is exactly the product of roots persistent between the two cuts. From (1), a root p_i born at row i satisfies p_i z_(i-1)>b^T_(i-1). If two roots p_i,p_j (i<j) coexist at any later frontier, p_i is still active and not consumed at row j, so b^h_j z_(j-1)>q^(K-W_j)p_i. Multiplying gives the exact strict packing inequality

    b^h_j z_(i-1) z_(j-1)>q^(K-W_j) b^T_(i-1).       (10)

This works for any frontier, in particular all true roots or all siblings, and requires no bound on the number of other children or intermediate steps. On the binary source all true roots have h<=2, so for every pair of distinct true roots their preceding defects have product >2^(Y-2). At most ONE true root has preceding defect <=2^((Y-2)/2); if there are R true roots, at least R-1 distinct cuts exceed that threshold, regardless of whether the final preterminal defect is small.

For either source suppose two roots coexisting at a frontier were each born with both adjacent defects <=B. Then (10) gives h_j>L-2 log_b B. Apply (8) at row j and T_j<=E to get

    L < 4 log_b B+log_b12+sqrt(2E log_b B).            (11)

At fixed B, L diverging and E=o(L^2) precludes any such pair. For B>1 and L>4 log_b B+log_b12, the pair forces E>(L-4 log_b B-log_b12)^2/(2 log_b B). This links bounded-defect coexistence to quadratic source-exponent escape without assuming a bounded root/leaf count or unary parents. Large defects may of course occur, so (11) is not an absolute exponent bound.

## 7. Verification, provenance, remaining gap

Executed check.py: 2,151 small exact divisibility controls; 188 source-factor controls, 301 divisor splits, 3 qualifying even escape controls; 1,000 synthetic forests, 20,308 ordered cut pairs and 4,679 live-root pair controls; fifth known UPN checked (a=18,e=4,X=3,Y=6, penultimate defects 1203 and 3). Synthetic composite labels and isolated source factors are not claimed UPNs. Finite tests check the arithmetic only; the universal proofs are above. No Lean or official checker.

Compared selectively with chronological-normalized-defect-20261216, interval-prefix-fibonacci-20261209, exceptional-defect-checkpoints-20261209, root-parity-sparse-stability-20261214, singleton-radical-packing-20261216, row-frontier-divisibility-20261215 and five-frontier-valuation-20261215. The root parity and prime-index nonsingleton constraints are inherited/independently reproved; the use of the exact penultimate cofactor, bounded-defect even classification, five terminal cofactor tradeoff, adjacent square-root cap and live-root defect packing is the present derivation. Scoped comparison only, not archive-wide priority or independent reproof of every earlier report.

Official target: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 . Exact parent source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean . Classical finiteness with fixed component count: Subbarao-Warren (1966), DOI 10.4153/CMB-1966-018-4. Root problem: https://www.erdosproblems.com/1052 .

What is NOT proved: a uniform cap on either penultimate defect, a cap on the number or size of large intermediate defects, elimination of the prime cyclotomic escape in (5), or exclusion of arbitrary a,e,X. In fact (10) makes a blanket assumption of bounded intermediate defects especially restrictive for multiple true roots. Further work must use the global source balance to control these large defects or exclude the remaining source shapes. No claimed official closure or percentage increase.
