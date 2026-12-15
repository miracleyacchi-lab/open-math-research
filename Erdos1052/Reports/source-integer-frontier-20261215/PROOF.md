# Integer-shadow frontier packing: all vertices, both sources, and integrated charge-depth budget
2026-12-15 JST. Continuation of source-shadow-packing (464a8eae4879066656ee8559638cae4e790e016a). Removes ALL repetition and protected-pole restrictions, including binary nonvanishing. Replaces the previous label-based envelope by an exact smooth-subtree-mass envelope with costs 1 (positive input) or 2 (-1 input). Every cumulative-depth frontier gives an all-vertex inequality; summing over integer depths gives a global charge moment. Also a conditional polynomial five-exponent bound when charge is concentrated on one path. No absolute X bound.

## 1. Setup
Use the assigned odd-a single-five H2, e=4 mod8, with fixed true-root components 3 and 313->157->79 removed. The remaining binary and five root products are Q2=(2^a+1)/3 and Q5=(5^e+1)/626. All remaining labels p are distinct ordinary primes >=7, and every row p+1=m_v prod children, m_v=2^h_v 5^w_v, h_v>=1,w_v>=0. The abundance of any complete group of root trees is F=prod(1+1/p)<2. For any complete root group with actual product Q, let D=prod m_v; exact cancellation gives D=Q F. For a vertex v, T_v is its entire descendant subtree (including v), D_v=prod_{u in T_v}m_u=p_v F(T_v)>p_v. Select any nonempty antichain S of actual vertices (no selected vertex is ancestor of another); T_v, v in S, disjoint. D_out=D/prod_S D_v is the product of multipliers of all vertices outside these subtrees.

More generally assume A Q=B with integers A>=2, B>=1; in the quotient case A=b^n+1, B=b^N+1, b=2 or5, N/n odd integer >=3, n>=1. This includes whole remaining sources and all adjacent divisor-chain quotient groups in prior work.

## 2. Asymmetric integer envelope; no cancellation exception
At every selected vertex v replace the whole subtree value p_v by any integer t_v. Evaluate all exterior vertices with unchanged multipliers using x=m prod child x-1, and let Z be the product of the new root values. Put
 L(x)=x if x>=1, and L(x)=1-x if x<=0.
Every L is a positive integer. For any integer children x_i and even m>=2:
 L(m prod x_i-1) <= m prod L(x_i).                        (E)
Proof: if prod x_i>0 then x=m prod x_i-1>=1 and L(x)<=m prod |x_i|<=m prod L(x_i). If prod x_i<=0, at least one x_i<=0 and prod L(x_i)>=prod|x_i|+1 (integers; if a zero occurs, prod abs=0, prod L>=1). Thus L(x)=m prod |x_i|+2<=m prod L(x_i). Empty child list has product 1 and belongs to first case.
Multiplying the inequalities recursively over exterior trees gives
 E_root:=prod_roots L(z_r) <= D_out prod_S L(t_v).
For any A>=2,
 0<|A Z-1| <= A E_root.                                  (R)
Nonzero because integer Z cannot equal 1/A. If Z>0, |AZ-1|<A|Z|<=A E_root. If Z=0, use E_root>=1. If Z<0, some negative root and no zero, so E_root>=|Z|+1; then A|Z|+1<=A E_root. In particular no magnitude penalty per exterior path, denominator or residue-field pole. For -1 marks, L(-1)=2; for +1 marks, L(1)=1. Result valid for any integer marks including 0, not only odd ones. These auxiliaries need not be prime or positive.

## 3. Path congruence and exact general factor inequality
For base prime b=2 or5 let c_v=v_b(m_v), and let P_v=sum_{u strict ancestor v}c_u up to the true root. Define alpha_v=v_b(p_v-t_v)+P_v (v_b(0)=infty).
Telescope the substitutions one at a time; at vertex v the correction is (p_v-t_v) times all its ancestor multipliers times integer evaluations of sibling subtrees and the other roots. Hence v_b(Q-Z)>=min_S alpha_v. Put d=min(v_b(B-1),min_S alpha_v). Since A Q=B, b^d divides A Z-1. If all valuations were infinite this would contradict (R). Combining with (E),(R) gives the exact inequality
 b^d <= |A Z-1| <= A D_out prod_S L(t_v)
     = B F prod_S L(t_v)/D_v.                            (I)
In particular in the quotient case,
 d + sum_S log_b(D_v/L(t_v))
 <= log_b(B F) < N+log_b[2(1+b^(-N))].                   (II)
For marks t_v in {-1,+1}, D_v/L(t_v)>p_v/2>=7/2, and 2(1+b^-N)<=9/4 since b^N>=8. Thus d<N, so d=min_S alpha_v, not N. Each singleton, and each nonempty subset of any antichain, qualifies unconditionally for BOTH sources:
 min_S alpha_v + sum_S lambda_v < N+log_b(9/4),
 lambda_v=log_b(D_v/L(t_v)) > log_b(7/2),
 alpha_v<N.                                             (P)
In fact D_v is an integer >=p_v+1>=8 so lambda_v>=log_b4; plus marks can give larger weights. For -1 marks, alpha_v=sum_{u on root-to-v path incl v}c_u=:depth_v. For +1 marks, alpha_v=v_b(p_v-1)+P_v. The signs can be independently selected to maximize alpha or favor larger lambda. Any integer marks also satisfy (I); to eliminate d=N it suffices prod D_v/L(t_v)>2(1+b^-N) (not asserted for arbitrary large marks).
The general B factor form (I) now has unconditional nonvanishing even for A odd and no protected primes. Thus extends to primitive cyclotomic quotients A=Phi_(2r)(b^(m q^(j-1))), B=Phi_(2r)(b^(m q^j)), wherever A>=2 and the roots of B/A give an actual complete group. If B is huge relative to v_b(B-1), cannot automatically remove the d branch. 

For any antichain ordered alpha_1>=...>=alpha_r with fixed signs, (P) gives alpha_k+sum_{j<=k}lambda_j<N+log_b(9/4). For any threshold u therein, sum_{alpha>=u}lambda<N-u+log_b(9/4), so the number at depth >=N-v (for fixed v>=0) is <(v+log_b(9/4))/log_b 4. Summing after multiplying by lambda_k yields the same exact weighted second-moment inequality as before with the stronger weights lambda from D_v and unrestricted subsets.

## 4. Whole-forest threshold frontier and integrated moment (no unmarked branches)
Use -1 marks only. Let depth_v=sum c along root-to-v incl v and depth_parent=0 at a root. Set M=max depth_v (M<N by singletons). For each integer t=1,...,M define
 S_t={v: depth_parent(v)<t<=depth_v}, r_t=|S_t|,
 U_t={v:depth_v>=t}.
Depth nondecreasing down every path. S_t is an antichain, and the disjoint union of its complete subtrees is EXACTLY U_t: each vertex with depth>=t has a unique first ancestor incl itself meeting threshold. In particular S_t nonempty whenever t<=M, even if there are zero-charge vertices. Apply (I) to S_t; d=min_S depth_v>=t, therefore
 t + sum_{v in U_t} log_b m_v - r_t log_b2
 <= log_b(A D)
 < N+log_b(9/4).                                        (F)
The charge below EVERY such frontier appears, not just the selected root charge or a repeated block. Equivalently
 t <= log_b A + sum_{depth_v<t} log_b m_v + r_t log_b2.    (F')
In b=5 this is own five-charge plus log_5(2) times binary height; analog b=2. Since sum_{t=1}^M r_t=sum_v c_v (vertex v is first crossing for exactly c_v integer thresholds), and sum_{t=1}^M 1_{v in U_t}=depth_v, summing (F) gives the global bound
 sum_v depth_v log_b m_v - log_b2 sum_v c_v
 <= M log_b(A D) - M(M+1)/2
 < M[N+log_b(9/4)] - M(M+1)/2                          (J)
for M>0; M=0 gives the trivial zero identity, with no strict last inequality. All vertices included, even those in entirely different branches. No bound assumed on number of roots, depth, count, width, or repetition. In particular at t=M, all maximally deep subtrees have total weighted smooth mass <=N-M+log_b(9/4)+r_M log_b2. The exact RHS log_b(AD) may be smaller.
For a single mark v, (I) gives the transparent off-path individually charged row bound
 c_v <= log_b(2A) + sum_{u outside T_v and NOT strict ancestor v} c_u
                   + sum_{u outside T_v} v_{b'}(m_u) log_b b',   (O)
where b' is the other prime 2 or5. Indeed d=P_v+c_v<N and all ancestor own-charge cancels. No term from other vertices inside T_v, including its own descendants.

## 5. Signed record frontier: also credit p-1, even on zero-charge rows
For each v choose t_v=+1 if v_b(p_v-1)>=v_b(p_v+1), and t_v=-1 otherwise (ties favor +1). Let a_v=P_v+max(v_b(p_v-1),c_v) and R_v=max_{u ancestor incl v} a_u; set R_parent=0 for a true root. Thus R_v>=depth_v and R_v is nondecreasing. With M*=max R_v<N by singletons, for integer t=1,...,M* take first record crossing S*_t={v:R_parent(v)<t<=R_v}; then a_v=R_v>=t at every marked vertex. Their subtrees exactly cover U*_t={v:R_v>=t}. Let r^-_t count minus-sign members only. Formula (I) yields
 t + sum_{v in U*_t} log_b m_v - r^-_t log_b2
 <= log_b(A D).                                         (F*)
Signed records include entire subtrees reached through positive p-1 congruences, not just through accumulated own multiplier exponents. In particular no charge is required on a marked vertex if t_v=+1. By counting levels, sum_t r^-_t=sum_{v:t_v=-1}(R_v-R_parent(v))=:Cminus. For any minus-sign record jump, R_v=a_v=depth_v, while R_parent(v)>=depth_parent(v), so the jump <=c_v. Hence Cminus<=sum_{v:t_v=-1}c_v<=sum_v c_v. Summing (F*) gives
 sum_v R_v log_b m_v - Cminus log_b2
 <= M* log_b(A D) - M*(M*+1)/2.                         (J*)
This controls every vertex by the strongest past signed congruence. It charges no envelope penalty for +1 records. At each common threshold t<=M, U*_t includes U_t, while r^-_t<=r_t: every minus record crossing is an ordinary depth crossing. Thus (F*) is at least as strong as (F) at that threshold, with additional thresholds when M*>M. The moment (J*) is its integrated version; we do not compare the two total RHS numerically when M* changes.
In b=2, h_v=1 forces v2(p_v-1)>=2; in b=5, p_v=1 mod5 gives a positive record increment candidate even when w_v=0. These elementary residue facts show that the signed frontier can add restrictions on entirely uncharged paths. It is not necessary for every such candidate to make a new record (an earlier record can dominate).

## 6. Explicit corollary for concentration on a single path
On whole remaining five source, H=Y-6, W=e-X-1, A=626, Y=floor(X log_2 5), b=5. Suppose some actual root-to-vertex path of L vertices contains all five-charge except K>=0 units (K is sum of w outside that path, not a hypothesis about row count or repetition). Label path v_1,...,v_L root first. For v_i the off-path own-charge in (O) is <=K, and the subtree contains all L-i+1 path vertices v_i,...,v_L so its height >=L-i+1.
Therefore
 w_{v_i} <= K+log_5 626+(H-L+i)log_5 2.
Sum and add K outside the path:
 W <= (L+1)K+L log_5 626+[L(H-L)+L(L+1)/2] log_5 2.
Since L<=H, all coefficients nonnegative and the bracket is increasing for integer 0<=L<=H,
 e <= X+1+(H+1)K+H log_5 626+H(H+1)/2 log_5 2.          (K)
For K=0, since log_5 626<9/2 and log_5 2<1/2, get
 e <= X+1+(9/2)H+H(H+1)/4.
This is polynomial in X (as opposed to previous general e<5^X), under the explicitly stated charge concentration hypothesis. If K is not bounded, (K) does not give that improvement. If charge is entirely zero then W=0 and the result is immediate; actual H2 has remaining forest nonempty. The general frontier and moment (F),(J),(O) do not require K small. No circular inference that K or X is bounded.

## 7. Scope and provenance
This step removes the requirement of a repeated affine word and the exceptional binary rational zero at the same time, improves label weights to full subtree smooth mass, and accounts for all vertices simultaneously using depth frontiers. The theorem is necessary, not sufficient. Even (J) can allow widely distributed charge with M far below N. In particular large unbounded X remains possible under these inequalities alone; no proof of its occurrence or nonoccurrence in actual unitary perfect numbers, no absolute X,a,e cap, no completed H2 or Lean verification.
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Prior source-shadow packing: https://github.com/miracleyacchi-lab/open-math-research/tree/464a8eae4879066656ee8559638cae4e790e016a/Erdos1052/Reports/source-shadow-packing-20261215
- Prior fixed-X five-frontier upper bound: local deliver/PROOF.md, already proved e<5^X.
- Fixed components and odd transfer identities: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
Reproduction: python3 check.py. Synthetic forests test integer envelopes, signed substitution path valuations, exact general factor inequality and depth counting; they do not need actual prime labels and do not establish UPN existence. Separate small exact source quotient controls are included where possible.
