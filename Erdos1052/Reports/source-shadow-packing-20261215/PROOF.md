# Subset source-shadow packing: cancel ALL exterior smooth mass
2026-12-15 JST. Continuation of joint-shadow-escape (86794d0ee8a4670aff3ae0e6837c57c6b6c5da72). New path-sensitive subset inequalities independent of external multiplier sums, cut-root complement sizes and number of exterior rows. Apply to ANY actual source forest (not just joint zeros) of the assigned odd-a H2 and arbitrary incomparable marked repeated blocks, and separately to disjoint source quotient groups. Five-source always nonvanishing; binary under explicit pole condition. Not an absolute X,a,e bound.

## 1. General factor groups and marks
In assigned odd-a single-five H2, all ordinary primes distinct, rows p+1=m_p prod children, m_p=2^h5^w, h>=1,w>=0. Binary isolated 3, five isolated 313->157->79 component (e=4 mod8) have been removed. Thus every remaining ordinary label >=7 and outside 2,5,3,313. Full UPN equation implies total ordinary abundance <2, so every subforest abundance <2. Work in one complete source group: any complete disjoint union of true root subtrees with root product Q. Suppose Q=(b^N+1)/(b^n+1), b=2 or5, n>=1, N/n odd integer >=3. Actual examples: whole remaining binary n=1,N=a; whole remaining five n=4,N=e. More generally any adjacent divisor-chain quotient (Section 5). All results below for this group are conditional only on actual group/root identity and on nonzero shadow residual as specified.

Select ANY nonempty set S of mutually incomparable unary repeated blocks (ancestor/descendant incomparable between their tops), each word repeated k_j>=2; let r=|S|. M_j word multiplier product, V_j its translation, U_j/G_j=theta_j=V_j/(M_j-1) in lowest terms, 0<U<=G, G odd, G<M, q_j bottom prime >=7, C_j=G_j q_j-U_j>0, p_j=(C_j M_j^k_j+U_j)/G_j actual top. The tops are incomparable cut roots of some downward-closed cut in this group (choose union of their descendant subtrees, plus arbitrarily many other subtrees, without ancestors of marked tops). In a preexisting joint zero one can simply keep its completed cut and mark ANY subset of the open blocks in a group. Nothing here requires joint zero. All unmarked cut root labels may be arbitrarily large. Put P=prod_S p_j, G=prod_S G_j, A=product all unmarked cut roots. Let D_in,D_out be products of actual smooth multipliers, and F_in,F_out corresponding abundance products. F=F_in F_out<2. Exact cancellation of prime supply gives
 D_in D_out=Q F, D_in=A P F_in,
 so A D_out=Q F_out/P.                                 (E0)
No separate bound on A, D_out or either transfer charge is required.

Shadow Z replaces each selected top p_j by theta_j and evaluates entire exterior with actual multipliers, leaving unmarked cut roots actual. Each input appears once, hence G Z integer, rational numerator and denominator odd. As in joint-shadow-escape, use envelope L=1 at marked tops, L=s at unmarked roots, L=m prod child L or +1 at unaffected/affected exterior rows respectively. Each affected path begins at a selected top; growth >=2 yields total envelope penalty <5/2 per path. Hence
 |Z| <= A D_out (5/2)^r = Q F_out (5/2)^r/P.              (E1)
This is the key cancellation of ALL exterior resource product. It does not rely on the stricter joint-zero abundance bound. No dependence on cut-root complement sizes after cancellation.

## 2. Source path depth and nonvanishing
For b=2 or5 define alpha_j=v_b(C_j)+k_j v_b(M_j)+sum_{v strictly above p_j}v_b(m_v) up to actual true root. Every ancestor on this path is exterior to the cut; paths may merge. Telescoping individual input substitutions and clearing G as in preceding report yields
 v_b(G(Q-Z))>=min_S alpha_j.
Put d=min(N+v_b G, min_S alpha_j). Exact source relation (b^n+1)Q=b^N+1 implies
 b^d | (b^n+1)G Z-G.                                    (C)
For b=5 the last integer is odd and nonzero, for ANY S and whole exterior. This is NOT special to removing root 313; it also works on each odd quotient group because b^n+1 even.
For b=2 this integer might vanish (Z=1/(2^n+1)), hence we explicitly retain exception. A useful sufficient condition, valid without any exterior restrictions: let s outside {2,5} be a prime that does not occur as any actual ordinary label anywhere in this group. If EVERY selected G_j is divisible by s, then each selected theta has negative v_s. Every unaffected subtree evaluates to actual s-free prime, each affected row has at least one child of negative valuation and no child of positive valuation: its product times the s-unit multiplier has negative valuation, subtracting 1 preserves it. By induction v_s(Z)=-sum_S v_s(G_j)=-v_s G. Thus v_s((b^n+1)Z)=v_s(b^n+1)-v_s G, so residual nonzero whenever these two valuations differ. On binary actual groups after fixed 3 removed, 313 absent (protected five root) and 2^n+1 s-free for s=313 because n|a and 313 not supplied by binary source. Hence ALL nonempty subsets of incomparable binary blocks carrying a 313 denominator satisfy nonvanishing. Also s=3 absent; for n|a odd, v3(2^n+1)=1 from actual multiplicity-one supply of 3. All subsets of 3-pole blocks with total v3 G>=2 satisfy nonvanishing. Do not claim all binary subsets qualify, or that mixing in other shadow inputs without the pole is safe (could introduce positive valuations in a sibling subtree).

## 3. Exterior-free complement gap and arbitrary subsets
Assume residual in (C) nonzero. Then by (E1),
 b^d <= G((b^n+1)|Z|+1)
      <= G[(b^N+1)F_out (5/2)^r/P+1].
Since P<=D_in<=D_in D_out=Q F<2Q and F_out<2,
 b^d < [G(b^N+1)/P] [2(5/2)^r+2/(b^n+1)].
As b^n+1>=3 and b^N>=8, r>=1, the square bracket times (1+b^-N) is <=(9/8)(2+4/15)(5/2)^r<3(5/2)^r. Hence
 b^(N-d)> P/[3 G (5/2)^r].                              (G)
The RHS is strictly >1: p_j/G_j>(q_j-1) M_j^(k_j-1)>=12, so P/[3 G (5/2)^r]>(24/5)^r/3>1. Therefore d<N and necessarily d=min_S alpha_j, NOT the direct source exponent branch. This removes the first alternative from preceding off-path criterion when applied to any nonempty marked five set.
Define positive weights lambda_j=log_b(p_j/[(5/2)G_j])>log_b(24/5)>0. Taking logarithms,
 min_{j in S} alpha_j + sum_{j in S} lambda_j < N+log_b 3. (P)
Absolutely NO exterior transfer sums or unselected root products on RHS: source exponent N is not bounded by this theorem. Each alpha_j uses only same-path valuations, including actual exterior path. 
For b=5, (P) holds simultaneously for ALL nonempty subsets of any original incomparable family in the quotient group. For binary it holds simultaneously for all nonempty subsets of a 313-pole family (or 3-pole subsets with total v3>=2). In particular for every such eligible single block:
 k_j v_b(M_j)+v_b C_j+path_j+log_b(p_j/G_j)<N+log_b(15/2).
Using p_j/G_j>(q_j-1)M_j^(k_j-1), this implies
 (2k_j-1)v_b(M_j)+(k_j-1)v_other(M_j)log_b(other)
  +v_b C_j+path_j+log_b(q_j-1)<N+log_b(15/2).
A local weighted half-source constraint, with neither other-row count nor other repeat complexity, and with the full exterior path penalty. For pure own-charge word this caps proportional height as k grows even if external charge is large; mixed words included. Not an absolute cap.

## 4. Ranked and weighted packing on arbitrary external trees
Let S0 be an eligible family all of whose nonempty subsets qualify (all five groups, or binary all carrying 313). Order alpha_1>=...>=alpha_r. Applying (P) to each largest-depth prefix gives
 alpha_t+sum_{j<=t}lambda_j<N+log_b 3, for all t.
Equivalently every threshold u with some alpha_j>=u:
 sum_{alpha_j>=u}lambda_j < N-u+log_b 3.
Thus the number of blocks with depth >=N-v, v>=0 fixed, is <[v+log_b3]/log_b(24/5), an explicit ABSOLUTE bound on this count independent of a,e,X. If v=0 there are none by (G). If marked repeats have k>=K, lambda_j>(K-1)log_b2+log_b(12/5); replace denominator accordingly. In general blocks may have much smaller alpha, so no absolute count for all blocks.
Let Lambda=sum lambda_j. Multiply ordered inequalities by lambda_t and sum. The elementary identity sum_t lambda_t sum_{j<=t}lambda_j = (Lambda^2+sum lambda_t^2)/2 gives
 sum_j lambda_j alpha_j+(Lambda^2+sum lambda_j^2)/2
  < (N+log_b3) Lambda.                                  (W)
Write w_v=v_b(m_v) for each actual exterior row v (b=2 height, b=5 charge), and L_v=sum lambda_j over selected descendants j of v. Exact sum_j lambda_j path_j = sum_v w_v L_v even when paths merge. Thus (W) means
 sum_j lambda_j (k_j v_b M_j+v_b C_j)
 + sum_{v exterior} w_v L_v
 + (Lambda^2+sum lambda_j^2)/2
 < (N+log_b3) Lambda.
This explicitly weights charge in arbitrary disjoint or merging exterior branches by the marked descendants they affect; no requirement that all charge lies on a common path, and no double-counting error. Unaffected rows have L_v=0 and remain unbounded by this inequality alone. This is stronger than taking a minimum over ALL open paths once.

## 5. Disjoint source quotient localization
Write e=4u, u odd; choose ANY divisor chain 1=u0|u1|...|um=u with proper odd quotients >=3 (e.g. successive odd prime factors with multiplicity in any order). For each group Q_l=(5^(4u_l)+1)/(5^(4u_{l-1})+1), the root factors are ordinary disjoint actual five-root subforests: each quotient is an integer odd, and full 5^e+1 ordinary factors squarefree by unique supply; base 626 belongs to removed fixed component. Every marked block belongs to a unique group through its true source root. Apply (P),(W) independently in every group with N_l=4u_l,n_l=4u_{l-1}. Thus charged repeated blocks in a small-index quotient group are subject to its LOCAL exponent N_l regardless of transfer, huge source roots, or exterior charges in all other groups. There is no dependence on OTHER groups' smooth resources. One can sum (W) or the threshold inequalities groupwise, with explicit N_l on RHS. Similar binary chain 1=a0|...|a_m=a: Q_l=(2^a_l+1)/(2^a_{l-1}+1); for each group apply binary nonvanishing conditions above. This localizes to disjoint divisor-chain groups of arbitrary factorization, not to every arbitrary primitive packet with exactly N_l bound.

General factor form: if A0 Q=B0 positive integers, choose d=min(v_b(B0-1)+v_b G,min alpha_j), with +infty valuation of zero, assume A0 GZ-G nonzero. The same telescope, (E1), P<2Q imply b^d < 3 G B0 (5/2)^r/P (2/A0<=2<= (5/2)^r). Thus min-depth congruence yields d+sum lambda<log_b B0+log_b3. If s-pole criterion v_s A0!=v_s G holds (actual group avoids s), nonvanishing. For individual primitive d=q^j r0 (q odd prime, q not dividing r0), use A0=Phi_(2r0)(b^(m q^(j-1))), B0=Phi_(2r0)(b^(m q^j)), Q=Phi_(2d)(b^m), m=1 binary or4 five (prior divisor-lattice-budget). v_b(B0-1)>=m q^j as constant1. Five prime-power packet r0=1 gives parity and quotient above; in general pole selection s cross=3 for five or313 binary and A0 prime to s (A0 divides relevant source factor) gives nonvanishing. This yields packet-specific d vs log_b B0, not the stronger N_l bound for r0>1 since degree Phi_(2r0)>1. No assertion all packet shadows nonvanish for arbitrary selections.

## 6. Scope and sources
This method cancels ALL unselected exterior resource products without assuming joint zero, and permits arbitrary selected subsets with qualifying residual. It does not prove existence of enough high-depth repeated blocks, bound source N, unmarked complexity or unaffected exterior mass. In particular no absolute X,a,e upper bound, no general binary nonvanishing if the exact shadow is 1/(2^n+1), no full H2 closure or Lean verification. 
- Previous exterior envelope and path telescope: https://github.com/miracleyacchi-lab/open-math-research/tree/86794d0ee8a4670aff3ae0e6837c57c6b6c5da72/Erdos1052/Reports/joint-shadow-escape-20261215
- Prior disjoint quotient/cyclotomic lattice: https://github.com/miracleyacchi-lab/open-math-research/tree/81da4e9bc01cadcedb7978dd23d4e143d9551953/Erdos1052/Reports/divisor-lattice-budget-20261215
- Prior reflected support gap with unmarked complexity slack: local repeat_support_gap/PROOF.md; distinct weighted path subset bound here.
- Fixed components and abundance: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
