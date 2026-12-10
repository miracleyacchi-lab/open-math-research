# Arbitrary dependent affine blocks, mixed three-row height bounds, and residual antichains

2026-12-10 JST; M/C/O. Start main 07a8ab55cb027477fc5eab22e7f69f2ec42be2a0, previous report ../independent-block-defect-20261210/PROOF.md blob 66f9b367eb2069a172914ae29d915a86d936847a. Exact official parent and R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread, PR169273 merged; public H2 page all four children open. All exact hypotheses, both e parities and sibling distinction preserved. Workflow, storage guard, source pointer and verification reviewed. Targeted review, not exhaustive reproof or all official notes/lease audit. No worldwide novelty claim.

## 1. General arbitrary-component affine inequality

Let beta be prime, Q=C A=beta^k+d, 0<d<beta^k, gcd(Q,beta)=1, C>=1, A=prod B_i, all B_i>=2, m>=2, U_i=beta^s_i, s_i>=0, 0<R_i<U_i B_i. Write R=prod R_i, p_i=U_i B_i-R_i, f=C prod p_i-beta^k prod U_i>0. Positivity is sufficient, no primality required here. Put eps=(-1)^m. Assume the three explicit nondegeneracies
 (i) A f != eps R d;
 (ii) f != eps C R;
 (iii) P f != -eps R' d_s, for s with least U_s, P=A/B_s, R'=R/R_s, d_s=U_s d-C P R_s.
The theorem is
 Q < max(4 d^3 f^3, 20 R^6 d^7 f).
For m=2, (iii) is automatic, and the stronger bound is
 Q < max(2 d^3 f^3, 2 R^4 d^7 f).

Proof: any subblock has positive relative defect, since the ratio decreases by factors 1-R_i/(U_i B_i) in (0,1), so U_i B_i d>R_i Q. With Z=beta^k and M=min(Z,U_i), the product congruence gives A f=eps R d modulo M. By (i), M<=Af+Rd. If M=Z then Q<2Z<=dA M; otherwise use U_i B_i d>R_i Q with B_i<=A, R_i>=1. Thus
 (1) Q<d A(Af+Rd).
Modulo min U_i, f=eps C R. Condition(ii) gives U_s<=|f-eps C R|<=f+CR. After s alone, C P p_s=Z U_s+d_s, so P<U_s d/(C R_s). For M_s=min(Z U_s,U_i : i!=s), the remaining product congruence gives P f=-eps R' d_s mod M_s. By (iii),
 M_s<=P f+R' d_s=R' U_s d+P(f-CR).
If CR>=f, U_s<=2CR and M_s<=R' U_s d. If M_s=Z U_s, Q<2Z<=2R'd<=2Rd. Otherwise M_s=U_i, i!=s, and positivity gives
 Q< P d M_s/R_i <= P U_s d^2 R'/R_i
   < U_s^2 d^3 R'/(C R_s R_i)<=4 C R^3 d^3.
Thus A<4R^3 d^3 and (1) gives Q<16R^6 d^7 f+4R^4 d^5<=20R^6 d^7 f.
If CR<f, U_s<2f, and using the upper bound on P,
 M_s < U_s d f/(C R_s).
If M_s=Z U_s, Q<2df. Otherwise Q<P d M_s/R_i < U_s^2 d^3 f/(C^2 R_s^2 R_i)<4 d^3 f^3.
For m=2, eps=1 and (iii) holds since both terms positive on opposite sides. Now CR>f gives U_s<CR, and R'=R_i for the sole remaining component, so in the second case A R_s<R^2 d^3. Apply (1) to obtain Q< R^4 d^7 f+R^3 d^5<=2R^4 d^7 f. If CR<f, U_s<f, so the same reasoning gives Q<2d^3 f^3. This proves both inequalities.

Nondegeneracy audit: gcd(A,d)=1 and gcd(P,d_s)=1. For odd m the full residue cannot vanish; for even m equality(i) forces A|R. For odd m equality(iii) forces P|R', for even m it is impossible. Thus R<min B_i ensures (i),(iii). Equality(ii) requires even m, f=CR and C=1 (C divides beta^(k+sum s_i), beta-coprime). If all R_i are beta-coprime and the minimum s_i is unique, expansion of prod(U_i B_i-R_i)-R has exact beta-valuation min s_i, contradicting beta^(k+sum s_i). In particular for m=2, f=CR forces equal heights when R_i are beta-coprime. No assertion that all these degeneracies are universally excluded.

Application to arbitrary genuine dependent blocks: the inserted rows form an induced forest. Each connected component ending at a surviving newly inserted root has total own height s_i, total consumed old product B_i (including old cross-charge with multiplicities), and genuine final root p_i. Successive p=beta^h times old and new child products minus 1 gives by induction 0<p_i<U_i B_i. Thus define R_i by subtraction, with no bound on number, length or branching of internal rows. The components use disjoint consumed factors with multiplicities and give precisely the hypotheses above when each B_i>=2. If the block is an actual terminal block f=1, either R>=min B_i or the nondegenerate bound Q<20R^6 d^7 holds; the constant-residue exception then has C=R=1, hence all R_i=1 and is covered by the independent genuine-prime theorem in the prior report. Components consuming B_i=1 and nonterminal degeneracies remain separate cases. This is a necessary condition, not an absolute defect/offset cap.

## 2. Mixed three-row blocks: no small independent height, arbitrary cofactor

Inherit the prior all-length Fibonacci bound at alpha=.025, fixed D>=1, k>=K=10^7*(1+ceil log2 D), z=log2 d<=b0*k with b0=.025001, log2 f<.129k. No intermediate goodness. Binary Q=Cqr=2^k+d, distinct old ordinary primes q,r. H=2^h,J=2^j,L=2^l, U=HL; write b=1,B=q for pure block p=Hq-1,s=Lp-1, or b=q,B=1 for decorated block p=H-1,s=Lqp-1. In either case s=Uq-R with R=Lb+1, t=Jr-1, f=Cst-2^k UJ, B b=q. E=Jd-Cq, D0=Ud-RCr, d2=H E-bCt are positive actual intermediate defects. Identities:
 E D0=C R 2^k+d f; t D0=U2^k+r f;
 B d2+E=H B E-J2^k; q f+R E=U q E-RJ2^k;
 f=L d2-Ct.
Let M=min(H,J2^k), M2=min(U,J2^k). If f<CJr, 32 b E<M and 4q f<M, the first positive modular identity gives B d2>=M-E>M/2. Hence L B d2=B(Ct+f)<2 B C Jr, giving L b<8 J2^k/M. If M2=U, R E<=2 L b E<U/16. If M2=J2^k, R E<16 J2^k E/M<M2/2. In either case qf<M2/4, and q f+R E is a positive multiple of M2 smaller than M2, contradiction. Here f<CJr follows for the checkpoint application from Jr d>Q and f<2^(.129k).

Pure: if j<=.397k, E<Jd<=2^(.422001k), q<Jd/C<=2^(.422001k), h>k-z-log2 q>.552998k. Thus M>2^(.552998k), q f<2^(.551001k), satisfying the criterion, contradiction. Therefore j>.397k.
Decorated: if j<=.45k, q,E<Jd<=2^(.475001k), h>k-z>=.974999k. Hence q E<2^(.950002k), q f<2^(.604001k), M>=2^(.974999k); criterion again. Therefore j>.45k. Both statements have no restriction on C or mod3 classes.

## 3. Improved offset, cofactor and small-old-root restrictions

At late charge-free checkpoints with all five involved prime labels q,r,p,s,t equal to 1 modulo3 (including the new pure leaf in the decorated case), h,j,l are odd. For the two-track theorem A=qr and A does not divide R: q does not divide Lq+1 in the decorated case, and in the pure case q|L+1 would imply q|s>q, contradicting primality. Also f=CR impossible: it forces C=1 and equal total heights h+l=j, which contradicts parity. Thus Q<max(2d^3 f^3,2R^4 d^7 f). Since 4*.173+7*.025001+.129=.996007<1, we obtain R>2^(.173k).
Pure: R=L+1 gives l>.172k. Since j>.397k, f=C mod min(L,J) forces C+f>=min(L,J), unless f=C. If f=C, C=1; both s,t are >3 and 3mod4 since l,j>2. Their product cannot equal 2^K'+1: for K' odd it must be divisible by3, and for K' even -1 quadratic residue forces every prime factor to be 1mod4. Thus C>2^(.171k), because f<2^(.129k) and min(L,J)>2^(.172k).
Decorated: R=Lq+1 gives Lq>2^(.172k)>8d. Put d1=Hd-Q. Since d1+d=Hd-2^k is a positive multiple of min(H,2^k)>=(2^k/d), d1>=2^k/(2d) for these scales. As 2Q/d1<8d, D0=L d1-Cr>L d1/2. Using E D0=C R 2^k+df and df<2^k, E<8 C (R/L)d<=16Cqd, hence J<17Cq. Together with j>.45k, log2 r<.55k+6. No small-C assumption. This also implies the claimed J upper bound whenever the stated Lq and defect conditions hold independently of mod3.

Pure singleton old root bound: additionally inherit previous pure cofactor upper c=log2 C<.590k+1. Write x=log2 r. Suppose x<=.02k. Then j>k-z-x>=.954999k and C>f, J>C. Since f=C mod min(L,J), J<=L would contradict 0<C-f<J. Thus J>L, C=f+Lw with w>=1, l<c. Set M0=min(J,2^k)>=2^(k-z-x). rE+d=Jrd-2^k and D0+rf=JrD0-U2^k are positive multiples of moduli >=M0. Since d,rf<M0/2, E>M0/(2r), D0>M0/2. The cancellation identity and df<M0^2/(8r) give C R 2^k>M0^2/(8r). As R<2L,
 c+l>k-2z-3x-4>=.889998k-4.
Hence l>.299998k-5, c-l<.290002k+6, c>.444999k-2, h>c+x-z>.419998k-2 and j-l>.364999k-1. Write v=(f-C)/L=-w=d2-(J/L)Cr. The pure formula d2=H E-C(Jr-1) gives v=C mod min(H,J/L). Since C=f+Lw, f+w=0 mod min(L,H,J/L). But f+w<2^(.290002k+7) and this modulus exceeds 2^(.299998k-5), contradiction. Thus r>2^(.02k). The earlier small-cofactor and large-cofactor exclusions remain credited. Intermediate C and balanced moving tracks remain.

## 4. Global residual antichain inequality for every repeated alphabet

For any UPN use the ordinary forest rooted at each special source beta^N+1, special bases 2 and repeated odd bases. Unique ordinary supply and strict downward ordinary edges are from the exact multiplicative identity. For a processed downward-closed prefix T, let V be the unprocessed vertices of this source, k=N-sum_(p in V) v_beta(p+1). The established source-prefix identity is Q_T/beta^k=(1+beta^(-N)) prod_(p in V)(1+1/p). Assume k>=0 and d=Q_T-beta^k>0 (in the multiple-source proper subproduct case k>=1 and d<beta^k).
Take any nonempty antichain S in V (m=|S|). For each ordinary vertex, product of ordinary children <=(p+1)/2<=p; induction replacing vertices by their incomparable descendants proves prod_(p in S) p<=prod_(true roots)p<=beta^N+1. This does not need a bound on repeated bases or count, on ordinary labels, or on height/width. Product expansion and AM-GM give
 d/beta^k > sum_(p in S) 1/p >= m/(prod_(p in S)p)^(1/m) >= m/(beta^N+1)^(1/m).
Thus d^m (beta^N+1)>m^m beta^(km), an exact integer inequality. If d<=D beta^(alpha k) then
 m*((1-alpha)k+log_beta(m/D)) < log_beta(beta^N+1)<N+1.
In particular a good binary checkpoint with 2*((1-alpha)k+log2(2/D))>=a+1 has residual width<=1: the remaining induced forest is a single chain or empty. At alpha=.025,D=1, k>= (a-1)/1.95 suffices. Not the width of the already-processed frontier: this is the residual ancestor order. For any order, throughout an interval with residual width>=m after the indicated k threshold all prefixes are bad. This is a genuine global necessary condition for each source, not a proof that the order has uniformly many bad prefixes or that the chain has bounded length. Applies to original H2, both e parities, 8|e sibling and unrestricted repeated alphabets. Prior source partition and Fibonacci results inherited, not newly Lean-certified.

## 5. Verification and status

Primary V8 BigInt audit check.mjs run twice (and rerun twice during publication), identical JSON:
{"decorated_J_upper":1,"decorated_prime":2789,"decorated_quotient":1,"general_bound":42644,"large_CR":41,"mixed_profiles":156141,"positive_affine":42644,"pure_prime":2296,"pure_quotient":5,"rational_margin_groups":5,"small_CR":42603,"small_j_criterion_profiles":824,"three_plus_components":27274,"two_track_bound":15370}
Independent local Python 3 / SymPy 1.14.0 run twice with byte-identical output:
{'actual_antichains': 351, 'actual_prefixes': 54, 'affine_bound': 26149, 'large_CR_cut': 97, 'positive_affine': 26258, 'small_CR_cut': 28436}
Python checked all five known UPNs, their admissible prefix and antichain controls, and separately sampled affine profiles. Counts overlap; synthetic and prime local profiles are not full H2 witnesses. Only one decorated J-upper profile and five pure quotient profiles were actually exercised; the exact inequalities are mathematical proofs, not exhaustive large-k verification. No universal proof from absence of finite counterexamples. Four report-only arithmetic Lean drafts, Lean/Lake absent in local environment, no active import/kernel/axiom/official checker or submission. No new official node closed. Remaining: unbounded high-defect runs, correction products and degenerate affine blocks, B_i=1 components, intermediate cofactor and switching histories, global repeated-base escape. No absolute a/L/K cap and no completion percentage. Sources: https://github.com/lefttosolve2/open-math-agents/pull/169273 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; https://www.erdosproblems.com/1052 .
