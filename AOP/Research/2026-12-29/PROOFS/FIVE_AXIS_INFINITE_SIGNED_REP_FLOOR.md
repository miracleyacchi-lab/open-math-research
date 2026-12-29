# Infinite signed REP strip for the true five-axis floor

30 December 2026 JST. Exact sufficient paper theorem, pending secondary audit and Lean. For a=5,b>=10000 and (9/20)b<=t=c−(b+3)<=(9/10)b, the true critical floor r=floor(5bc/(b+c+3)) attains expected affine tangent rank. This applies also on the portion with E<=2b: its assumptions are direct exact repeated gates, not the original finite FIVE search-box restriction E>2b. Earlier [REP §§1–5](https://github.com/miracleyacchi-lab/open-math-research/blob/460ee1606f18e241b197b20950df43c90e6314b1/Friedland/Workstreams/RECT-H3/2026-12-16/core-seam-and-repeated-eigenslot/REPEATED_EIGENSLOT.md), blob 3171b97e195aee9baf846454cb2f73d0abc3601b, proves the exact actual ceiling on this t,b range (its upper bound t<=b−315 holds). The underabundant independence direction uses the signed repeated-slot theorem previously audited in AOP-Five-Axis-Underabundant-Signed-Mixed-Repeated-Gates-20261230.md. Neither a numerical run at finite b nor cubic-root identity alone is used as a proof of this strip.

## Actual assignment and exact margins

Same balanced 5 owners and geometry as REP. Write r=5m+h, D=2m−b, x=t/b, D*=bt/(2(b+3)+t). With the true floor, D*−2<D<=D*. Hence .18b<D<=9b/29, m>=.59b, D/m<=9/19, K_g>=10m/19−1. The projected third length satisfies x m<=ell_g<=x m+7: subtract xm from t−D+3−u_g−u_(g−1) as in the signed MIX note, and use 0<=D*−D<2, x<=.9. These bounds involve the actual owner bits u_i and are uniform.

Let σ=r(L+c)−5bc<=0 and choose the same signed balanced parts σ_g. The exact integer allocations X_g and cyclic sums C_i of REP §§2 remain valid, with range C at most 2b+t+30 by the same MIX expansion (the signs only enter the size-1 rounding deviations). Put y_i=C_i−min C+λ, λ=0,...,5. Since d_i=D+u_i+u_(i+1)>5, choose λ avoiding every y_i≡0 mod d_i. The actual remainder r_i satisfies 1<=r_i<d_i and q_i=floor(y_i/d_i)<=17 since y_i<=2.9b+35, d_i>.18b. The primary count p_i=M_i−q_i−1 obeys m−18<=p_i<=m. All owners as well as the active source/target pairs obey the following actual local and physical gates from FIVE §4/REP:
- p_i>=2d_i+40, K_g−40>n_i=d_i+1, because D/m<=9/19, m>=5900;
- p_i>=K_g+5 because D>.18b, p_i>=m−18;
- p_i−ell_g>=3q_j+1 from ell_g<=.9m+7, p_i>=m−18 and m>=5900;
- 2(p_i+1+q_j)<=5(ell_g−q_j−1) from ell_g>=.45m, q_j<=17;
- ell_g>=q_j+r_j+2, since ell_g−D>=t−2D+1, and t−2D>=t(t+6)/(2L+t)>.069b with b>=10000.

To check the needed saturated primary projection after 40 middle directions are deleted, abbreviate K=(b−D)/2, p=p_i,n=n_i and ell=ell_g. Then K_g<=K, ell<=t−D+3, p>=m−18, n>=D+1, so
K_g ell−pn <= Kt−bD+3K−m+18(D+1).
The identity Kt−bD=[bt−(2b+t)D]/2 is at most 3D*+2b+t since bt=(2b+t+6)D* and D*−D<2. Also 3K−m=b−2D<.64b. Combining these with D,D*<=9b/29 gives K_g ell−pn<10.1b+18<40ell, using ell>=.45m>=.2655b. Thus p n≥(K_g−40)ell, the exact local projection gate (9) in REP. The original cubic-root local proof applies to K_g−s across 0<=s<=40 by the preceding displayed width gates.

Finally ∆=N_g−p_i−q_j−2−σ_g>=2m−19, since N_g>=3m and −σ_g>=0. The ordinary loss parameter is Λ=r_i+q_j(n_i−d_j)<=D+1+34, because the balanced adjacent bit sums differ by at most 1. Hence ∆−Λ>=40, and ∆ dominates the demanded ordinary count N0=N_g−p_i−q_j−2. These inequalities verify exactly the concrete repeated gate of FIVE §4 with k=40 (or with the smaller maximum needed k), before invoking any tangent result.

## Actual rank

The same nonempty open actual stratum of REP realizes the primary divided difference, external mixed rows, common whole-secondary plane and their true ordinary evaluations. No modification to the genuine projections, split label equations or simultaneous parameter lifting is made by signed σ. The original enlarged-row argument supplies independent H_0,H, with smallest-subset Hall rank on ≤40 ordinary rows by ∆−Λ>=40 and ell bounds. For larger subsets their whole-space rank increment is ∆ because any 40-deletion primary projection is full. Underabundance gives N0<=∆, so keep all ordinary rows with independent rank instead of retaining only a saturating subset. Relative to the retained own/full pivots, each receiver now contributes exactly K_g ell_g+σ_g. Taking the product of true nonzero minors on the same allowed raw parameter space and reversing the genuine perturbation limits gives total affine rank 5bc+σ=r(L+c). Smaller ranks follow by independent subsets, and the prior ceiling proof yields the remainder of the secant sequence. No extension past t=.90b asserted here.
