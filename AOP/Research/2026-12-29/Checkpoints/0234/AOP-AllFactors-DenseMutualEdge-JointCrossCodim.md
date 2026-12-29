# Joint mutual-directed cross Hessian codimension (dense-star candidate lemma)

Status: exact stand-alone proposed rank-incidence lemma, independent audit requested. It can strengthen dense b1,d0 global leading relation proofs, but does not by itself reduce the full all-slopes L gate. Do not conflate with the separately proposed relaxed-h theorem.

Let V_i,V_l each dimension L, each decomposed into original blocks with max dimension h. Q_i,Q_l genuinely independent systems of r scalar mixed Hessian rows (conditional actual known data allowed only if true joint dominance). Fix maps A:V_l→V_i, B:V_i→V_l both rank r=L-k, k>=1. For scalar mixed Hessians H_i,H_l consider shifted cross block
C=H_i A + B^T H_l : V_l→V_i^*.
For a>=0,p=r-a suppose rank C<=p. Then C has kernel dimension>=k+a. If h<=k/19 and r>=2k, the locus of such (H_i,H_l) in the product of mixed Hessian coefficient spaces has codimension at least
C0(a)+.33 k²,  where C0(a)=a(k-h)+a(a+1)/2.
This holds uniformly for every fixed correlated A,B. Empty rank incidence only stronger.

## Exact rank kernel stratum

Let K_A=ker A, dim k; on it C=B^T H_l. Write y=rank(C|K_A), 0<=y<=k. First fix H_l with this y. Choose (k+a)-plane W⊂ker C, and stratify t=dim(W∩K_A), so W∩K_A⊂ker(C|K_A) of dimension k-y. Write u=k-t>=y. Then AW dimension a+u (when a+u>r the stratum empty). Parameter W by its t-plane in that fixed kernel, its AW plane in im A dimension r, and graph lifts into K_A/(W∩K_A). Total dimension at most
t(k-y-t)+(a+u)(r-a-u)+(a+u)(k-t)
=t(k-y-t)+(a+u)(L-k-a).
For each fixed such W, C W=0 prescribes H_i|_(AW × V_i). This is well-defined since on W∩K_A its RHS B^T H_l vanishes; other consistency issues can only make incidence empty. By uniform MixedSpan for independent basis of AW and Z=V_i the independent linear equation count >=(a+u)(L-h)-binomial(a+u,2). Subtracting W parameters gives
C0(a) + k y + u²/2 - u(y+h-1/2).
Thus for fixed H_l in this stratum, H_i rank-incidence codim >=C0(a)+k y-(y+h)^2/2, completing square (drop nonnegative u/2).

## Cost of y strata in H_l

If y>=k/2: concavity of k y-(y+h)^2/2 on [k/2,k] gives min endpoints, with h<=k/19. At k/2 normalized lower .5-(.5+1/19)^2/2>.347; at k lower 1-(1+1/19)^2/2>.445. Thus H_i cost >=C0(a)+.34 k².

If y<k/2: rank(B^T H_l|K_A)<=y forces a (k-y)-plane W0⊂K_A with H_l(W0,E_l)=0, E_l=im B dim r. MixedSpan gives >=(k-y)(r-h)-binomial(k-y,2) linear conditions on H_l, vary W0 dimension (k-y)y, so H_l codim >=(k-y)(r-h-k)+(k-y)(k-y+1)/2. At r>=2k and h<=k/19 this is >=(k/2)(k-h)+k²/8 >.598 k². For each fixed such H_l the preceding H_i extra is >=-h²/2 (concave function over [0,k/2], minimum at 0 or k/2; y=k/2 positive), so total codim >C0(a)+.596 k². All finitely many y,u strata combine by actual incidence/fiber dimension. Hence uniform claimed .33 k² bound conservative.

## Independent scalar tests and actual known partial constraints

For fixed independent lambda_1,...,lambda_N in the row coefficient space, their pairs (H_i,H_l) are arbitrary independent points in the mixed coefficient product (linear independent combinations of independent rows). Thus each joint rank condition above costs at least C0(a)+.33k², adds for tests, including after conditioning truly joint independent Q_i,Q_l on known linear jet data. Vary A,B in any uniform necessary parameter spaces of dimension D, and independent lambda in projective dimensions at most r-1 each, or use generic projective test-subspaces lemma to charge only r-1-m for an m-dimensional bad locus. This proves a finite-dimensional uniform constructible incidence over correlated actual maps; no generic A,B assumption. In dense b1,d0 actual mutual edge A_il,A_li both rank r (or r+1 under possible extra-row slot), because no shared correction and each nonzero offdiag coefficient gives its sectional actual map. The freely chosen E_i,E_l of r-dimensional complements plus known k partial dedicated row-plane constraints T A_li=alpha U from the conditional true joint-jet lemma give D<=r²+(r-k)L+1 for chosen A_il input r columns if restricting it; for the present FULL cross block lemma, count entire A_il valued in E_i, budget rL (not just selected r²!), so D<=(2r-k)L+1 unless additional constraints established. **Do not reuse the selected-column r² budget for the full cross proof.** One-way edge A_li=0 is simpler: rank(H_i A_il)=rank(H_i|E_i) depends only on its fixed freely generic image E_i, not actual A_il parameters. Per-scalar low rank has direct mixed-kernel codim C0(a), no A operator parameter expense. For mutual edge the gain .33k² is especially useful near small scalar a with many lambda tests, but checking low-rank tests and exact upper rows still required. If one or both actual ranks r+1, trim each by rank-one map to rank r; scalar rank bound increases at most 2, so use a'=r-p-2 when nonnegative (and count trim parameters/constraints explicitly). This note does not assert low threshold margins of a complete dense global proof.

Architecture limitation of lowering full L gate to O(c²): in sparse c=bj+d+1, d<=j-2 near lower, r=jL/c+epsilon (epsilon≈j), k=L-br, all-but-one shared gauge capacity
(j-1)k-d r=((j-d-1)/c)L-[(j-1)b+d]epsilon
can be negative at L=K c² for large c near d=j-2 and b fixed. This is a proven limitation of that gauge method, not a counterexample to rank or to AOP. It is safe with L≫c³. Consequently the mutual edge improvement alone cannot justify the whole L² gate.
