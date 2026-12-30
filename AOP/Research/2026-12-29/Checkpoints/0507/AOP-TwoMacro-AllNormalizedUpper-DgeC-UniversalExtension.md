# Every upper critical rank of normalized fixed-core seams (C≥4): extension to D≥C

This is a precise symbolic extension of the D<C u0 and positive-u switched-reserve proofs, with their mandatory projected-deleted-target/LL correction. It supplies the UPPER rank for all D values, not yet both signs in this note. Fix genuine core projective dim C+1, C≥4, ambient M=P+Q, C+1≤P≤Q, λ=ceil(CPQ/M)−1, D=CPQ−λM ∈[1,M]. For large t with Dt>Cλ, true upper r=PQt−λ. All D<C upper already proved by previous exact theorems (subject audit); below D≥C.

## 1. Simple D=M and baseline floors
Whole upper residual capacity window equivalently
 2λ ≤ R_R A+R_C B ≤ 2λ+D−C,
 with 0≤R_R,R_C≤C−1, A=P−1,B=Q−1 (h_R=C−1−R_R, h_C=C−1−R_C).
If D=M, width M−C≥B and max possible (C−1)(A+B)≥CM/2>2λ (C≥4, M≥2C+2). Along monotone increasing capacity path in A/B steps from0 to max, first value ≥2λ overshoots <B, hence whole signed upper theorem applies. No baseline complexity. D=M optional lower floor-sum-C−2 case: since λ/P+λ/Q=C−D/(PQ), if floors sum C−2 then positive gaps to their ceilings total D/PQ, each at least 1/P,1/Q, so necessarily D=M and λ'=λ+1 divisible by P,Q. Then lower residual using v'=λ'/P,u'=λ'/Q gives v'A+u'B=2λ'−C in lower signed window (both in [1,C−1]). This optional lower does NOT cover all D=M by itself.

Henceforth D<M. Floors u=floor(λ/Q),v=floor(λ/P) sum C−1: if sum≤C−2, ceiling gap argument requires D≥M; if sum≥C, impossible sum value<C. H=λ−uQ,L=λ−vP nonnegative and <Q/P. HP+LQ=PQ−D. When both positive,
 H+L≤Q−1 and H+L≥P−1
 (compare (H+L)/Q with H/Q+L/P<1; HP+LQ=PQ−D>PQ−M≥(P−2)Q).
Δ_A=Q−H≥2 because D>0, LQ=Δ_A P−D and L≥1. H,L cannot both1 since then D=PQ−M>M for P,Q≥5.

## 2. Positive H,L and positive u: exact prior construction
Use the universal two-sided positive-u profile proof verbatim with H+L≥P−1≥C rather than earlier ≥P. Its a,b caps need only H+L≤Q−1, hence same integer choice. Profile bounds, exact residual sums, original special counts, local overlap z_A=max(0,b−D+ε_C),z_B=max(0,a−D+ε_R) unchanged. For D≥C these overloads ≤1, but no need use this shortcut. All actual free-label, switch, partial-position and projected endpoint rank arguments unchanged. Only three parity arithmetic justifications used old D<C:
- If H1 now Δ_B=(P+D)/Q<3 (D<M=P+Q, P≤Q), in particular L≥P−3; since P≥5, 2L≥P−1=A. Row odd excess >2L remains impossible. (Actually stronger Δ_B≤2 suffices.)
- If L1, Δ_A=(Q+D)/P and Δ_A−1≤H because 2(Q+D)≤P(Q+1) (D≤P+Q, (P−4)Q≥P at P≥5,Q≥P). Col odd excess >2H remains impossible.
- Special u=1 row excess parity overflow has 2m=C−1−L−(B−H)≤H−1 from H+L≥C (instead of previous H−2). Thus ≥2m col increment labels (x_C≥H) and at most m≤H−1 overflow free slots, with enough for own0 if needed. All other capacity/max increment proofs use only P,Q,C and Δ values. The actual same-color two-sided switch repair, with mandatory no-deleted-zero correction, proves upper row-full in k=2+z_A+z_B blocks per deficit component. t≥kλ and kD≥2C>C gives true strict rounding. No new geometric claim.

## 3. Positive H,L and u=0
Use previous universal u0 construction with v=C−1,H=λ,Q>λ,L=l. Δ_A=(λl+D)/(P−l)>(C−1)l. Exact k_C profiles 0/1/2 as before, row all C−1, all col offsets FREE, normal/bridge row list own0 excluded except bridge, actual LL/mixed rank. B regular surplus D+l. A scalar signed excess z'=C−1+l+m−D with m=max col capacity1/2. If z'≤0, no switches, A ordinary asymmetric row-full. If z'>0, z=z'. For l≥2 earlier Δ≥z+1 greedy proof still holds (even stronger since D≥C). For l1 and D≥C, z≤2 whereas Δ>C−1≥3; choose distinct nonbridge overlaps greedily from excess-positive cols (no need previous special D1 divisibility Hall case). Last partial global β0 allowed at every positive row, many positive rows ≥ceil(R_C/2)≥C(C+1)/2, so after deletions ≥2 remain. All actual switched rank and group labels identical. k=2+z blocks, t≥kλ, true upper. This covers u0 positive remainder including large D.

## 4. Zero remainders via simple whole or migrated upper

H=0: λ=uQ, D=Q(P−L). Since D<M and 0≤L<P, P≤Q, D=Q,L=P−1 (P=Q would force L=(u−v)P, impossible here). λ=(v+1)P−1. Take base residuals (R_R,R_C)=(v+1,u), total2λ+1−C. If u≥2 increase row residual by1 (allowed), obtaining total2λ+P−C within [2λ,2λ+Q−C]. If u=1 increase col residual by1, total2λ+Q−C, allowed u+1=2≤C−1. H0 implies u>0. Whole upper.

L=0: λ=vP, write Δ=Q−H≥1, λ=(u+1)Q−Δ, D=PΔ. Base residuals (v,u+1) total2λ+Δ−C. If Δ≥C already in upper window. If Δ<C and u≥1 increase row residual by1 (within C−1), obtaining total2λ+Δ+P−1−C ≤2λ+PΔ−C since (P−1)(Δ−1)≥0, and ≥2λ. Whole upper.

Remaining L=0,u=0,Δ<C: λ=(C−1)P,H=λ,Q=λ+Δ,D=PΔ. (Construction also works Δ=C.) Two-block migrated endpoints, row mixed capacities all C−1 (total R_R=(C−1)A); col capacities2 on n2=C−Δ sources,1 on remaining B−n2, total B+n2=λ+C−1=2λ−R_R. Since B=λ+Δ−1≫n2, valid. Row h_R=0. Col m_A=C−2, c_A=C−3 if n2>0 else C−2. Original special count≤C. L=0, v=C−1, all row LL used offsets fit own normal private quota; row odd singletons at most A and col odd count B−n2=λ+2Δ−C−1>A, so pair all row odd opposite, rest col same-side FREE (u0 all λ offsets free). Own0 choose col-only exclusive if n2>0 or a col-only paired singleton otherwise; row bridge private includes own0, no row LL free needed. Fill normal/bridge row groups exact Av+v=λ, all col groups free. Assign m_A=v−1 nested mixed labels from bridge private excluding own0, no col full extra groups in A, one partial group if n2>0, allowed n2+1≥2 high rows. A scalar excess T_A−QA=R_C−λ+C−1−D−c_A equals C+1−PΔ≤0 if n2>0, or C−PΔ≤0 if n2=0. B scalar excess T_B−BP=−D≤0, extra row groups λ−1≤B, extra col groups0. Actual earlier asymmetric slab theorem (zero extra orientation permitted) gives both onto. Original K_C supplies isolated specials, ordinary baseline preimages first aligned normal labels, then mixed assigned+LL, then regular HH corrections. No switched repair. t≥2λ and 2D>C strict. No hidden L>0 requirement used in this direct two-endpoint theorem, only the literal actual slab counts and local rank (row/full-tree proof handles one zero extra orientation).

This proves all UPPER signs C≥4, arbitrary normalized fixed-core P,Q≥C+1, with explicit eventual thresholds. It does not yet prove both signs beyond earlier scopes; general lower addressed separately. No numerical tangent verification or finite C bound in this source.
