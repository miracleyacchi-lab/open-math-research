# Generic full rank of two-sided Cauchy sum by strict Euclidean recursion, and full arbitrary-width no-ordinary two-aux marked classification

Paper-level mathematical candidate, independent audit required. This extends actual cross-tree proof 0b1c071f366260caf340b60c67578e1ae7fd7293d5ede83f7212fe3942cb5dc8 (independent PASS) and two-aux reduction a3796087d7a2a0d961b43baa8e94d73ab518d06dfaff1d661348df4d8e5c2477. It proves complete generic rank of a specific physical-control-derived abstract matrix, then consumes it to close strict rounding in actual C3 mixed no-ordinary two-aux. The resulting arbitrary (a,b,C), t=w=0 two-aux family is a marked theorem, NOT full ordinary AOP/Lean. All dimensions/counts positive where defined. No universal arbitrary matrix position inference.

## 1. Abstract Cauchy-sum theorem and safe base

For positive integers m,n,s,r, choose arbitrary matrices Λ size n×m and M size r×s, and real positive parameter lists S_a (a=1..m), T_b (b=1..n), p_j (j=1..r), q_i (i=1..s), generic independently variable, distinct within lists. Consider literal rational matrix with rows (b,j) and columns (a,i):
    K[(b,j),(a,i)] = Λ[b,a] M[j,i] (1/(p_j+S_a)+1/(q_i+T_b)).
Claim generic rank min(nr,ms). Here abstract parameters free; §5 justifies actual realization in original geometry. In rank-open assertions can choose large positive values and rational coefficients, since nonzero polynomial/rational minors cannot vanish on a real open set; denominator avoid zeros. 

Transpose interchanges m/n and s/r (also Λ,M transpose, S/T and p/q swaps), same expression. Thus assume r>=s. One-sided subfamily obtained as q_i→∞: K_1=Λ_TS M_JI/(p_J+S_S). Partition r row modes J among s column modes I, sizes h_I=floor(r/s) or ceil(r/s). Set M support of each row J only assigned I, entries1. Matrix separates sectors, per I rank min(m,n h_I) by prescribing each Λ row support on disjoint source groups <=h_I, Cauchy full minors. For each sector this rank-open nonempty in SAME Λ variables, common finite intersection, no independently chosen Λ for all sectors. If m<=n floor(r/s) (full col) or m>=n ceil(r/s) (full row) then sum reaches min(nr,ms). For integer r/s always one base condition holds. Infinite q is only limit: a nonzero minor there stays nonzero for sufficiently large finite positive q by continuity. Therefore base cases hold for actual finite free parameters.

Otherwise strict mixed:
    r=h s+ρ, m=h n+τ, 0<ρ<s, 0<τ<n, h>=1.
We prove induction on m+n+s+r. New dimensions in §4 have sum n+s, strictly decreases. All positive in strict case.

## 2. Centered partition and actual two perturbations in abstract K

Partition row modes J into s groups H_i, assign h modes to s−ρ low i, h+1 to ρ high i. Set M[J,i]=1 if J∈H_i else0. Partition source component indices a into n groups G_b, assign h indices to n−τ small b, h+1 to τ large b. Set Λ[b,a]=1 if a∈G_b else0. For each fixed i sector K splits across b into Cauchy+constant blocks from mode parameter p_J and source parameter S_a, constant θ=1/(q_i+T_b). Every block has rank min(|H_i|,|G_b|): square Cauchy submatrices invertible, and C+θ11^T determinant=det C*(1+θ Σentries C^{-1}1). Sum inverse contraction equals sum x nodes + sum y poles (rational interpolation 1−R(z)=A(z)/P(z), compare 1/z coefficient), positive, hence nonzero. Thus low sectors all full row by b blocks, K dims τ there (one per large b); high sectors all full column, Q dims n−τ (one per small b). Total K residual (s−ρ)τ, Q residual ρ(n−τ); no other deficits. 
 
Perturb Λ first: for each small b=Jgroup and each large b=Igroup add εη_{Jgroup,Igroup} in row b_small, col a0 of large G chosen once per large group. All other entries fixed. At δ0 M unchanged and sectors separate; low full row, high full col ranks unchanged near ε0, analytic actual kernel/cokernel bases by invertible blocks. Next perturb M: for each high i_h choose one row j∈H_i_h; for each low i_l add δ μ_{i_h,i_l} at (j,i_l), retaining base1 at (j,i_h). No other entries changed. This introduces cross terms from low variables only into the chosen high row-mode at all receiver groups. These Λ,M perturbation coordinates are actual free scalar parameters of K not independently hypothesized entries. Want leading projected δ transfer on centered K→Q as ε→0. 

## 3. Exact interpolation identity for one pair of modes

Notation for one low source i_l and high recipient i_h: sets of mode poles P={p_j:j∈H_{i_l}}, Q={p_j:j∈H_{i_h}} sizes h,h+1. Let s0=ΣP, t0=ΣQ, y=p_j chosen high row. For one large receiver group and small receiver group, sets I={S_a:a∈G_large} (h+1 x-values), J={S_a:a∈G_small} (h x-values); A0=ΣI, B0=ΣJ, x=S_{a0} selected large index. A_I(z)=∏(z−x_i), A_J likewise; P_P(z)=∏_{p∈P}(z+p), P_Q likewise. Write R_L=T_large, R_J=T_small, l=q_{i_l}, g=q_{i_h}.
Source constants θ_s=1/(l+R_L), φ_s=1/(l+R_J); target θ_t=1/(g+R_L), φ_t=1/(g+R_J). Actual sector function h_y^c(z)=c+1/(z+y). Use explicit rational formulas from cross-tree proof, but different source/target constants:
- source kernel on I normalized sum1, z_i=P_P(x_i)[1+θ_s(A0+s0−x_i)]/A_I'(x_i). This exactly annihilates h_p^{θ_s} for p∈P, and
    F_y=Σ z_i h_y^{θ_s}(x_i)=−P_P(−y)[1+θ_s(A0+s0+y)]/A_I(−y).
  Proof by rational numerator θ_s A_I(z)+P_P(z)[−θ_s z+1+θ_s(A0+s0)] with leading cancellation, eval at −p, simple residues.
- target relation c_j on Q for J nodes (constant φ_t) normalized sum1 rational
    w(z)=Σ_{j∈Q} c_j h_j^{φ_t}(z)=A_J(z)[1+φ_t(z+B0+t0)]/P_Q(z),
    c_y=A_J(−y)[1+φ_t(B0+t0−y)]/P_Q'(−y).
  Zeros J, constant at infinity φ_t, coefficient1/z1, residues.
- target large block interpolation coefficients d_y at selected unit index x (constant θ_t):
    d_y=P_Q(x)A_I(−y)/(A_I'(x)P_Q'(−y)) * [−1/(x+y)+θ_t/(1+θ_t(A0+t0))].
  Derive Cauchy interpolation rational g0(z)=P_Q(x)A_I(z)/[A_I'(x)(z−x)P_Q(z)] then add c A_I/P_Q to obtain constant θ_t times coefficient1/z. 
- source correction function R_y(z) = h_y^{φ_s}(z) − its interpolation in span h_p^{φ_s} (p∈P) on J:
    R_y(z)= P_P(−y)/[A_J(−y)(1+φ_s(B0+s0))]
           * A_J(z)[1+φ_s(z+B0+s0+y)]/[P_P(z)(z+y)].
  Zeros J, residue1 at −y, constant φ_s times coefficient1/z. 

At ε perturbation row small Λ, true source kernel mode z on I unchanged by perturb because large rows unchanged. Its induced small-group coordinates solve square with RHS −εη z_x h_p^{φ_s}(x); thus low-sector eval in row j of that small group equals εη z_x R_y(x). True target coker relation c on small row group unchanged by ε; induced coefficients on large row group solve square to cancel contribution from the new small-row entry, giving −εη w(x) d_y at chosen mode row. Other perturbed groups superpose. Thus projected δ derivative in this pair, divided by εημ, equals
    −w(x) d_y F_y + c_y z_x R_y(x).
Notice the derivative entries use the LOW sector constants θ_s,φ_s because they are columns of low i, while coker and interpolation use high constants. No assumption they agree. 
Let Fbase=A_J(x) P_P(−y)/(A_I'(x) P_Q'(−y)), nonzero. Substitution gives paired coefficient divided by Fbase exactly
 (1+φ_t(x+B0+t0))(1+θ_s(A0+s0+y))[-1/(x+y)+θ_t/(1+θ_t(A0+t0))]
 + (1+φ_t(B0+t0−y))(1+θ_s(A0+s0−x))(1+φ_s(B0+s0+y+x))
       /[(1+φ_s(B0+s0))(x+y)].
For the actual constants θ_s=1/(l+R_L), φ_s=1/(l+R_J), θ_t=1/(g+R_L), φ_t=1/(g+R_J), clearing denominators and expanding/factoring yields exactly
    (−A0+B0+R_J−R_L+x)(s0−t0−g+l+y)
     *(A0+B0+s0+t0+g+l+R_J+R_L)
     /[(g+R_J)(l+R_L)(A0+t0+g+R_L)(B0+s0+l+R_J)].
This is an algebraic identity (can verify by substitution and common-denominator multiplication; independent symbolic checker identity.py). 
 
## 4. Smaller identical matrix, strict progress, full rank

Define new mode labels
    P'_J=B0+R_J (one per small receiver group),
    Q'_I=A0+R_L (one per large receiver group),
and new cluster labels
    S'_{i_l}=s0+l (one per low mode group),
    T'_{i_h}=t0+g (one per high mode group).
Then last factor identity is exactly
    (P'−Q'+x)(S'−T'+y)/[(g+R_J)(l+R_L)]
      * [1/(P'+S')+1/(Q'+T')].
Fbase itself factorizes into a mode-pair factor A_J(x)/A_I'(x) and sector-pair factor P_P(−y)/P_Q'(−y). All denominators and factors generic nonzero: distinct real positive original labels; P'−Q'+x generic through independent original T labels; S'−T'+y generic through independent original q labels. For each mode pair choose actual η rescaling the mode-only nonzero factors, and each sector pair actual μ rescaling sector-only factors. Row factor 1/(g+R_J) and column factor 1/(l+R_L) invertible diagonal and rank-irrelevant. Thus leading ε coefficient of true projected δ derivative is EXACTLY smaller identical K matrix (up to row/column scales):
    new m'=s−ρ, n'=ρ, s'=τ, r'=n−τ,
with free Λ'=μ-rescaled, M'=η-rescaled, and parameter lists S',T',P',Q'. New sum m'+n'+s'+r'=s+n < m+n+s+r. 

Crucial parameter freedom, not arbitrary new geometry assertion: fix all original S_a and p_j independent positive distinct. The new P',Q' each sum an assigned fixed group of S plus its own independent original T_b, with all groups distinct; the new S',T' each sum an assigned fixed p group plus its own independent original q_i. Therefore by choosing independent original T_b and q_i we can realize any sufficiently large positive new parameter tuple, subject only to open noncoincidence conditions; the affine map to new lists is surjective/dominant. Inductive full-rank minor (polynomial/rational not identically zero) can be attained in this positive open region simultaneously with nonzero prefactors and denominators. η and μ free scalar variables account for rescaled target/source blocks. No assumption that parameter values chosen for different groups independent across the same shared variable. Thus by induction smaller K has rank min((s−ρ)τ,ρ(n−τ)) on a nonempty open. 

At δ0, low full-row/high full-col ranks stay maximal by size for ε near0, explicit analytic bases above. Leading ε coefficient full smaller rank ensures that projected δ derivative has that rank for some sufficiently small nonzero ε. Then ordinary matrix Schur complement (select nonzero maximal centered minor) gives total parent rank at least centered rank plus smaller rank for some sufficiently small nonzero δ; rank upper min(nr,ms) matches. This proves the recursive generic full-rank theorem. Strict Euclidean-like reduction is in DIMENSIONS rather than mere number of examples; terminates. Both-sided form crucial; replacing one term by zero generically has true failures in some strict ratios, not a valid induction. No generic statement from nominal dimensions alone.

## 5. Consume in actual C3 two-aux arbitrary widths

Use physical forest/row groups and genuine B x and A leaf y perturb from earlier cross-tree proof (§1/2 thereof). In strict first rounding a=k v'+s, r=v'−s, m/n small/large forest components. Set both θ_I,φ_J positive (actual B last mark (1,−θ,−θ) etc). Its same-constant interpolation (source/target θ for large group, φ for small) gives first-order paired entry after dividing actual εηλ:
    Fbase Δ
      * (φ−θ+θφ(A0−B0−x))
        (φ+θ+θφ(A0+B0+s0+t0))
       / [ (1+φ(B0+s0))(1+θ(A0+t0)) ],
Fbase=A_J(x) P_S(−y)/(A_I'(x)P_T'(−y)), Δ=t0−y−s0 for original source/target forest column pole sums. This is the same interpolation formula in §3 with θ_s=θ_t=θ, φ_s=φ_t=φ; direct factor by substitution. Let actual free mode parameters p=1/φ+B0, q=1/θ+A0. Then expression factors
    Fbase Δ θφ(q−p−x)
      * [1/(p+s0)+1/(q+t0)].
All extra factors separate mode-pair and sector-pair, generic nonzero. Original source/target label sums s0,t0 from disjoint actual β sets; can prescribe arbitrary generic sufficiently positive sums via choosing actual positive distinct β_j within each group (sum map surjective on positive coordinates), ensure chosen target leaf Δ≠0 (noncoincidence open). α groups fixed positive distinct; choose freely positive large p,q by φ=1/(p−B0),θ=1/(q−A0). Thus full independent parameter space required by abstract theorem genuinely dominates from actual physical choices. Rescale each actual x perturb η mode-pair and actual leaf λ sector-pair by nonzero factors to obtain its desired abstract matrices. Exact same actual within-fiber and tree supports, no imaginary independent matrix entries. Therefore true projected physical transfer gains min(m s,n r) by abstract theorem, from true rank R0; first-round forest reaches raw expected in all strict mixed ratios. Original greedy nonmixed forest covers other ratios; heavy u'=b or v'=a covered as proven. Thus ALL actual (a,b,3) t=w=0 two-aux central mixed window solved. Consume general two-aux C reduction a379...: for C>=2 heavy endpoint formulas exact; central all C reduces to now fully solved C2 and C3; hence for arbitrary a,b>=2,C>=2,t=w=0 true generic conormal
    r0(b−u)_+ if r0=(aC−v)_+<=a;
    s0(a−v)_+ if s0=(bC−u)_+<=b;
    (abC−a u−b v)_+ otherwise.
At both heavy thresholds formulas coincide. This is complete TWO-aux-only marked family, not arbitrary ordinary AOP. C1 matrix formula independent. 
For example genuine stricter recursive perfect family a=b=7h,C3,u=9h,v=12h: k1,v'=5h,s=2h,r=3h,m=3h,n=2h, both second-level one-sided mixed, smaller abstract dims (h,h,h,h) exact by base. Full rank147 h². Fixed h1 actual physical witness optional in verify.py. No numerical scan required for general proof.
