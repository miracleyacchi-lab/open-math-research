# Many actual private buffer graphs: held width c ≥ p−k+1 with no remainder gate

PAPER proof following independently audited CP0760 and LongCoreReserve. Work over C, dimensions are vector dimensions. The mixed all-q term always means actual full affine Segre tangents and actual external B-full fibers across all original physical factors, not aggregate-vector arms. No Lean, no H3 change.

## 1. Theorem and exact inputs
Let k≥3, p=k(h−1)+κ, 1≤κ<k, e=k−κ, and h≥2k²+3. Let the fixed physical C dimension be c=p−(k−1) (i.e. δ=p−c=k−1). Suppose the true local three-factor mixed all-q theorem holds at p on (a0,k,c). Append arbitrary actual physical factors d_j≥2, P=∏d_j, H=Σ(d_j−1), empty list P=1,H=0. Increase a0 to a=a0+u, u≥1, and require A_base=a0kc−p(a0+k+c+H−2)≥0. Then the new physical mixed rank at r=Pp is min(Pakc,rD+kq) for every q≥0, D=a+k+c+H−2.

Combining the earlier independent proofs for c≥p and δ≤k−2, this extends to EVERY held c≥p−k+1 when h≥2k²+3. Old sharper h≥3/c≥p−k+2 and h≥2/c≥p−κ+1 remain valid as separate theorems. No inference for smaller held c, for lower h in the newly added endpoint, or for arbitrary ordinary critical ranks.

Use the proved CP0760 actual word setup and generic pivot facts: each word owns p true marks on A′, receives Hp genuine pure radials from Hamming neighbors, and has Q_A=floor(A_base/k) actual B-fibers there. Its conormal of dim t0=A_base mod k injects via common x′,z into U′⊂B* of dim t0, with any t0 actual B owner probes a pivot. All rank/eval conditions as in CP0760 hold on the same genuine irreducible common parameter product. R is a δ×p matrix whose rows form a basis of the owner C relations, all maximal δ-column minors nonzero. λ,μ are coefficient lifts of common actual z,ζ, with fullspark stack minors at applicable sizes. All projected owner prescriptions must annihilate rows R.

## 2. Actual coefficient/graph operator surjectivity
Partition some own labels into g disjoint buffer groups, each of exactly k labels, with actual B labels a basis (fullspark ensures every group), and g≥2k²+1. For each group G, δ=k−1 and all δ minors of R_G nonzero, so choose a nonzero generator t_G of ker R_G; every coordinate is nonzero. Extend t_G by zero outside G. For any vector of coefficients v on the union of buffers, define two endomorphisms of B* by
    O_λ(v) = λ(v) I − Σ_G λ(t_G) D_G(v_G/t_G),
    O_μ(v) = μ(v) I − Σ_G μ(t_G) D_G(v_G/t_G),
where D_G is the diagonal operator in the dual basis of the actual G B labels, diagonal entries componentwise v_j/t_j. Adding a multiple of t_G in one group changes neither Rv nor either operator, since the scalar shift cancels exactly. Changing t_G scaling also leaves the operators unchanged. Changing a coefficient lift λ by a row linear combination wR changes O_λ(v) by (wRv)I, an invertible triangular change in the target tuple. This observation also applies to μ. Thus the rank condition below is well-defined on actual C relation/lift charts.

Claim: on a nonempty open of the actual own B,C and common eval z,ζ inputs, the literal linear map
    L:v ↦ (Rv, O_λ(v), O_μ(v))
onto ℂ^δ⊕End(B*)⊕End(B*) is surjective. No independent artificial operator is inserted after fixing the owners.

Construct a specialization solely for this nonempty-rank open. In every selected buffer group choose R_G=[I_(k−1) | −1], so t_G=(1,...,1). Use one group with λ_G=μ_G=0 (the R-only group); v_G can supply any R right hand side without changing either op. For k² other groups take λ_G=(0,...,0,1), μ_G=0. A v_G supported on the first coordinate there gives O_λ(v_G) equal to minus the first-coordinate projector in the actual G dual B basis, with O_μ=0. Choose these k² distinct physical graph bases so the first-coordinate projectors span End(B*): for each diagonal use E_ii, for each ordered i≠j use E_ii+E_ij, i.e. rank-one projector with image e_i and linear functional e_i*+e_j*, extend its kernel to a basis to realize it as first-coordinate projector. These k² span all matrices since off-diagonal differences give E_ij. Use k² further groups with λ_G=0 and μ_G=(0,...,0,1), and the same projector choices for O_μ. Their contributions span all target endomorphism pairs independently; the R-only group corrects every remaining R component. Other groups may be unused. Thus L is visibly onto at this specialization.

This is an actual physical realization of its input matrices. With the chosen R extending over any remaining owner labels, its full row rank is secured by any buffer. Realize actual C as ℂ^p/rowspan R and take literal images of the coordinate owner labels (each nonzero since several buffers each have full row rank). The classes of λ,μ are independent because each evaluates nonzero on one buffer t_G annihilated by R while the other does not. Identify those independent classes with the fixed common actual z,ζ by a linear isomorphism to the common physical C, possible independently per word. All B labels in any graph basis used are genuine. This specialization need not satisfy unrelated fullspark/base rank tests; it witnesses a nonzero rational maximal minor on the stacked graph chart. For any fixed designation of buffer groups the same construction gives a nonempty open of surjectivity on the whole original physical parameter space. Finite intersections over all required group choices and words, with all actual pivot/base/eval/fullspark opens, are nonempty because that parameter product is irreducible. Consequently for the generic actual tuple finally chosen we may solve arbitrary R and operator RHSs on each privately selected buffer list while the physical owners and common eval remain fixed. All subsequent solutions are finite complex coefficients.

## 3. How these operators encode exact physical evaluations
Use one quotient coordinate e_G per buffer group and either one or two live quotient coordinates. With one live coordinate put actual own projected images t_j e_G+s_j e_1 on each buffer j∈G. Outside buffers t is zero; prescribe any needed s there. A conormal column M_G is uniquely determined by
    M_G = −D_G(s_G/t_G) M_1
because G is a true B basis and all t_j≠0. Thus evaluatation of the whole conormal on true z is O_λ(s) M_1 and on ζ is O_μ(s) M_1. In these formulas s is now the full p-coefficient row, and the diagonal sum involves only buffers. By §2 we can extend ANY prescribed s outside the buffers to have Rs=0 and any assigned endomorphisms O_λ(s), O_μ(s), since the contribution outside the buffers is simply a fixed RHS. The t_G rows themselves satisfy R t_G=0, so the prescription descends to a literal linear F on physical C.

With two live coordinates use t_j e_G−a_j e_0+s_j e_1, and extend any prescribed a,s outside buffers independently using §2 to secure
    R a=R s=0;
    O_λ(a)=−I, O_λ(s)=0;
    O_μ(a)=0,  O_μ(s)=I.
After actual graph column elimination,
    M_G = D_G(a_G/t_G) M_0 − D_G(s_G/t_G) M_1.
The true physical evaluations on z,ζ are then precisely M_0,M_1 for EVERY conormal satisfying the owner conditions, even though F(z),F(ζ) need not be the coordinate vectors. This is exact operator equality, not approximate. Outside-buffer owner equations are still the literal ones given by their prescribed projected images.

The resulting F is onto in both variants. Indeed any scalar linear relation on its projected images, if one existed, multiplied by a fixed nonzero β∈B*, would give a tuple of conormal columns satisfying all owner B-arm equations and evaluating zero on z and ζ (the scalar functional kills F of every own C owner which spans C). In the one-live variant below O_λ(s)=I or O_μ(s)=I, forcing its live scalar coefficient zero; in the two-live variant both common evals are exactly the respective live columns, forcing both coefficients zero. Then each buffer group's owner images and t_j≠0 force its remaining scalar coefficient zero. Thus no nonzero scalar relation exists, proving surjectivity. A basis of ker F is consequently a literal physical set of additional B-fibers on the selected A-reserve axis. No independent C labels beyond c are presumed.

## 4. Application to the three private reserve constructions
Keep Q_A,t0 as in §1, f=floor((t0+ue)/k), t=(t0+ue) mod k, Q=Q_A+u(c−h)+f. For each ordinary reserve axis take h−1 disjoint graph buffers of k labels, with κ extras I chosen as the canonical complement of the desired e-plane E in B*. Set s=1 outside buffers (these κ labels); apply §3 one-live construction with O_λ(s)=I for eval at z or O_μ(s)=I for eval at ζ. (Set the other operator 0, though not needed.) There are h quotient coordinates, c−h actual kernels, and the remaining conormal maps isomorphically by the chosen eval to E, since extras impose precisely M_1 vanishing on their κ actual basis labels. h−1≥2k²+1. This supplies every exact ordinary coordinate plane. Apply CP0760's interior pivot-incidence proof unchanged for t0=0 or t=0 or 1≤f≤u−1, giving exact t-coordinate plane with common eval and the original Q count.

Extreme f=0 and t0,t>0: choose S size t=t0+ue partitioned as actual pivot J of t0 and u disjoint e-planes E_i; use ordinary axes i≥2 at ζ. Special axis has h−1 buffer groups and κ extras chosen as E_1 complement canonical owners. Use the two-live construction, hence h+1 quotient coordinates and c−h−1 kernels (nonnegative since c=k(h−2)+κ+1 and h large). Prescribe outside-buffer s=1 and a=1 on J and 0 on other extras. Then the only non-buffer equations are M_1=D M_0+w_1, D=diag(1_J), w_1∈E_1. The buffer owner constraints determine their own columns and impose nothing more on M_0,M_1. Since actual z eval is exactly M_0 and ζ eval M_1, the single common mixed fiber at (x′+e_1^A,z) sets M_0=−w (w∈U′), and the final physical (Σ e_i^A,ζ) eval yields −D w+Σ w_i, isomorphically onto coordinate S by the true pivot and disjoint E_i. Exactly one special kernel replaced by one mixed row; same Q.

Extreme f=u with t>0: take S size t and disjoint κ sets K_i whose union with S is true pivot J size t0; ordinary axes i≥2 at z force vanishing on K_i. Special axis has h−2 graph buffers of k labels (still ≥2k²+1), the canonical k main graph labels, and κ other extras. Use two live coordinates, total quotient h and c−h kernels. On the canonical main labels prescribe s=1 and a=1 on S∪K_1, 0 otherwise; on the κ extras prescribe s=1,a=0. There is no t outside buffers. Then the actual non-buffer equations are M_1=D M_0 (D=diag(1_{S∪K_1})), and M_1 annihilates the κ extra B labels; these tests are independent on K_1 by actual fullspark. Buffer equations determine their own columns. The u actual mixed fibers (x′+e_i^A,z) set each z output −w for w∈U′, ordinary K_i constraints and special κ tests cut the pivot J independently, leaving t. Final common physical (e_1^A,ζ) eval is exactly M_1 and its t-plane is supported on S∪K_1 annihilating the κ extras, independent of base U′. Counts Q_A+u(c−h)+u. As in CP0760, this plane has a coordinate-S specialization by aligning extra B labels to K_1, solely as a nonempty weighted rank open; it need not satisfy buffer surjectivity or base rank at that specialization. Those nonempty actual opens were separately proved and intersect on the same actual parameter product prior to solving buffer coefficients.

In all branches true baseline residual Pt and per-word Q, verified by those exact counts and the equation
    akc−pD = A_base+u(kc−p)=kQ+t.
For q′≥0 further external fibers, use the CP0760 §4 actual coordinate-plane weighted rank, balancing S over words, specializing canonical actual B bases and the fu extra B labels to coordinates only to witness the rank-open; true pure extra-factor weights on word subsets give min(q′,n_b), their sum min(kq′,Pt). Intersect with §2 buffer surjectivity, actual pivot and base-rank opens and all other owner/eval opens first, then choose private coefficient solutions. All new external fibers have common actual A/C eval and genuine pure original extra-factor labels. This is exactly the desired weighted rank on the true normal planes, neither arbitrary abstract normal-plane substitution nor numerical witness. For smaller q than baseline delete independent B-fibers from the baseline. The theorem follows.

The same two-step composition as CP0760 now works for any initial a0,c0≥p−k+1 with h≥2k²+3 and true seed and nonnegative A_base: first apply one-axis result with H=0, then apply the swapped result with actual H if both axes grow; updated room grows by u(kc0−p)>0. Single-axis growth uses one step. No zero-growth new theorem.

## 5. Explicit actual seed and variable-minimum dimensions
To eliminate any unknown abstract local seed in a concrete infinite family, use CP0621 (0797ae54e08496559cedff56c444448fc71ec92d), G1/G2 with the two outer axes swapped. Take any k≥3, 1≤κ<k, m=h−1≥2k²+2, p=mk+κ, c=p−(k−1). Then m≥κ+2, so
    c−m−κk = (m−κ)(k−1)−(k−1)>0.
Also E=(c−1)(k−1)−(p−1)>0: c−1=(m−1)k+κ; E=k[(m−1)(k−1)−m]+κ(k−2)+1>0 since m≥2,k≥3. This verifies G1, and G2 follows for
    a0≥W:=p+ceil(k(2p+ceil(p(2k−3)/κ))/(k−κ)).
Thus the actual local mixed all-q input is unconditional whenever a0≥W. For any finite list of actual d_j, take A0=max(W,ceil(p(k+c+H−2)/(kc−p))). Every a≥A0+1 satisfies the theorem: arbitrarily varying min k, factor count, p, and independently chosen extra dimensions. This endpoint exceeds both prior held-width theorems, including κ=1. Only rank r=Pp is an ordinary-rank claim.

As a separate exact all-ordinary-ranks family, the same CP0621 seed at a=np≥W, H=(kc−p)n−k−c+2 yields perfect word composition (CP0722): each word exact p independent core tangents plus Hp genuine simple neighbors fills, so ideal perfect r=Pp. Entire ordinary-rank range follows by dropping or appending tangent blocks. Arbitrarily high minimum and factor count follow by taking n large and the last d_j to complete H with all extra dims large. This perfect claim is not a nonperfect adjacent-rank proof.

Remaining: c<p−k+1, lower h at that newly added width, arbitrary nonperfect adjacent ordinary ranks and full AOP. No Lean or H3.

## Independent finite operator-rank sanity replay
The square target columns used by the explicit specialization above have the claimed ranks; this checks the linear arithmetic, not the full Segre proof. Python 3 exit 0. Script SHA 15a17167ee1ed91451bbba47aca07f68521ae3d0229e47042d484e4a04da1c0c.

```python
#!/usr/bin/env python3
"""Replay the explicit many-buffer coefficient/operator witness, mod 1009."""
P=1009
def rank(cols):
    a=list(map(list,zip(*cols))); i=0
    for j in range(len(a[0])):
        q=next((r for r in range(i,len(a)) if a[r][j]),None)
        if q is None:
            continue
        a[i],a[q]=a[q],a[i]
        d=pow(a[i][j],-1,P)
        a[i]=[x*d%P for x in a[i]]
        for r in range(i+1,len(a)):
            t=a[r][j]
            if t:a[r]=[(x-t*y)%P for x,y in zip(a[r],a[i])]
        i+=1
        if i==len(a):break
    return i
for k in range(3,11):
    delta=k-1
    n=delta+2*k*k
    cols=[]
    for i in range(delta):
        col=[0]*n; col[i]=1; cols.append(col)
    for mode in range(2):
        for i in range(k):
            for j in range(k):
                col=[0]*n
                col[0]=1 # R e_1
                off=delta+mode*k*k
                col[off+i*k+i]=P-1 # negative E_ii
                if i!=j:col[off+i*k+j]=P-1 # negative E_ij
                cols.append(col)
    assert len(cols)==n and rank(cols)==n
    print("k",k,"target dimension",n,"rank",n,"PASS")
```

```
15a17167ee1ed91451bbba47aca07f68521ae3d0229e47042d484e4a04da1c0c  -
k 3 target dimension 20 rank 20 PASS
k 4 target dimension 35 rank 35 PASS
k 5 target dimension 54 rank 54 PASS
k 6 target dimension 77 rank 77 PASS
k 7 target dimension 104 rank 104 PASS
k 8 target dimension 135 rank 135 PASS
k 9 target dimension 170 rank 170 PASS
k 10 target dimension 209 rank 209 PASS
```
