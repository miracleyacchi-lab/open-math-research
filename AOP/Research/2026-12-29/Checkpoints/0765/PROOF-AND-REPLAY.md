# Long-core physical reserve to c ≥ p−k+2 via an extra actual graph buffer

PAPER extension of CP0760 overcomplete physical reserve. No Lean; no change to H3. Let every notion of true mixed all-q mean the rank of actual affine Segre tangents and true full B-fibers, i.e. min(N,rD+kq) at every q ≥ 0. Pin CP0760's previous proof (the audited complete overcomplete held-width theorem): Sections 1–4 on physical Hamming words, actual pivots, the relation matrix R, common physical eval z,ζ, Gale fullspark solves, three-column graph, and weighted-coordinate/hyperplane selection. New input: CP0621 (0797ae54e08496559cedff56c444448fc71ec92d), as cited below. This extension is not a claim of all-ranks except in the explicit perfect family.

## Exact theorem
Let k≥3, p=k(h−1)+κ with h≥3 and 1≤κ≤k−1, e=k−κ. Suppose the actual three-factor mixed theorem holds at p for seed (a0,k,c) for every q. Allow c=p−δ with 1≤δ≤k−2, now NOT requiring δ≤κ−1. Append an arbitrary finite list of actual factors d_j≥2, P=∏d_j, H=Σ(d_j−1), empty list P=1,H=0. Let A grow to a=a0+u, integer u≥1, with
    A_base=a0kc−p(a0+k+c+H−2)≥0.
Then the actual arbitrary-order mixed all-q at r=Pp holds. Together with CP0750 for c≥p, this gives every c≥p−k+2 at h≥3. The earlier CP0760 for h≥2,c≥p−κ+1 stays unchanged. No assertion when δ≥k−1, or h=2 outside old scope.

Keep Q_A=floor(A_base/k), t0=A_base mod k, f=floor((t0+ue)/k), t=(t0+ue) mod k and Q=Q_A+u(c−h)+f. Actual word setup is exactly CP0760 §1, requiring only the genuine 3-factor seed: owners lie in A′ in each physical extra-factor word, plus Q_A actual private fibers and Hp actual neighbor radial points, yielding t0-conormal and common eval U′⊂B* of dim t0, injective with every size-t0 subset of true own B probes a pivot. On generic own C data Z take δ-row Gale matrix R spanning ker Z; λ,μ are coefficient lifts of shared actual z,ζ. All [R], [R;λ], [R;μ], [R;λ;μ] maximal minors are nonzero (CP0760's actual open argument). Thus any δ+1 columns suffice for relation plus one evaluation, any δ+2 for relation plus both evaluations, and at least δ+2/δ+3 columns are enough for an all-nonzero homogeneous kernel vector for the first/second evaluation stack respectively. Initial generic physical parameter product and all open intersections are exactly as in CP0760.

## 1. Ordinary reserve: replace the deficient κ-owner coordinate group by an actual graph
The original coordinate-last-group proof would fail when κ≤δ. Instead, for any desired e-plane E coordinate in the canonical actual B* basis, choose κ actual complement labels I from that basis. Use h−2 earlier groups of k other owners, each with full B basis and all-nonzero R-kernel scale vector on its group (k>δ), mapping to a separate earlier coordinate; their conormal columns are zero. There remain one graph G of k other true owners and the κ chosen extras I. In the last two columns of C→C^h, prescribe images t_j e_*+s_j e_1. Set t=0,s=1 on I; on G choose t all nonzero with R_G t_G=0 and λ_G t_G=0, possible since k≥δ+2. Solve s_G to give R s=0 and λs=1 on G∪I after the prescribed extras, since [R_G;λ_G] is onto. If the desired evaluation is at ζ, replace λ throughout by μ. The rows annihilate the actual C relations, so descend. The actual output contains the earlier dead coordinate vectors plus e_1 modulo them by eval at z/ζ, and e_* by any graph image with t_j≠0. Hence F is onto. Use c−h physical B-fibers on a basis of its kernel. The k graph B equations uniquely determine M_* from unrestricted M_1, because the graph B basis is actual and all t_j≠0. Extras impose exactly M_1∈E, and the selected eval at z/ζ is precisely M_1 (earlier coefficients do not matter). Thus this genuinely realizes ANY specified coordinate e-plane on each physical reserve axis independently, despite κ≤δ. No artificial independent owner C is used.

With this new ordinary reserve, CP0760 §2's full interior proof applies unchanged: for t0=0 or t=0 or 1≤f≤u−1, choose actual pivot J and target S, allocate coordinate occurrences n_b=f+1_S−1_J in [0,u] cyclically, and impose the f shared full-spark A-coefficient rows with actual z evaluation. Its final common A/C eval image is exactly coordinate S by the CP0760 graph-pivot elimination. Counts unchanged.

## 2. Extreme f=0
For t0>0 and f=0 we have t=t0+ue<k and t0<κ. If δ≤k−3, the three-column graph construction CP0760 §3 is literally unchanged, now with our §1 ordinary axes. In that construction extras are the κ complement labels to E_1 and their s=1,a=1 on J and 0 elsewhere, t=0. This did not use δ≤κ−1: all relations and both eval values are solved on the k graph labels alone using an all-nonzero vector in ker[R;λ;μ]_G, available k≥δ+3. Earlier full groups need only k>δ, valid here. Thus f0 is entirely handled for δ≤k−3.

For δ=k−2 use CP0760 §3b with a larger retained free plane: h−2 dead full groups, k+1 true graph labels G, and κ−1 extras I. Counts h−2 times k plus k+1 plus κ−1 give p exactly. All t_j on G nonzero span ker[R_G;λ_G;μ_G], all ν_j nonzero span the one actual B relation. On I prescribe t_i=0,s_i≠0,a_i=s_i d_i; on G solve R s=R a=0, λs=0, μs=1, λa=−1, μa=0 over G∪I. The three-column images t_j e_*−a_j e_0+s_j e_1 descend and give an onto map as in CP0760, and c−h−1 kernels are legal (c≥k(h−2)+κ+2). For each nonzero t_G, T:ℂ^k→B is the induced isomorphism of the map v↦Σ_G(ν_j/t_j)v_j b_j through [R_G;λ_G;μ_G]. Define u_z=T(e_λ), u_ζ=T(e_μ), g_i=T((R_i,λ_i,μ_i)). Exact equations after eliminating M_*:
    M_1(b_i)=d_i M_0(b_i)  (i∈I);
    M_1(c_s)=M_0(c_a);
    c_s=u_ζ−Σ_I s_i g_i, c_a=−u_z−Σ_I s_i d_i g_i.
If c_s outside span(I), this imposes κ independent M_1 tests for each arbitrary M_0. Special normal dimension k+e. The one actual mixed row (x′+e_1^A,z) sets M_0=−w for w∈U′; ordinary axes i≥2 evaluate at ζ. Final common physical (Σ e_i^A,ζ) gives M_1+Σ_{i≥2}w_i. Counts are Q_A+u(c−h) after one fewer special kernel and one added mixed row.

### 2a. t0≤κ−2
Partition S of size t as J of size t0 and disjoint coordinate e-planes E_1,...,E_u. Take j0 outside S and I all κ canonical complement labels of E_1 except j0. Thus J⊂I and an i*∈I\J exists. Set d_i=1 on J, zero otherwise. Take s_i*=1/ε and all other s_i fixed nonzero. Then εc_s→−g_i*, εc_a→0. On the open where g_i* outside span(I), the scaled graph compatibility remains independent at ε=0. The limiting special output is exactly ann(span({b_i:i∈I\J}∪{g_i*})), dimension e+t0 by the true pivot on J. Its contribution plus other reserve E_i has dimension t at a coordinate specialization and hence generically. CP0760's same weighted open argument: for rank nonemptiness only, align canonical B bases and duplicate the stacked Gale column i* to equal the graph column j0, giving g_i* proportional to b_j0. Then the limiting output specializes to coordinate S. This is a legitimate nonempty rank open because the stacked graph chart remains full row rank with nonzero kernel coordinates, and g_i* independence holds there. As in CP0760 §3b, realizations use ℂ^p/rowspan R with the independent classes λ,μ identified to COMMON physical z,ζ, separately per word. Other fullspark and base rank conditions are NOT imposed at this specialization; intersect the weighted rank open with them before choosing private scales. A solution basis of scaled graph equations regular at ε=0 yields the same nonzero rank minor at a finite ε≠0. The limiting scale is not a witness. This argument works for any q′ above baseline.

### 2b. t0=κ−1 (necessarily κ≥2)
Then u=1 and t=k−1, since t0+ue<k=κ+e implies (u−1)e<1. Take I=J, ANY κ−1 genuine owner indices, and all d_i≠0. Let E=span{b_i:i∈I} and Π:B→E project along ann(U′), by the actual pivot. Write K=diag(d_i^{-1}) in the I basis. As in CP0760 §3b the actual attainable hyperplane normal at the final eval is
    n(s,d)=u_ζ+KΠu_z+Σ_I s_i(d_i KΠg_i−g_i)
whenever c_s mod E≠0. For every fixed possible I, and all words simultaneously, ζ can be chosen on a nonempty open with all coordinates of Πu_z nonzero and u_ζ outside E. Indeed CP0760's pole proof works literally for each actual pivot-dual w_i: fix good owners and z, V=ker R_G has dim3, ker λ|V dim2 with pairwise independent coordinate restrictions. Pick j∈G with w_i(b_j)≠0 and v∈V with λv=1,v_j≠0. Move t_G toward a vector having only coordinate j zero, select μ annihilating v,t_G, and evaluate u_z=Σ_G ν_l v_l b_l/t_l by w_i. A nonzero pole proves w_i(u_z) not identically zero. The resulting μ lifts actual ζ. Also u_ζ nonzero and independent of extra B labels, so u_ζ∉E generically (dim E=κ−1<k). These are finite nonempty open intersections on the genuine joint actual parameter space.

Now with fixed generic actual data, letting s→0 gives attainable limits u_ζ+KΠu_z. Independent nonzero d_i^{-1} variation and the nonzero pivot coefficients show these limits span E (and u_ζ). Thus the actual family for this I spans at least E; finite nonzero s are used. There is no need to prove a single fixed I supplies every B direction. Vary I over all κ−1 subsets of actual own B labels. The initial actual pivot property and graph opens hold for every such choice; each resulting E is contained in the span of the total attainable normal family. Their union spans B because κ−1≥1 and the actual owners span B. Quotient/scale selections are private per word, with all actual owners fixed. Apply CP0760's Gale weighted-hyperplane selection: for fullspark true q′×P pure-weight matrix α and ker basis Γ, dual kernel dimension is P−rank[Γ_v⊗n_v], whose desired maximal minor is multilinear with one normal column per word. Each word's attainable normals span B, hence some actual selection makes that rank min(P,k(P−q′)); weighted rank is min(kq′,P(k−1)). For q′≥P use coordinate pure word weights; q′=0 requires no addition. This proves the whole f0 branch independently of δ≤κ−1. If κ=1 no t0>0 f0 is possible.

## 3. Extreme f=u
Here t=t0−uκ>0. Use target S of size t and disjoint K_i of size κ with J=S∪⋃ K_i of size t0, true pivot. Ordinary axes i≥2 by §1 evaluate at z in planes vanishing on K_i. For special axis need a supported-eval relation M_1=D M_0 with D supported on S∪K_1 and κ further independent M_1 equations. These claims are constructed below, and not inferred from insufficient old C-width scales.

### 3a. δ≤k−3: two actual graph groups
Because h≥3, reserve h−3 full dead groups, leaving 2k+κ owners. Use k canonical first-basis main graph labels, κ other extras, and k remaining buffer graph labels. Project into h coordinates, last three e_*,e_0,e_1; images t_j e_*−a_j e_0+s_j e_1. On the main graph and extras prescribe t_j=0,s_j=1; a_j=1 only on S∪K_1 of main canonical labels and 0 on the others and the extras. On the k buffer labels choose all-nonzero t in ker[R;λ;μ]_buffer, possible k≥δ+3. Solve a,s there to compensate the prescribed right hand sides on the other labels, giving R s=R a=0, λs=0, μs=1, λa=−1, μa=0 on the entire live list. This is exactly an onto stacked solve using actual relation rows. Earlier groups kill their own columns; common physical z/ζ give e_0/e_1, while a buffer image with t_j≠0 gives e_*. The literal F is onto and uses c−h kernel labels. The buffer B basis equations uniquely determine M_* in terms of M0,M1. The actual main graph forces M_1=D M_0, D=diag(1_{S∪K_1}); extras force M_1(b_extra)=0, whose κ equations restrict invertibly to K_1 by actual B fullspark. It is precisely CP0760's fu local system, but now s/a needed no small-group relation solves. Ordinary u mixed labels at (x′+e_i^A,z) give M0^i=−w. Ordinary K_i and special tests are independent on J, and final (e_1^A,ζ) outputs a t-plane supported on S∪K_1 killing κ extras, independent of U′. For a weighted-rank specialization align the κ extras to K_1 canonical basis. All generic opens may then intersect as before. Count Q unchanged.

### 3b. δ=k−2: buffered Gale redundancy with actual finite scale
Use h−3 earlier full groups, k main canonical graph labels, κ−1 extras and k+1 buffer graph labels G, exact counts. The latter has full-rank stacked [R_G;λ_G;μ_G] of k rows, all-nonzero kernel t_G and one fullspark B relation ν. Set t=0 on EVERY main and extra label, t_G as stated. Prescribe s_i≠0 on main and extras, with a_i=s_i d_i, d_i=1 on S∪K_1 of main and 0 elsewhere including extras. Solve s,a on G via the stacked map to ensure the same actual relation and eval conditions as above. Projection to h is onto by the same columns, c−h kernels. Define T, u_z,u_ζ,g_i exactly as §2, now the summation list I′ for c_s,c_a contains the entire main list and κ−1 extras. Buffer redundancy gives M_1(c_s)=M_0(c_a), where
    c_s=u_ζ−Σ_{I′}s_i g_i, c_a=−u_z−Σ_{I′}s_i d_i g_i.
Main still forces M_1=D M_0 exactly and κ−1 extras impose M_1(b_extra)=0. Choose any j0 among canonical main labels outside S∪K_1, existing since t+κ≤t0<k. Take s_j0=1/ε, all other s fixed nonzero; a_j0=0. Then εc_s→−g_j0 and εc_a→0. At ε=0 the scaled buffer compatibility becomes M_1(g_j0)=0; these κ probes (κ−1 extras and g_j0) restrict independently to K_1 on a nonempty open. To witness the latter simultaneously with the weighted-coordinate-rank openness, align extra B labels with κ−1 coordinate directions in K_1, choose a buffer actual B label as the missing K_1 coordinate, and duplicate the stacked Gale column j0 to equal that buffer column (not the same index). Then g_j0 is proportional to the missing K_1 basis vector. This retains the full-rank buffer chart, all nonzero kernel t_j, and the designed independent κ tests on K_1; full B spark for the rest may fail at this rank-open specialization, which is allowed since we next intersect the nonempty opens. Actual C realization is via the common physical z,ζ classes as in §2a. Hence at the limiting scaled equations, the special M0 permissible space has dimension e, and together with the ordinary axes and u actual mixed labels, the equations on pivot J are independent, leaving t residual dimensions. The limiting final M_1 plane is exactly the t-plane supported on S∪K_1 and annihilating those κ probes, independent of U′; it specializes to coordinate S. A solution basis regular in ε at 0 exists by pivot invertibility of the limiting finite linear systems, so these exact rank minors (including the baseline rank and the desired weighted output rank for q′ further actual fibers) persist for finite nonzero ε. In particular no zero or infinite scale is a rank witness, and the dependence on U′ in the finite-ε right-hand side is retained. This proves fu for δ=k−2, including κ=1 (zero other extras, one independent g_j0 test).

## 4. Cross-word conclusion and unchanged arithmetic
All previous coordinate S planes and special annihilator planes admit the actual weighted-rank open specialize-and-intersect argument of CP0760 §4. The new scaled degenerations have been shown to retain rank for an actual finite scaling after choosing the common good physical tuple. When q′ further labels are needed, balance the desired S across words by cyclic allocation; align coordinate bases solely for the nonempty rank-open witness. Then true q′ extra-factor pure weights give min(q′,n_b) on the n_b word subset for each coordinate, all simultaneously, hence sum min(kq′,Pt). Hyperplane corner handled separately by true Gale multilinearity in §2b. In all cases baseline rank equals ambient−Pt, since Q=Q_A+u(c−h)+f and
    akc−p(a+k+c+H−2)=A_base+u(kc−p)=kQ+t.
In f0 one mixed replaces one special kernel, and in fu u actual mixed rows impose uκ net base pivots (before mixing t0+ue, after t0−uκ), as exact proved. Smaller q follow by deleting from the independent baseline. Thus actual mixed all-q holds at r=Pp.

Two-axis composition: if a0,c0≥p−k+2, h≥3 and original true mixed seed, same nonnegative original room, grow both A,C by arbitrary u,v≥0 with u+v>0 by first applying the theorem with H=0 in one physical direction, then with actual H in the other (swapping A,C). As in CP0760 updated room increases by u(kc0−p)>0 and held gates persist. Only if both grow are two steps needed; one step if one grows. This does not assert mixed all-q at zero increase.

## 5. Unconditional variable-k, p, c family
Take ANY k≥3, 1≤κ≤k−1, 1≤δ≤k−2, m=h−1≥κ+1, p=mk+κ, c=p−δ. Swapping the outer axes in CP0621 gives a genuine true all-q local seed for any
    a≥W:=p+ceil(k(2p+ceil(p(2k−3)/κ))/(k−κ)).
Its G1 conditions: m≥κ; c−m−κk=(m−κ)(k−1)−δ>0; and E=(c−1)(k−1)−(p−1)>0. Indeed c−1≥(m−1)k+2, so E≥k[(m−1)(k−1)−m]+2k−κ−1>0 because m≥2,k≥3. Its G2 is exactly forced by W. Hence given ANY finite list of actual extra dims d_j≥2 with H as above choose
    A0=max(W,ceil(p(k+c+H−2)/(kc−p))).
Every a≥A0+1 has true mixed all-q at r=Pp by this new theorem, with no unproved abstract seed. Both k and p may vary, in particular all dimensions may grow simultaneously. To see the genuinely expanded interval, choose κ=1 and δ=k−2 with any m≥2; CP0760 had no held-c<p theorem at this κ. This gives exact mixed all-q even at c=p−k+2 under these explicit gates. No arbitrary ordinary rank inference.

Distinct all-ordinary-ranks perfect family (the physical word method itself is CP0722): with the same swapped CP0621 actual local seed, take a=np≥W and H=(kc−p)n−k−c+2 exactly. Then akc=p(a+k+c+H−2), so p independent own core tangents per word plus Hp actual neighbor radials fill that word exactly, all good opens simultaneous. It is true perfect at Pp, and dropping/adding full tangent blocks gives every ordinary rank. There exist any chosen positive number of extra factors with arbitrarily large dims meeting H by choosing n large and completing the sum with the last factor. This exact perfect family does not remove nonperfect adjacent obligations.

## Replayable arithmetic sanity audit (not Lean)
The following arithmetic audit was executed with Python 3, exit 0, no file writes required.

```python
for k in range(3,30):
  for kap in range(1,k):
    for delta in range(1,k-1):
      for m in range(kap+1,kap+7):
        p=m*k+kap;c=p-delta
        assert c-m>kap*k
        E=(c-1)*(k-1)-(p-1)
        assert E>0
        n=2*p+(p*(2*k-3)+kap-1)//kap
        w=p+(k*n+(k-kap)-1)//(k-kap)
        assert (w-p)*(k-kap)>=k*n
        for u in range(1,21):
          for t0 in range(k):
            f,t=divmod(t0+u*(k-kap),k)
            if t0==0 or t==0 or 1<=f<=u-1:
              continue
            if f==0:
                assert t0<kap
                if t0==kap-1:
                    assert u==1 and t==k-1
                else:
                    assert (kap-1)-t0>=1 and t<k
            else:
                assert f==u and t0==t+u*kap and t+kap<k
print("Arithmetic gates: k=3..29, all kap/delta, six m, u=1..20, every t0 PASS.")
```

Output: Arithmetic gates: k=3..29, all kap/delta, six m, u=1..20, every t0 PASS.

Remaining: δ≥k−1, h=2 beyond the old interval, unknown local seeds outside CP0621 and other exact sources, and arbitrary nonperfect ordinary adjacent critical ranks. All new geometry uses actual physical factor labels. No global AOP or formal Lean conclusion.
