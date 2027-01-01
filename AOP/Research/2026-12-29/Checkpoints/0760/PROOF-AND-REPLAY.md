# Actual overcomplete held-axis reserves; two-axis composition and arbitrary-minimum-dimension perfect families

PAPER, no Lean. Work over C; dimensions are vector dimensions. A full mark is one actual affine Segre tangent. A B-fiber fixes actual pure factors in every other original physical factor and varies B over its whole k-dimensional space. True mixed all-q at p means generic dimension min(N,pD+kq) for p full marks and q such B-fibers, for every integer q≥0. Here D=1+sum(d_i−1).

Sources: [Abo–Ottaviani–Peterson](https://arxiv.org/abs/math/0607191), §2 (Terracini and physical partial tangents), §3 (splitting), Theorem 4.4 (unbalanced regime is not a global expected-rank assertion); CP0731 bdda72d196f5b0766e423ad10f5b38632d9e55f3, §§2–5; CP0750 4eea452d770d5cd52fc29847ee5d939fe6123307; local seed CP0621 0797ae54e08496559cedff56c444448fc71ec92d, gates G1/G2. Checkpoints are pinned internal PAPER inputs, not Lean or claims of publication priority.

## Theorem 1
Let k≥3, p=k(h−1)+κ, h≥2, 1≤κ<k, e=k−κ. Suppose the actual three-factor seed (a0,k,c) has true mixed all-q at p. Let c=p−δ with 1≤δ≤κ−1 (the already known c≥p part is CP0750). Append an arbitrary finite list of genuine physical factors of dims d_j≥2, P=∏d_j, H=Σ(d_j−1) (empty list P=1,H=0); grow A to a0+u with u≥1. Require A_base=a0kc−p(a0+k+c+H−2)≥0. Define Q_A=⌊A_base/k⌋, t0=A_base mod k, f=⌊(t0+ue)/k⌋, t=(t0+ue) mod k, Q=Q_A+u(c−h)+f. Then the enlarged format at r=Pp has true mixed all-q, with no u/remainder gate. Together with CP0750 the held width can be any c≥p−κ+1, with a genuine seed and nonnegative room. For k=2 the existing c≥p part applies since κ=1. No claim for δ≥κ, arbitrary initial p, or ordinary all-ranks outside §5.

## 1. Actual generic data and Gale scale lemma
Coordinate words in the extra factors give P direct summands. In each word put p actual owners with A label in A′ of dim a0, and Q_A external B-fibers there. Every word receives Hp actual pure three-factor tensors from true extra-factor derivative arms of neighboring words. For a fixed word these are independent generic labels, independent of its own labels. The seed rank and the fact that pure tensors span the ambient give exact A′ conormal W′ of dim t0; each pure addition raises rank until full since a proper current span cannot contain every pure tensor. One additional independent physical B-fiber with common A=x′, C=z makes the rank full at that word (k>t0, same Hp pure labels). Thus evaluation W′→B* at x′,z is injective with image U′ of dim t0. These nonempty opens meet over all words on one irreducible actual parameter product. Own B vectors are full spark up to k. U′ restricts isomorphically to probes on any given t0 of the actual B owners: at least one subset works since owners span B; permutations of full owner tuples preserve word and neighbor spans and send it to any specified subset. All ranks meet on a finite intersection of nonempty opens. First k own vectors give the actual canonical B basis, and U′ is an exact linear graph over any size-t0 pivot J in those coordinates.

Fix a word. Let Z:C^p→C have columns z_j, the actual C owners. Generic Z has every c columns independent. Let R be a δ×p matrix with rows a basis of ker Z in coordinate form. All δ-column minors are nonzero: a singular coordinate restriction on ker Z would give a relation on the complementary c owners. For shared physical z,ζ choose coefficient rows λ,μ (Zλ^T=z, Zμ^T=ζ). Maximal minors of [R;λ], [R;μ] and [R;λ;μ] are nonzero on nonempty opens when z,ζ vary: for each selected column set R has full row rank, the lifts vary freely modulo its rows, and changing lift does not affect the determinant. The finite-word simultaneous opens intersect the true rank opens. No C owners are made independent beyond c.

For a subset L with |L|≥δ+1 one can solve R_L s=0, λ_L s=1 with every s coordinate nonzero; likewise with μ. For |L|≥δ+2 one can solve R_L a=0, (λ_L a,μ_L a)=(-1,0), or R_L s=0, (λ_L s,μ_L s)=(0,1), all coordinates nonzero. On any δ+1/δ+2 chosen columns this is an invertible square system and the Cramer numerators are nonzero minors of R, [R;λ], or [R;μ]. Extend those square solutions by zero; every coordinate belongs to some square and hence the affine solution space is not contained in any coordinate hyperplane. If |L|≥δ+3, ker[R_L;λ_L;μ_L] also has a vector with every coordinate nonzero: deleting any one column leaves full row rank, so each coordinate can be nonzero. Prescribed images of the z_j descend to a map on the actual C precisely when every coordinate row of images annihilates all rows of R.

## 2. Ordinary physical reserve and interior allocation
For any coordinate e-plane E in the actual B* basis, pick the complementary κ B owners from that basis as last group, partition the others into h−1 full groups of k. On each choose an all-nonzero scale vector in ker R restricted to that group; normalize λ·s=1 in the last group (or μ·s=1 for evaluation at ζ). This uses δ≤κ−1. Project actual z_j to its group coordinate times s_j. This defines an onto F:C→C^h. A basis of ker F gives c−h B-fibers on that A-reserve axis. Its full B groups kill h−1 conormal columns and the last lies exactly in E; the selected actual evaluation at z or ζ gives the last column independently of dead coefficients. Reserve axes choose private kernels independently despite identical actual owners. All non-A arms and neighboring words lie in A′; the only other reserve constraints are the p own A arms. Thus pre-mix conormal is U′ plus the separate E_i.

When t0=0 or t=0 or 1≤f≤u−1, pick a desired S of size t and pivot J of size t0, disjoint from S if t0+t≤k or containing S^c otherwise. Put n_b=f+1_{b∈S}−1_{b∈J}. Then 0≤n_b≤u (for t0=0 use f≤u−1; for t=0 with t0>0 use 1≤f≤u), and Σ n_b=ue. Distribute each coordinate's consecutive n_b copies cyclically across the u reserve axes, each receiving e distinct coordinates. Realize these E_i by the projections at z. Take f+1 common coefficient rows of length u+1 with every square minor nonzero (finite nonempty polynomial opens), used as actual A linear combinations of x′ and the axes. Impose the first f B-fibers with C=z. For b∈J its free base scalar and n_b reserve scalars give f+1_{b∈S} variables; the f independent rows leave one scalar precisely on S. For b∉J its known base graph coordinate is a RHS, and n_b=f+1_{b∈S} reserve variables solve the f independent rows, leaving the prescribed residual. The final row evaluates injectively by full column rank on J and then off J. Its low coordinates b∉S vanish: if J∩S=∅, J variables are zero and off-J low systems are square homogeneous; if J⊇S^c those low coordinates already vanish from their square pivot systems. Its image is exactly the coordinate S plane, and the evaluation uses common physical A/C vectors in every word.

## 3. Extremes using true physical graph columns
For f=u with t>0, t=t0−uκ. Let disjoint S of size t and K_i of size κ form the base pivot J=S∪⋃K_i. Ordinary axes i≥2 evaluate at z in planes vanishing on K_i. On special axis 1, use h−2 earlier dead full groups, a graph group of the first k actual B basis owners, and κ other owners. On the last k+κ list images are s_j e_1−a_j e_0. Take s all nonzero on the list with Rs=0, λs=0, μs=1; take a supported and nonzero on S∪K_1 inside the actual graph basis with Ra=0, λa=−1, μa=0. This is legal as |S∪K_1|≥δ+2. Earlier groups use §2's scales. The resulting projection F:C→C^h is onto, since the earlier groups give the dead columns and actual z,ζ give e_0,e_1 modulo those. Use c−h kernel fibers. In the live conormal the graph owners give M_1=D M_0 (diagonal D supported and invertible on S∪K_1), and the κ extras impose M_1(b_extra)=0. Restricted to K_1 these κ tests are invertible by actual B fullspark. Now u actual B-fibers at (x′+e_i^A,z) set each axis z output equal to −w for w∈U′. The ordinary axes force w|K_i=0, the special ones solve independently on K_1 in terms of S, and pivot J evaluates U′ freely. Residual exactly t. Common final (e_1^A,ζ) evaluates injectively onto the plane supported on S∪K_1 and annihilating the κ extras. This plane depends only on B labels. It has a coordinate-S specialization by aligning the extra B labels with the K_1 coordinate basis, used only to witness a weighted rank open (not to satisfy B fullspark at that specialization).

For f=0 with t0>0 and δ≤k−3, prescribe S of size t=t0+ue partitioned as pivot J of size t0 and disjoint coordinate e-planes E_1,...,E_u. Ordinary axes i≥2 evaluate in E_i at ζ. The special projection F:C→C^{h+1} has h−2 earlier dead full groups, k graph owners forming a B basis, and κ other owners that are the canonical labels complementary to E_1. In the last three columns prescribe t_j e_*−a_j e_0+s_j e_1. On the κ extras set t_j=0, s_j=1, and a_j=1 on J and 0 otherwise (J⊂E_1^c). On the graph list choose t all nonzero with Rt=λt=μt=0 (k≥δ+3). Extend a,s on that list to satisfy Ra=Rs=0, λa=−1, μa=0, λs=0, μs=1 on both lists. The stacked graph matrix [R;λ;μ] is onto, so every required RHS is solvable. Its graph a/s entries need not be nonzero since t_j≠0. The prescriptions descend, and F is onto: earlier groups give dead columns, z,ζ give e_0,e_1 modulo them, and a graph image with t_j≠0 gives e_*. Use c−h−1 kernel fibers (nonnegative from c≥k(h−1)+1, h≥2, k≥3). The k graph equations determine M_* uniquely for arbitrary (M_0,M_1) since the graph B labels form a basis and all t_j≠0. The extras impose exactly M_1=diag(1_J)M_0+w_1 with w_1∈E_1, in the canonical basis. One actual mixed fiber at (x′+e_1^A,z) sets M_0=−w. Common final (Σ e_i^A,ζ) then outputs −diag(1_J)w+Σ w_i, isomorphically over S. One fewer kernel fiber and one added mixed fiber leave total Q.

## 3b. Last boundary δ=k−2, κ=k−1, f=0, t0>0
Here e=1 and t=t0+u<k. Partition S as J (size t0) and u singleton coordinate planes E_i, regular axes i≥2 evaluated at ζ. On special axis use h−2 dead full groups. Remaining owners split as G of k+1 graph labels and I of k−2 extras. Let t_G span ker[R_G;λ_G;μ_G], dimension one and every coordinate nonzero; extend by zero on I. Let ν span the one-dimensional B relation on G, every ν_j≠0. Prescribe images t_j e_*−a_j e_0+s_j e_1 in the last three columns. On I choose s_i≠0 and a_i=s_i d_i for arbitrary slopes d_i. On G extend s,a to give Rs=Ra=0, λs=0, μs=1, λa=−1, μa=0 on G∪I, possible by the onto stacked G matrix. The images give a literal onto F, as in §3, and use c−h−1 kernel fibers. The graph equations determine M_* uniquely once M_0,M_1 solve their single graph compatibility condition: the map v↦Σ_{j∈G}(ν_j/t_j)v_j b_j has kernel ⟨t_G⟩ and induces an isomorphism T:ℂ^k→B using the stacked G identification. With u_z=T(e_λ), u_ζ=T(e_μ), g_i=T((R_i,λ_i,μ_i)), the exact conditions are
    M_1(b_i)=d_i M_0(b_i) (i∈I),
    M_1(c_s)=M_0(c_a),
    c_s=u_ζ−Σ_I s_i g_i, c_a=−u_z−Σ_I s_i d_i g_i.
The physical mixed fiber (x′+e_1^A,z) sets M_0=−w, w∈U′. Final (Σ e_i^A,ζ) evaluates M_1+Σ_{i≥2}w_i. When c_s is outside the span of extras, special conormal before the mixed row has dimension k+1 and M_0 is unrestricted, so baseline counts give t=t0+u after the row.

Case t0≤k−3. Choose a missing coordinate j0 outside S. Take I to be all canonical labels except j0 and the coordinate of E_1, so J⊂I and some i*∈I\J. Set d_i=1 on J and 0 otherwise. Fix all s_i≠0 except s_i*=1/ε. As ε→0, εc_s→−g_i* and εc_a→0. If g_i* lies outside span of extras, the scaled compatibility condition remains independent in the limit. The limiting M_1 obeys the extra tests (−w(b_i) on J and zero on other extras) and M_1(g_i*)=0. Since J is a pivot, the limiting special output is exactly ann(span({b_i:i∈I\J}∪{g_i*})), dimension t0+1, independently of U′. Its chart solving independent test equations gives a basis regular in ε, so a nonzero weighted rank minor at the limit persists at finite nonzero ε; no infinite scale is a witness.

For those limiting planes the weighted-rank open of §4 is nonempty: align the canonical B bases and specialize stacked Gale column (R_i*,λ_i*,μ_i*) to equal graph column j0. Then g_i* is proportional to b_j0 because T([R;λ;μ]_G e_j0)=(ν_j0/t_j0)b_j0. The total limiting output is coordinate S. Only the weighted-rank open is witnessed at this specialization; other Gale minors may fail there, but the stacked G chart, every t_j≠0, and the g_i* independence remain valid. This specialization respects common actual z,ζ: wordwise choose a full-row-rank stacked G matrix with a fully nonzero kernel generator, extend columns as specified, realize C as ℂ^p/rowspan R, and identify the independent classes of λ,μ with the same common z,ζ by a linear isomorphism. Their independence follows from full stacked row rank on G. The rank minor defines a rational open in the actual B/C/eval data on local Gale charts; intersect with the true base and owner opens first and then choose private finite scales. Thus the limit merely proves an actual physical rank witness exists.

Case t0=k−2 forces u=1, t=k−1. Take I=J and all d_i≠0. Let E=span(b_i:i∈I), Π:B→E be the projection along ann(U′) given by the pivot, and K=diag(d_i^{-1}) on E in the I basis. The attainable output hyperplane has normal
    n(s,d)=c_s−KΠ c_a=u_ζ+KΠu_z+Σ s_i(d_i KΠg_i−g_i)
whenever c_s mod E≠0. For generic fixed base data and common z,ζ these actual attainable normals span B in each word.

First every coordinate of Πu_z is generically nonzero. For specified i let w_i∈U′ be dual to the I probes; its coordinate is w_i(u_z). Fix good owners and z. On V=ker R_G, dim3, the subspace ker λ has dim2 and every pair of coordinate functionals independent (complementary maximal minors of [R_G;λ_G]). Choose j∈G with w_i(b_j)≠0, possible since graph B spans B, and v∈V with λv=1 and v_j≠0. Take t∈ker λ approaching a vector with coordinate j zero and all others nonzero, using pairwise independence. For each nearby t let μ|V be a nonzero functional annihilating v,t. Then u_z=T(e_λ)=Σ ν_l v_l b_l/t_l; evaluating by w_i has a nonzero pole term at j while other terms are bounded. Hence it is not identically zero as μ varies. These are actual lifts of physical ζ by extension of μ to p coordinates and taking Zμ; changing t scale does not affect nonvanishing. The finite open intersections give the nonzero coefficients in all words.

Second u_ζ and any selected g_{i*} generically project to independent vectors in B/E: before quotient their preimages e_μ and (R_i*,λ_i*,μ_i*) under T are independent because R_i*≠0, and the extra B labels vary freely for fixed graph B and C labels, giving a nonempty open of E avoiding their span. Intersect with all other opens. Now as s→0 the normals tend to u_ζ+KΠu_z. Independent variation of d_i^{-1} and the nonzero coefficients show these limits span E and u_ζ. Vary an s_{i*} at fixed d to add −g_{i*} modulo E. It follows that the true normal family spans B (its linear span also contains the limits). Only actual choices where all s_i,d_i are nonzero and c_s mod E≠0 are used.

For such hyperplane outputs use the CP0750 §4 Gale rank argument. For 1≤q′<P choose generic pure weight matrix α (q′×P) fullspark; coordinate words witness each maximal minor separately, and the opens meet. A basis matrix Γ for ker α has every P−q′ rows independent by complementary support. For chosen actual normals n_v, the dual kernel of the weighted map has dimension P−rank[Γ_v⊗n_v]_v: a dual word array must be of form scalar times n_v in every word and belong to rowspace(α)⊗B, the latter equivalent to the Γ equations. Freely chosen coordinate-bin n_v give line-matrix rank min(P,k(P−q′)) by allocating the P columns to k bins using independent rows in each bin. A nonzero maximal minor is multilinear in the n_v (one column per word). As each word's actual normal family spans B, multilinearity gives a nonzero minor on some actual choice from each family. Thus weighted rank is min(kq′,P(k−1)). For q′=0 nothing to add; for q′≥P use true coordinate words. This closes the last boundary.

## 4. Other cross-word ranks, and two-axis composition
Baseline has P Q external labels and total conormal Pt. The exact formula is (a0+u)kc−p(a0+u+k+c+H−2)=kQ+t; in f=u the u mixed rows reduce t0+ue to t0−uκ, and in f=0 the special axis uses one fewer kernel label and one mixed row. Apart from the hyperplane step already proved, choose S per word by balanced cyclic allocation of t slots over k coordinates; each coordinate occurs in ⌊Pt/k⌋ or ⌈Pt/k⌉ words. Align actual canonical B bases in a weighted-rank specialization and use §3's K_1 specialization or §3b's coordinate limit where needed. For each coordinate the q′ genuinely pure extra-factor weights projected onto its n_b words have rank min(q′,n_b), since true coordinate words span that projection. The polynomial opens meet and balance makes the sum min(kq′,Pt). This is a nonempty rank open on the actual parameters, not an assumption that fixed planes can rotate independently. Intersect with all owner/eval/base opens first, then pick the private kernels and any finite small scales. New fibers use the common A/C evaluation and actual pure extra-factor weights. Thus there is rank min(P(a0+u)kc,PpD+k(PQ+q′)); deleting fibers from independent baseline gives every smaller q. All counts and witnesses are physical.

Two-axis corollary: if a0,c0≥p−κ+1, a genuine true seed, and A_base≥0 for the actual H, then any u,v≥0 with u+v>0 gives actual mixed all-q at Pp in (a0+u,k,c0+v,d_1,...). If both grow, first increase a0 by u with H=0 (by Theorem 1/CP0750) to get a new three-factor seed; second, increase c0 by v using the swapped reserve with the ACTUAL extra factors. Its room equals A_base+u(kc0−p)≥A_base because kc0>p, and the held-width conditions persist. If just one grows apply the one-axis result. This includes the two-axis remainder extremes and the dual a0=c0=p endpoint. No new statement at u=v=0.

## 5. Unconditional variable-minimum families; ordinary all ranks only at literal perfection
Take k≥3, 2≤κ≤k−1, 1≤δ≤κ−1, m≥κ+1, p=mk+κ, c=p−δ. With CP0621's outer axes swapped its first dimension is c, last dimension is a, ρ=κ. Its G1 gates hold since m≥κ, c−m−κk=(m−κ)(k−1)−δ>0, and E=(c−1)(k−1)−(p−1)≥mk(k−2)−κ+1>0. G2 is ensured by
    a≥W(k,p,κ):=p+ceil(k(2p+ceil(p(2k−3)/κ))/(k−κ)).
Thus actual local three-factor all-q is a genuine input for every such a. For any extra list take
    A0=max(W(k,p,κ),ceil(p(k+c+H−2)/(kc−p))).
Theorem 1 applies for EVERY a≥A0+1 at r=Pp. The count of factors and k may both vary, and all physical dims can grow by taking each extra ≥k and growing k. This is one ordinary tangent parameter, not all-ranks.

A separate all-ordinary-ranks family comes from the same local seed and actual physical perfect word composition: take a=np≥W(k,p,κ) and an extra list with
    H=(kc−p)n−k−c+2.
Then akc=p(a+k+c+H−2) exactly. Per word p true full core tangents are independent and Hp pure incoming arm labels fill exactly by this identity, by the same physical word argument as §1. The ordinary r=Pp full span has the expected exact dimension. Deleting whole tangent blocks proves every smaller rank and adding actual marks every larger rank. For each chosen count s≥1 of extras and lower bound on their dims choose n large and the last d_j to complete H. Example m=3,κ=2,δ=1,k=4,p=14,c=13,a=140,d=(5,362): W=14+ceil(4(28+35)/2)=140, H=365, P=1810, r=25340, D=520, N=13,176,800=rD. The method of perfect word composition is prior CP0722; no claim of literature priority. Nothing here proves arbitrary nonperfect adjacent ordinary ranks or all formats.

Independent smaller sanity seed: (a0,k,c,p)=(5,3,4,5) is true local mixed all-q by actual integer tangent/fiber minors nonzero mod 1009, q=3 dimension 59, q=4 dimension 60. For all smaller q delete whole fibers from q=3, for all larger q preserve full rank. The new theorem with no extra factors gives local all-q for every a≥6. With arbitrary extras let A0=max(5,ceil(5(5+H)/7)); all a≥A0+1 follow at r=5P, as the genuine local seed exists for every a0≥5. Perfect family a=5m≥10,H=7m−5 follows from actual q=0 and exact word composition. See the executed Python certificate below. No Lean, H3 write, or unconditional full AOP theorem.

## Certificate input and replay

File: `check_aop_overcomplete_seed.py`, final newline, SHA256 `4bf8215c26704aad8cc217fa154fd53bfb02122803ddcb0b9995854661f75261`.

```python
#!/usr/bin/env python3
"""Certificate for vector dimensions (5,3,4), p=5, genuine B fibers."""
from itertools import product
from math import isqrt

P = 1009
DIMS = (5,3,4)
assert all(P % d for d in range(2,isqrt(P)+1))
rows = list(product(*(range(d) for d in DIMS)))
state = 20270101

def vector(d):
    global state
    out = []
    for _ in range(d):
        state = (1664525*state + 1013904223) & 0xffffffff
        out.append(1 + state % (P-1))
    return tuple(out)

marks = [tuple(vector(d) for d in DIMS) for _ in range(5)]
probes = [(vector(5),vector(4)) for _ in range(4)]

def entry(mark, axis, i, x):
    ans = int(x[axis] == i)
    for z in range(3):
        if z != axis:
            ans = ans * mark[z][x[z]] % P
    return ans

def matrix(q):
    columns = [(m,z,i) for m in marks
               for z in range(3) for i in range(DIMS[z])]
    columns += [((a,None,c),1,i) for a,c in probes[:q] for i in range(3)]
    return [[entry(m,z,i,x) for m,z,i in columns] for x in rows]

def echelon_rows(A):
    T = [r[:] for r in A]; ids = list(range(len(A)))
    rr = 0; cc = []
    for j in range(len(T[0])):
        piv = next((i for i in range(rr,len(T)) if T[i][j]), None)
        if piv is None:
            continue
        T[rr],T[piv] = T[piv],T[rr]
        ids[rr],ids[piv] = ids[piv],ids[rr]
        inv = pow(T[rr][j],-1,P)
        for i in range(rr+1,len(T)):
            c = T[i][j]*inv % P
            if c:
                for h in range(j,len(T[i])):
                    T[i][h] = (T[i][h]-c*T[rr][h]) % P
        rr += 1; cc.append(j)
        if rr == len(T):
            break
    return ids[:rr],cc

def determinant(A):
    # Reverify the specified minor by eliminating columns, not rows.
    T = [r[:] for r in A]; res = 1; n = len(T)
    for i in range(n):
        j = next((j for j in range(i,n) if T[i][j]), None)
        if j is None:
            return 0
        if i != j:
            res = -res
            for row in T:
                row[i],row[j] = row[j],row[i]
        p = T[i][i]; res = res*p % P; inv = pow(p,-1,P)
        for j in range(i+1,n):
            c = T[i][j]*inv % P
            for h in range(i,n):
                T[h][j] = (T[h][j]-c*T[h][i]) % P
    return res % P

print("p=",P,"vector_dimensions=",DIMS,"full_marks=",len(marks))
for q,expected in [(3,59),(4,60)]:
    A = matrix(q); ii,jj = echelon_rows(A)
    det = determinant([[A[i][j] for j in jj] for i in ii])
    assert len(ii) == len(jj) == expected and det
    assert expected == min(60,50+3*q)
    print(f"q={q} matrix={len(A)}x{len(A[0])} minor={expected} determinant_mod1009={det}")
print("PASS; nonzero integer minors; expected rank for all q by deletion/extension")
```

`python3 -B check_aop_overcomplete_seed.py`, exit 0:

```
4bf8215c26704aad8cc217fa154fd53bfb02122803ddcb0b9995854661f75261  -
p= 1009 vector_dimensions= (5, 3, 4) full_marks= 5
q=3 matrix=60x69 minor=59 determinant_mod1009=286
q=4 matrix=60x72 minor=60 determinant_mod1009=344
PASS; nonzero integer minors; expected rank for all q by deletion/extension
```
