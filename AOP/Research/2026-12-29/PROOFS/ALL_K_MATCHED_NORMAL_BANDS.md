# All matched normal bands for three-factor Segre secants

AOP research theorem, 29 December 2026. Over C. This proves an exact infinite family of secant-dimension statements with arbitrary grouping size k, by a symbolic actual-factor proof. It is not the entire AOP conjecture. No Lean formalization, submission, or update to the H3 proof is claimed.

## Theorem

Let k>=3 and a,b>=k. Suppose L=a+b-2 is divisible by k-1. Set q=L/(k-1), r=ab-kq, D=ab-r=kq. Then for every c>=1, the affine tangent sum at r general simple tensors in A tensor B tensor C has dimension min(abc,r(a+b+c-2)). Equivalently the r-th secant variety has the expected projective dimension in characteristic zero. At a format where r is the critical floor, this also proves all lower ranks nondefective. At a format where r is the critical ceiling it proves filling and all higher ranks follow. We do not claim that an arbitrary critical floor or ceiling belongs to one of the matched bands.

We prove the stronger statement that for a common general list of r pairs of vectors (x_i,y_i), every k actual normal spaces N_i have direct sum V. Notation: W=span{x_i tensor y_i}, V=W^perp, and N_i={F in V : F(x_i,-)=F(-,y_i)=0}. Here r>=k (the formula increases in a,b for fixed k and evaluates to k(k-2) at a=b=k), q>=2, r=B0+1-q<=B0=(a-1)(b-1), dim V=D and the generic normal dimension is q. Rank-one scalar evaluation in the quotient by a distinguished pair proves the last assertion, since bilinear forms agreeing with zero on all simple evaluations are zero. The passage from normals to actual affine tangent rank follows by the exact Gale bridge in THREE_NORMAL_FLOOR.md: for c<r, h=r-c and G with h rows giving a basis of the kernel of the third-factor map, the conormal dimension is rq-rank(Phi_G), where Phi_G((M_i))=(sum_i G_ji M_i)_j. If k h>=r, give the h nonempty groups <=k labels each and set each G column to its group basis vector. Then Phi_G is injective. If k h<=r, give each h group k labels and assign leftovers arbitrarily; Phi_G is onto V^h. Thus rank(Phi_G)=min(rq,hD). For c>=r take independent third factors and obtain affine rank r(c+L) directly. In either case the bounds are attained for actual shared tensor factors and also generically by nonzero minors.

## Step 1. A-axis and B-axis growth at fixed k

Use the geometric growth lemma proved in FOUR_NORMAL_GROWTH.md, §1. In brief, suppose there are independent r pair products and k distinguished coordinate pairs (e_i,f_i) with V=direct sum N_i and dim N_i=q. Add k-1 A coordinates U. Use all coordinate anchors on U tensor B_unmarked, and on the marked columns add the actual pairs v_j tensor (f_i-f_{i0(j)}) for i distinct from j and i0(j), where any k-1 of v_1,...,v_k form a basis of U. The new block is parameterized by z_j=F(v_j,f_i) for i≠j, with each column reconstructed uniquely. It has dimension k, and the i-th original normal gains just the coordinate z_i line. The r increase is (k-1)b-k, making each N_i increase by one dimension and preserving D=kq. The B axis is the transpose. Therefore for fixed k it suffices to prove normalized base cases a,b in {k,...,2k-2}; divisibility implies q is 2 or 3. In the q=2 case the only base is (k,k). In the q=3 case a+b=3k-1 with k+1<=a,b<=2k-2.

## Step 2. Symbolic distinguished-count growth

We prove a second growth rule keeping q fixed, but replacing k by k+1. For the theorem it is only used for q=2 and q=3. Let q>=2, a+b-2=(k-1)q, a,b>=k, r=ab-kq. Suppose that a normalized old witness exists for which the first k N_i form a direct sum equal to V and each has dimension q. Normalize the first k actual pairs to (e_i,f_i); this is allowed after moving to the nonempty generic open where their separate lists are independent. We may choose the common old factors generally in this open. In particular, select generic additional vectors v in A and u in B so that

E={F in V:F(v,-)=F(-,u)=0}

has dimension q-1. Proof: in the quotient by v,u, the r old scalar evaluations are r independent generic evaluations on a space of dimension B0=(a-1)(b-1)=r+q-1, because simple evaluations span the dual. This condition is nonempty open on the combined parameter space. Fix an old distinguished reference mark, denote its index by m, and suppose q=2 or b>=q+1. For q>2 we also arrange the restriction E -> B^*, F -> F(e_m,-), to be injective. Indeed, an element of its kernel first descends to the quotient by v and x_m on the A-axis and u on the B-axis; the reference radial equation vanishes there, and the r-1 remaining general rank-one evaluations have maximal rank. The residual dimension is max(0,(a-2)(b-1)-(r-1))=max(0,q-b+1)=0. Both rank conditions and all nonzero-coordinate conditions may be imposed together by nonempty polynomial rank opens before normalizing the distinguished coordinate vectors. In particular extend the distinguished vectors to coordinate bases and take every coefficient v_i of v nonzero. One can first work with generic independent lists and a completing basis as extra variables, so nonzero coefficients give additional nonempty opens. Only a,b>=3 is needed for choices of coefficients below.

### 2a. Actual new factor vectors and the free-coordinate chart

Let A'=A⊕C e_*, B'=B⊕C f_*⊕ span{g_s:1<=s<=q-2}. Keep the old r pairs and append these actual new pairs:

1. the new distinguished mark e_* tensor f_*;
2. for each old A-axis index i≠m, the pair (e_i-alpha_i e_m) tensor (f_*-u_i), where all alpha_i≠0;
3. for each s and i≠m, the pair (e_i-gamma_{si} e_m) tensor (g_s-w_s), where all gamma_{si}≠0;
4. for each old B-axis index j≠m, the pair (e_*-v_j) tensor (f_j-beta_j f_m), where all beta_j≠0;
5. for each s, the pair (e_*-e_m) tensor (g_s-w'_s).

Here u_i,v_j,w_s,w'_s are actual old-factor vectors to choose. Variables of the new conormal are the old form F, the f_* crossing column U_i=F'(e_i,f_*), the g_s crossing columns H_{si}=F'(e_i,g_s), and the e_* crossing row T_j=F'(e_*,f_j). The diagonal new entry F'(e_*,f_*) is zero. Groups 2–4 uniquely prescribe all their off-reference coordinates from F and the free reference values U_m,T_m,H_{1m},...,H_{q-2,m}:

U_i-alpha_i U_m = R_i(F):=F(e_i-alpha_i e_m,u_i),
H_{si}-gamma_{si} H_{sm} = F(e_i-gamma_{si}e_m,w_s),
T_j-beta_j T_m = S_j(F):=F(v_j,f_j-beta_j f_m).

Group 5 independently prescribes each remaining entry F'(e_*,g_s); its equation is
F'(e_*,g_s)-H_{sm}-T(w'_s)+F(e_m,w'_s)=0.
There are therefore q new free scalar coordinates, with no new condition on F, and the new conormal V' is isomorphic to V⊕C^q. Counting labels added,
1+(q-1)(a-1)+(b-1)+(q-2)=(q-1)a+b-1.
The new dimensions are a'=a+1,b'=b+q-1, L'=L+q=kq; the count equals r'=a'b'-(k+1)q and the established dim V'=(k+1)q proves all updated scalar products independent.

### 2b. The old lifted normals and comparison to the new one

For i among the k old distinguished indices, the requirement to kill old row/column i puts F in N_i. The new parts of that requirement force exactly U_i=0,T_i=0, and H_{si}=0 for all s. For i≠m, substitution into the chart gives unique free coordinates

U_m=F_i(e_m,u_i), T_m=F_i(v_i,f_m), H_{sm}=F_i(e_m,w_s),

where F_i∈N_i. For i=m all reference values vanish, and the same expressions equal zero because F_m kills the reference row and column. Thus all old normals lift to graphs over the old N_i, and their sum is the graph of q linear functionals on V: P_u(F)=sum_{i≠m distinguished}F_i(e_m,u_i), P_v(F)=sum_{i≠m distinguished}F_i(v_i,f_m), and P_s(F)=F(e_m,w_s) for the remaining free coordinates. Here F=sum_i F_i is its old direct sum decomposition.

The extra normal at (e_*,f_*) kills the whole new row e_* and column f_*. In the chart this means R_i(F)=S_j(F)=0, U_m=T_m=0, and H_{sm}=F(e_m,w'_s) from group 5 (since T is entirely zero). There is a unique such lifted point for every F in the common kernel of R and S. Its intersection with the old graph is zero if the following square linear operator on the old V is invertible:

F -> [(R_i(F))_{i≠m}, (S_j(F))_{j≠m}, P_u(F), P_v(F), (F(e_m,w_s-w'_s))_s].

The number of coordinates is (a-1)+(b-1)+2+(q-2)=L+q=kq=dim V. Such invertibility implies the R and S rows alone have rank L, so the new normal has dimension kq-L=q. Consequently the old graph and the new normal are independent and together fill V'.

### 2c. Determinant witness via one genuine factor perturbation

Start with all u_i=u and all v_j=v. Then P_u(F)=F(e_m,u) and P_v(F)=F(v,f_m), since the omitted reference component kills e_m,f_m. Using elementary row operations R_i+alpha_i P_u and S_j+beta_j P_v, the first a+b coordinates of the operator are just all entries of F(-,u) and F(v,-), with kernel E of dimension q-1 and the sole linear relation

sum_{i=1}^a v_i^coord F(e_i,u) - sum_{j=1}^b u_j^coord F(v,f_j)=0.

If q>2, injectivity of F->F(e_m,-) on E shows that choosing q-2 suitable w_s-w'_s imposes q-2 independent conditions on E. If q=2 there are none. In either case the full square operator has rank dim V-1 and kernel spanned by a nonzero F*, and its unique left relation is the displayed relation extended by zero in these extra coordinates.

Choose an index t≠m so that F*(e_t-alpha_t e_m,-) is nonzero for some choice of alpha_t. If F* has zero m-th row, pick a nonzero other row; otherwise freely avoid at most one alpha_t. We can choose all alpha_i nonzero with v_m^coord+sum_{i≠m} v_i^coord alpha_i=0 and this constraint on alpha_t, since the affine hyperplane has at least two variables with nonzero coefficients, and alpha_t is nonconstant along it. Choose y in B with F*(e_t-alpha_t e_m,y)≠0. Hold all other factors fixed and perturb the literal vector u_t=u+epsilon y. After the same elementary row operations as above, the derivative of the displayed left relation evaluated on F* is

v_t^coord F*(e_t-alpha_t e_m,y) + (v_m^coord+sum_{i≠m} v_i^coord alpha_i) F_t^*(e_m,y)
= v_t^coord F*(e_t-alpha_t e_m,y) ≠ 0.

Here F_t^* denotes the t-th old normal component if t is a distinguished nonreference label, and zero otherwise; only P_u is altered through that component. The R_t contribution always comes from an actual new mark, including for unmarked t. The derivative pairing is a sufficient exact determinant certificate: in bases putting an invertible rank-(dim V-1) pivot block in the square matrix at epsilon=0, the determinant's first-order coefficient is the pivot determinant times the induced derivative on the one-dimensional kernel-to-cokernel quotient. Since that coefficient is nonzero, some nonzero epsilon makes the comparator invertible. This constructs a single actual configuration, verifies the direct sum, and proves the growth lemma for (k+1,a+1,b+q-1). Transposing gives (k+1,a+q-1,b+1), under the analogous injectivity condition (automatically satisfied in the q=3 residue use). No formal perturbation that merely changes unrelated entries is used: the modified u_t changes exactly one rank-one marked pair and its explicitly computed projection.

## Step 3. All symbolic bases and simultaneous genericity

For q=2, start at k=3, a=b=3 with only the three diagonal marks. The scalar matrix has independent coordinate rows and the normals are the disjoint pairs of opposite off-diagonal matrix units. Use Step 2 with q=2 to grow both axes by 1, yielding (k,k) for all k. There are no w_s subconditions.

For q=3, start at k=3, a=b=4, r=7. The three-normal theorem in THREE_NORMAL_FLOOR.md supplies a normalized witness, since L=6 and q=3. The q=3 residue pairs for k+1 satisfy k+2<=a',b'<=2k and a'+b'=3k+2. By transposition assume a'<=b'. Then a'<=floor((3k+2)/2)<=2k-1 for k>=4; for k=3 the only sorted pair is (5,6) and the same inequality holds. Also b'>=k+3, because otherwise both dimensions are at most k+2, so their sum at most 2k+4<3k+2 when k>=3. Thus (a,b)=(a'-1,b'-2) lies in [k+1,2k-2]^2 and a+b=3k-1. These are exactly the old q=3 residue conditions, transpose if needed. The old b>=k+1>=4 satisfies b>=q+1 required by Step 2. This supplies a symbolic proof of every q=3 base for all k. Combined with Step 1, every claimed a,b is covered.

The witness obtained need only be good for the first k pairs. The scalar independence and direct-sum property of those normal spaces are open conditions by rational local kernel bases and nonzero minors; standalone rank conditions allow generalizing the witness in the common pair space. For each fixed k-subset use permutation to produce a nonempty open and intersect the finitely many opens. This gives simultaneous genericity without claiming the highly specialized constructed witness works for every subset.

## Limits, Lean route, and independent checks

The proof uses only linear algebra, shared rank-one witnesses, finite-coordinate linear equations, and a one-parameter determinant lemma. It replaces the finite-base dependence of the earlier FOUR_NORMAL_GROWTH proposition with symbolic growth in k. The stored exact k=4, and the 14 exact k=5,...,8 finite residue references, can serve as regressions; they are not proof assumptions. A Lean route can formalize the normal/Gale comparison via finite direct sums, our two actual conormal-coordinate equivalences, the normalized chart pivot argument, and one polynomial determinant derivative. The full AOP problem still needs ranks outside q=L/(k−1), and classification of all exceptional dimensions/higher-order cases. In particular one cannot infer that all generic normal maps have expected rank from a matched-band theorem, from generality of individual normals, or from formal soundness of an incomplete split search.
