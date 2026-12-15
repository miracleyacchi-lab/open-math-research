# Five owners, finite seam: opposite-group Hall and exact repeated slots

**M+C.** For strict H3 with $a=5$, $41\le b<2600$, $L=b+3<c$, $E=5b-R>2b$, the true critical tangent sum has dimension $5bc$. Here $R=\lceil5bc/(L+c)\rceil$. We give two sufficient local-to-global gates, exhaustive **integer** replay of this window, and 29 maximal-third-axis literal pair/Gale certificates. This statement alone is neither an asymptotic extrapolation nor the unrestricted theorem in other first axes.

Under Friedland/Workstreams/RECT-H3 at 460ee1606f18e241b197b20950df43c90e6314b1 the inputs are:
* 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §§1–2 (G49A and G49B, the latter for either non-largest divisor);
* 2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md (four consecutive owners);
* 2026-12-16/interior-switches-and-wide-diagonal/CUBEROOT.md (original tests only);
* 2026-12-16/half-billion-and-middle-strips/MIXED_FIRST_INTERIOR.md (MIX), §§1–4, including its genuine pivot-and-limit construction;
* 2026-12-16/core-seam-and-repeated-eigenslot/REPEATED_EIGENSLOT.md (REP), §§1,3–5.

All geometric arguments are over the complex numbers. No assertion that the auxiliary tangent spaces were sampled independently in the actual family is made.

## 1. Allocation and the two tests

Write $t=c-L>0$, $R=5m+h$, $0\le h<5$, $\sigma=RL-cE$. Use cyclic owner indices $0,\ldots,4$. For $B_i(z)=\lfloor(i+1)z/5\rfloor-\lfloor iz/5\rfloor$ set
$$
 M_i=m+B_i(h),\quad K_i=b-M_i,\quad d_i=M_i+M_{i+1}-b,\quad n_i=d_i+1,
$$
$$
 \ell_g=c-M_g-M_{g-1},\quad N_g=R-M_g-M_{g-1},\quad
 \sigma_g=B_g(\sigma),\quad S_i=M_i d_i,\quad X_g=K_g\ell_g-N_g+\sigma_g.
$$
Take cyclic partial sums $C_i-C_{i-1}=S_i-X_{i+2}$, translated to minimum zero. The total increment is zero by MIX §1. For a common integer shift use
$$
 y_i=C_i+\lambda=q_i d_i+r_i,\quad 0\le r_i<d_i,\quad
 e_i=\mathbf 1_{r_i>0},\qquad p_i=M_i-q_i-e_i .
$$
Require all $d_i\ge1$, $y_i\ge0$, $p_i\ge1$. Each owner has the full target $i+1$ and partial targets $A=i+2,B=i+3$. Send $y_i$ derivatives to $B$, the rest to $A$, meeting every $X_g$ exactly. In either construction the full target comes first. At receiver $g$ we project out all own and full incoming third vectors; the other $N_g$ third vectors vary freely in dimension $\ell_g$. The independent-representatives principle used below: for $s_j$ general vectors in subspaces $H_j$, the rank is
$$
 \min_{I}\left(\dim\sum_{j\in I}H_j+\sum_{j\notin I}s_j\right).
$$
Indeed one may repeat each space $s_j$ times in the usual independent-representatives lemma (REP §5). To allow a deficiency $d$ append a common auxiliary $d$-space to all summands and project back; taking $d$ to be the maximum deficiency proves the formula. The upper bound follows directly. For identical copies it suffices to test whole groups.

## 2. Mixed gate: geometry with no forced nonzero remainder

Let $D_{uv}=M_u+M_v-b$ for distinct owners and $D_*=\max_{u\ne v}D_{uv}$. Require
$$
 2D_*\le\min K_g,\qquad
 d_i+1\le p_i,q_i\le\min K_g,\qquad \ell_g\ge3 .             \tag{1}
$$
All $D_{uv}\ge0$ by balance and $d_i\ge1$, and $K_g\le M_u$ for distinct $g,u$. Use the physical middle spaces $U_i$, projections $P_g$, intersection $W=U_i\cap U_{i+1}$ of dimension $d_i$, and the two regular groups of sizes $p_i,q_i$ in MIX §2.

For $r_i>0$ use precisely the split label there, of ranks $d_i-r_i,r_i$. These are at most $d_i-1\le D_{iu}$ for $u=A,B$. The two selected images of these dimensions in $U_i\cap U_B$ and $U_i\cap U_A$ and $W$ form a direct sum generically: given $U_i$, the three ambient intersections are independent general choices as points of Grassmannians; it suffices that the **selected** dimensions plus $d_i$ sum to $2d_i\le M_i$. Directness of all three entire intersections is unnecessary.

If $r_i=0$, omit the exceptional label completely. Instead take embeddings $A_W,B_W:W\to U_i$ with disjoint images and sum the inclusion. A generic $A_W$ and $B_W=\iota-A_W$ work by $2d_i\le M_i$. In either case choose the two regular embedding matrices and ordered basis as in MIX (5). Then every core coefficient vector has its two regular pieces and a zero exceptional entry when the latter exists. Each regular evaluation uses just its own cluster in the final limit, by MIX (6): this holds unchanged if there is no exceptional entry. The weight assigned at a split evaluation is the actual one of MIX §2. These constructions are irreducible on the stated open charts, also in the unsplit case by the open affine choice of $A_W$.

### 2.1. Varying data at one receiver

For $i=g-2$, $j=g-3$ the assigned regular tests are those on $p_i$ and $q_j$ labels. They have jointly general projected columns, embeddings, slopes and velocities. Each actual split gives one further independent general plane in its own third slot, of dimension $n_i-r_i$ or $r_j+1$ including the ordinary row. Here are details of the minor modifications of MIX §3.

The triangle-plus-leaf projection proof for the four edge planes in MIX (7) applies under (1). The subspaces $T_u^0\subset U_g$ at the vertices are pairwise disjoint generically since $D_{ug}+D_{vg}\le K_g\le M_g$ (the last inequality holds here because $d_i\ge1$ and the $M_i$ are balanced). Their full triple need not be direct: take the common quotient by their **sum**. Each edge quotient has dimension $K_g-D_{uv}$. In the common quotient, choose triples of rows summing to zero in the three prescribed annihilators. Projection onto each annihilator is onto since the other two span the dual by $2D_*\le K_g$. Extend to bases on the edge quotients. The sum of the three lifted differences takes values in the sum of the three $T_u^0$, hence can be corrected to zero using the pairwise sums. Integration and the free leaf give exactly the same dominance of the four independent general edge planes.

For a split donor use MIX §3: after interchanging groups if needed, prescribe the active regular projected columns $Y$, embedding $T$, rank-$r'$ mixed derivative map $F$ and exceptional ordinary vector freely. Here $r'$ is its assigned derivative count at this target. The prescribed projected physical full-kernel image is that of $(F-(\alpha-\beta)YT)/\beta$, where $\alpha,\beta$ are the two distinct nonzero reciprocals from MIX §2. It is disjoint from the $r'$-image by (1). Extend that image to the projected opposite edge plane disjointly. The other regular group of size $\bar p$ must contain the specified $d$-plane $\operatorname{im}G$, where $G=(F-(\alpha-\beta)YT)/\beta-YT$ and $d$ is the source value. The opposite group may be extended by **all** $\bar p-d$ generic supplement directions. The combined matrix is surjective: if the active group has size $p$, its span plus $\operatorname{im}G$ has dimension $\min(K_g,p+r')$; adding the supplement and exceptional column gives $\min(K_g,M_u-d+r')=K_g$, since $M_u-d=K_{u+1}\ge K_g-1$. The physical lifts and isomorphism extension are those of MIX.

For an unsplit donor choose the projected full-kernel map $D_0:W\to V_g$ freely of rank $d$ together with $Y,T$, using the edge dominance just proved. Put $G=D_0-YT$. The images of $YT,D_0$ are disjoint by (1), so $YT,G$ also have disjoint images. Lift $YT$ arbitrarily to $A_W$ in the physical owner, after identifying $W$ with the true intersection by the projected full-kernel map. Take $B_W=\iota-A_W$. These projected maps are $YT,G$, so the lifts are injective with disjoint images. The unused group must contain $\operatorname{im}G$ and can again have an arbitrary general supplement of dimension $\bar p-d$. The rank before the supplement is $\min(K_g,p+d)$ this time; the total is $\min(K_g,M_u)=K_g$. Extend the intertwining isomorphism as in MIX §3. **No** extra ordinary or mixed row is counted in this case. All unrestricted opposite edge planes can be chosen generally. The two active donors are treated jointly by the four-edge dominance.

### 2.2. Ordinary-only groups

Write $V=V_g$. For either active donor the opposite regular group of size $P$ thus has a projected span containing $P-d$ general directions independent of the active data. For the only other exterior owner $x=g+1$, the two regular groups are subject to the fixed physical embeddings $A_W,B_W$ of total dimension $2d_x$; complete these by general free vectors in $U_x$, using an additional free vector for the exceptional ordinary if present. This is an open basis condition. The free vectors project jointly dominantly to $V$ since $P_g|U_x$ is onto; no simultaneous lifts of the **same** vector are required. All these supplement lists are jointly general independently of the active tests for the single receiver, by the preceding construction. In the whole parameter family disjointness for this ordinary-only owner remains an open condition over generic owner planes.

The ordinary-only groups now have the following pairs of size and number of general reserve directions:
$$
 (q_i,q_i-d_i),\ (p_j,p_j-d_j),\
 (p_x,p_x-d_x),\ (q_x,q_x-d_x),\
 (1,1)\ \text{if }e_x=1 .                                  \tag{2}
$$
Within each regular group the ordered physical basis can vary freely: change the corresponding embedding inversely to keep $A_W$ or $B_W$ unchanged. The active rank tests here depend only on those physical images and the other group's data, not on this basis. The exceptional ordinary vector at $x$ can vary off the span of the two groups. Thus each regular group can supply arbitrary general lists in its projected span, subject only to a nonempty basis open. This argument is used for a fixed receiver, not to prescribe the same bases differently at several receivers.

## 3. Mixed gate: exact ranks needed at a receiver

For a middle dimension $V'\le K_g$ (an integer in this section) and third dimension $l>0$ let $J(V',l)$ be the following lower bound for the regular assigned rank. Use two packets $(P,n)=(p_i,n_i),(q_j,n_j)$. For each put
$$
 L_P=\min(P,l),\quad B_P=\max(n,P-\min(3,n-1)),\quad
 k_P=\min(B_P,\lfloor Pn/L_P\rfloor).
$$
Its first $k_P$ private middle coordinates give $L_P$ ranks per coordinate, including at smaller caps. At $k_P+1$ if $k_P<B_P$ the additional rank is $z_P=Pn-k_PL_P$; put $z_P=0$ otherwise. Indeed for any middle width $v\le B_P$ the cluster rank is $\min(P\min(n,v),vl)$: for $v\le n$ this is immediate by full per-label rank (including the ordinary column and using $P\ge n$); for larger widths this is CUBEROOT if $P\ge v+3$, or G49A if $P\ge v+n-1$. Its coefficient-plane witness in the ones kernel proves the required open for the unrestricted embedding. Each width and its smaller projection tests hold simultaneously by openness. These formulas include $P<l$ without treating repeated independent evaluations as filling unused third directions.

If $\sum k_P\ge V'$, allocate up to $k_P$ disjoint private coordinates in descending order of $L_P$ until $V'$ have been used, and take the sum of their ranks. If $\sum k_P<V'$, first take both private allocations and then use the $z_P$. With two free columns use separate columns; with only one use the same column and add $\min(l,\sum z_P)$. This defines $J$. Each residual plane in a shared column is the kernel contribution after projection onto that cluster's private columns, and can be rotated freely by changing its own third coordinates, as in MIX §4. Any lower bounds achieved by these specializations hold generically by minors.

At receiver $g$ write $\ell=\ell_g$, $K=K_g$, and use the sizes
$$
 s=e_i(n_i-r_i),\qquad u=e_j(r_j+1).
$$
Include a size zero as an empty constraint. Define for $0<V'\le K$
$$
 D(V')=\max\left(0,\ V'\ell-\min\left\{
 J(V',\ell)+s+u,\ V'+J(V',\ell-1)+\min(s,u),\
 2V'+J(V',\ell-2)\right\}\right),\qquad D(V')=0\ \ (V'\le0).
$$
This bounds the codimension of the assigned regular and mixed span $H$ after any general middle projection to dimension $V'$. For each subset of the two independent mixed third slots, add the entire middle space there. Projecting away those slots gives the regular lower bound at $\ell$ minus that subset size as third dimension. Use independent representatives for the general $s,u$ vectors in the slots modulo the regular span. This proves the displayed formula, allowing even for caps after projection. A zero-size dummy slot in this count can only weaken the test.

Let $N_0$ be the sum of group sizes in (2). For **each** subset of those groups with total size $m'$ and total reserve $v'$ require
$$
                   D(K-v')\le N_0-m'.                       \tag{3}
$$
The empty subset is included. In fact adjoining to $H$ the selected projected group spans tensored with the entire third space leaves codimension at most $D(K-v')$, by quotienting out their jointly general reserve directions. For the exceptional singleton its one projected vector is used, with a free third factor. For regular groups, the independent-representatives test applies to their whole projected spans times the third space: any witness representatives from such spaces can be replaced by **decomposable** ones, by expanding the nonzero rank minor multilinearly in its columns using that decomposable vectors span each space. Each regular factor can be lifted, and independence of the physical ordered bases can then be imposed by openness. Thus (3) suffices for saturation. The shortcut in the replay is valid: if the empty test passes and each regular group alone gives zero projected deficit from its reserve, every subset containing such a group fills the space. With only the optional singleton, its free projection and third vector supply one more rank whenever needed, since their allowed values are dense in the decomposable cone.

The proof used independent choices only for a single receiver at a time. The actual family for a fixed assignment is irreducible as in §2; the resulting finitely many nonempty rank opens intersect. The actual rank-one perturbations and limits of MIX give the full literal rank.

## 4. Repeated-slot gate

For a second test require **all** $d_i\ge2$, $r_i>0$, and positive $\ell_g$. Now $p_i$ labels form one primary core; $q_i$ whole secondary labels and one genuinely split label are used exactly as in REP §§3–5. Take
$$
 k=\max\left(1,\ \max_g(K_g-\lfloor p_i n_i/\ell_g\rfloor)\right),\qquad
                    i=g-2,\ j=g-3.
$$
It suffices that $p_i\ge2d_i+k$ at every owner and that each receiver satisfy
$$
\begin{gathered}
 p_i\ge K_g+5,\quad p_i-\ell_g\ge3q_j+1,\quad K_g-k>n_i,\\
 2(p_i+1+q_j)\le5(\ell_g-q_j-1),\qquad
 \ell_g\ge q_j+r_j+2,\\
 N_g-p_i-q_j-2-\sigma_g-r_i-q_j(n_i-d_j)\ge k .
\end{gathered}                                                \tag{4}
$$
For clarity on the use of the earlier proof, the first row and the first inequality of the second row give the full local hypotheses of REP §1 through all middle deletions of size at most $k$ and third deletions of size at most $q_j+1$. We have $d_j\in\{n_i-2,n_i-1,n_i\}$ by balance. The physical disjointness and listed-axis minors of REP §3 use only $p_i\ge2d_i+k$ and $M_i+M_{i+3}-b\in[d_i-1,d_i+1]$. These give $M_i\ge d_i+(M_i+M_{i+3}-b)$ and ensure the required inverse-image plane has room for the $d_i-r_i$ directions. Thus the one-receiver freedoms of REP §4 hold. The last inequality of (4) is exactly $\Delta-\Lambda\ge k$ in REP §5; the definition of $k$ gives its (9). In that section's last independent-representatives test the remaining condition is $s'\ell_g-q_j-r_j-1\ge s'$ at $1\le s'\le k$, ensured by the second inequality of the second row of (4). Consequently REP gives the genuine simultaneous rank with these exact gates, without importing the width assumptions of its asymptotic estimates.

## 5. Finite replay and conclusion

The interval $2t<L$ is necessary since $E=\lfloor 5bL/(2L+t)\rfloor>2b$. In the stated window the script a5-gates.js checks every such integer and retains just $E>2b$. The earlier theorem filter is $5\mid R$ or $b\mid R$ (G49B), or $R=\lceil5(2b+t)/4\rceil$ and $b\ge3t+8$ (four consecutive owners). It tries finitely many shifts, accepting a gate only at an explicit success. Failure to find one is not called a defect.

* Earlier proofs: 393,662 triples.
* Mixed test: 1,290,288 further triples.
* Repeated test: 4,318 further triples.
* Neither test selected: 32 triples, with 29 distinct $(5,b,R)$ groups, $b\le77$.

For the last groups the largest remaining $c$ suffices: an onto projection on the third space carries a full tangent sum to a full sum; the finite set of nonzero third factors may be kept nonzero by choosing a general projection. There is no change in $R$ within each group. The printed table after the two count lines must match a5-ranks.tsv exactly.

For each maximal $c$, a5-certs.py specifies all integer labels and proves full rank by elimination modulo $1009$. Put $f=E-L$. Use independent pair products $X_i\otimes Y_i$ (indices from zero) and write the common pair kernel as a matrix $W$ with $E$ columns. Its columns represent bilinear forms on the two axes. Let $C(i)$ be the two-arm contractions of those forms at $X_i,Y_i$. Take the first $c$ third labels to be the standard basis; then conormal slice $i<c$ has coefficient vector in $K_i=\ker C(i)$ of verified dimension $f$. The remaining rows require $C(c+j)$ to kill the indicated combinations of those slices. These are all literal pair and tangent equations, not a generic-rank assumption about the $K_i$.

For 26 cases $f<L$ use the interval chain: give slice $i$ the half-open interval $[if,(i+1)f)$ and let the third vector of label $c+j$ indicate slices intersecting $[jL,(j+1)L)$. Only $\lceil cf/L\rceil\le R-c$ such labels are used; unused rows may have any nonzero third coordinates. At any internal boundary there is at most one crossing slice; if present it was freshly introduced in that block. Carry the preceding solution space by an injective map to that slice. Append the fresh slice kernel bases and take the kernel of the resulting constraint. At an exact boundary require zero nullity, otherwise require injectivity of projection to the last slice's coordinates and carry the resulting map to its coefficient vector forward. These are matrix checks at every step. Induction proves that no solution has been lost, and the terminal boundary gives zero. For the other three cases, $(b,c)=(45,51),(47,53),(55,61)$, use the dense third rows in the replay and verify full column rank of the blocks $z_{c+j,i}C(c+j)K_i$. The blocked elimination uses binary64 only for exact integer arithmetic: with panel size 48, products and sums before reduction have magnitude bounded by $256\cdot1009^2$, well below $2^{53}$. Division by $1009$ before floor cannot change the result (an exact integer quotient or a gap of at least $1/1009$ to the nearest integer, far above rounding error). Each row swap includes the previously stored panel factors. Modular inverses are computed as integers.

All 29 pass at seed 1, total 141,723 compressed columns. These are exact finite certificates, not statistical evidence for larger widths. Full rank modulo the prime proves that an integer minor is nonzero in characteristic zero. In either gate or finite case the literal tangent matrix has integer-polynomial entries of degree two, so a nonzero full minor also gives the required specialization on $\{0,\ldots,2\cdot5bc\}$ by repeated univariate interpolation.

**Integration.** This closes the indicated five-owner window using only the listed inputs. Once combined with the archived $b\le40$, $E\le2b$ and short/diagonal results and the independent low/mixed/repeated strip through $t=b-315$ for $b\ge2600$, it leaves no strict $a=5$ format: for $E>2b$ one has $t<(b+3)/2\le b-315$ there. It makes no unrestricted assertion in other first axes or about formal acceptance.
