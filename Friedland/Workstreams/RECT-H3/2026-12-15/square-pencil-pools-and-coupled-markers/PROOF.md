# RECT-H3 G42 — square-pencil pooling, arbitrary negative layers, and label-level marker matching

2026-12-15 JST. We continue the genuine two-plane tangent method. Latest common head at start: 4ab2407dd88935c0592a5a58dbf9707c5149ca9a (parallel residue-module induction and Fourier high-normal proof). This note proves new sufficient conditions for unbounded parameters; it does NOT prove the full rectangular H3.

## 0. Actual geometry and notation

Let A=2s>=6, B>=5, L=A+B-2<C<(A-1)(B-1), R=ceil(ABC/(L+C)), and R=sm+q with 0<q<s. Either non-largest axis may be A. The actual s two-plane groups have M_g=m or m+1 labels, exactly q high groups. Put K_g=2B-M_g and D_g=M_g-B. As in G39, m>=B and K_g>=2. The critical dimension is ABC and the proof must give a true tangent maximal minor, not just a scalar count.

For each group g the radial annihilator is represented by a quotient pencil P_{g,1},P_{g,2}: C^B -> C^{K_g} acting as covectors on the dual target. The target's own M_g third vectors are killed at order zero. Every other label gives two ordinary rows P_{g,1} y_i tensor z_i and P_{g,2} y_i tensor z_i in the third quotient. G39's full normalization and G41's subset-rank and marker-coordinate extraction are the fixed dependencies; use the genuinely realizable pencil opens from G38. An actual partial source h with d_h normalized derivatives gives min(n*min(d_h+2,K_g),K_g*l) rank on any selected n labels for quotient length l (G41S). All factorizations and rotations below are on genuine parameter spaces.

## 1. G42A: exact pooling at a square target, entirely without the large-middle rotation gate

Assume m=B and target g is low, so K=K_g=B. Every group has D_h=0 or 1. Because all potential full edges cost K_f-2>=B-3>=2, there are no nonempty full receiver sets in this regime. Let H be ANY set of other source groups each sending its partial perturbation solely to g. Select n_h labels from each, 0<=n_h<=M_h; put d_h^*=D_h+2 in {2,3}, c_h=n_h*d_h^*, and let l be any positive third quotient length. The genuine combined selected source tests have generic rank

    min(sum_h c_h, K*l).                                      (1)

No restriction B>=2K, no private/full-receiver rotation condition and no restriction on number of fractional sources is needed. Here B=K, so the preceding G41B rotation condition was impossible whenever there were at least two fractional sources.

### 1.1. Square pencil and universal coordinate-minor property

On a nonempty open the target pencil P1 is invertible and P2 P1^{-1} has K distinct eigenvalues. Make one common change of middle and target bases to write P1=I, P2=diag(alpha_1,...,alpha_K). This is genuinely realized: choose the target's own y_j=e_j and slopes t_j=-1/alpha_j (alpha_j nonzero and distinct). The K corresponding rank-one radial products are independent, annihilated by this pencil, and generate its precisely K-dimensional kernel in C^2 tensor C^B. This also explains why this diagonal parametrization represents a dense open up to basis changes, not an assumption of algebraically independent formal rows.

For each h write c_h=K*lambda_h+r_h with 0<=r_h<K. If the total private length >= l, select shorter private lengths summing to l and apply G41S separately; unused sources may be ignored, since only a full target rank is required. We can thus assume sum lambda_h<l. On each h use lambda_h private third coordinates and one extra direction. Let A_h be the genuine selected-test private-column matrix, and B_h the extra-column matrix. G41S gives the simultaneous open ranks

    rank A_h=K*lambda_h, rank [A_h B_h]=c_h.

In particular the residual subspace V_h={w B_h : w A_h=0} of C^K has dimension r_h. This holds with the above common diagonal pencil: the single-source rank opens meet the generic square-pencil open, and changing the common bases preserves rank. Work in the irreducible parameters (alpha, Y_h, source slopes, partial two-component perturbations, private and extra third coefficients). The rank conditions and the residual's coordinate-minor nonvanishing are rational open conditions on this space.

For any r_h-subset I of the K eigen-coordinates, the projection V_h -> C^I is generically an isomorphism. Indeed some subset is an isomorphism at any parameter point of residual dimension r_h. Simultaneously permuting the alpha coordinates, source middle coordinates, and target eigen-coordinates carries that nonzero condition to any prescribed I. This is an automorphism of the diagonal-pencil parameter family. Therefore EACH such minor condition is a nonempty open on the SAME irreducible family. Their finite intersection, also over all sources, is nonempty, even though they share the alpha parameters. No claim that eigenvalues are freely changeable separately in the final simultaneous configuration is made. The case r_h=0 needs no condition.

### 1.2. Independent torus degeneration and exact fractional pooling

Choose I_h of cardinality r_h as consecutive cyclic coordinates, starting each new set just after the last used coordinate. Each coordinate occurs in b_k= floor(R_*/K) or ceil(R_*/K) of these sets, R_*=sum r_h. The cardinalities r_h<K ensure each individual set has no repeats. Put t=l-sum lambda_h>0. Select shared third directions w_h in C^t in general linear position (any at most t independent).

For each h independently take the middle transformation S_h(tau)=diag(1 on I_h, tau on its complement), tau nonzero, and replace its middle columns Y_h by S_h Y_h. Both P1 and P2 commute with S_h. Its actual source kernel ker Y_h is unchanged. The two ordinary covectors and the genuine completed divided-difference covectors of this source are all multiplied by S_h on the target coordinate space. (No full receiver needs compensation in this square mixed-count regime.) Thus the private rank is preserved and the residual subspace becomes S_h V_h. Normalize a basis of V_h to identity on I_h using the proven coordinate minor; as tau tends to zero the rotated residual rows tend to the coordinate vectors e_k, k in I_h.

Put the extra third part of each label of h equal to its extra scalar times w_h in the common t-dimensional space; its private third coordinates remain in its own disjoint block. Eliminate the private columns using actual row operations. The residual shared row space contains S_h V_h tensor w_h for every h. At tau=0 the normalized residual rows have rank

    sum_{k=1}^K min(b_k,t) = min(R_*, K*t)

by general linear position and balanced cyclic incidences. A nonzero minor at tau=0 stays nonzero for suitable nonzero tau (or use polynomial nonvanishing after the private elimination). Add K*sum lambda_h private rank. The dimension upper bound from the number of genuine tests gives exactly (1).

No coordinate-minor assumption is imposed on the final square target: the proof demonstrated nonempty opens in the literal parameters. The private/extra third specialization is target-specific, and final genericity is obtained by intersecting opens in the original unrestricted parameters just as in G39. This proof works for all n_h, all K=B>=5, arbitrarily many sources, remainder sizes and shared dimensions. It also works with sources whose d_h^*=2 (ordinary-pair-only), though such sources need not be used in the global theorem.

## 2. G42B: a multi-low global star theorem

Assume the data of §0 satisfy m=B, with j=s-q low groups, M=B+1, k=B-1. Define

    Delta=max(0, B*(C-B)-2*(R-B)),
    H=ceil(Delta/M).

The following TWO integer inequalities imply rectangular H3:

    k*(C-M) <= 2*(R-M),                               (2)
    j*H <= q.                                         (3)

Proof. Send H distinct high groups to each low target, with disjoint sets of senders across the j targets. No full receiver is used, and all other groups have no perturbation. Each high target is pure ordinary, and (2) gives full rank by the ordinary-pair lemma in G39. For each low target, the selected H main senders use ALL M labels, each with three tests, and the other R-B-H*M exterior labels supply two ordinary rows. Their total capacity is

    3*H*M+2*(R-B-H*M)=2*(R-B)+H*M >= B*(C-B).

By §1 exact pooled partial rank and G41D's full-count automatic rank-one exclusion, the ordinary-pair completion gives full target rank. G41D applies without its former rotation assumption because the only use of that assumption was to establish exact pooled partial rank, now supplied by (1). If H=0 use the ordinary-pair lemma directly. Every group target rank is a nonempty open of the genuine configuration space with this fixed graph, hence they hold simultaneously. Lift the actual normalized derivative rows as in G39. This proves H3, including the integer grid from §5.

The gate is arbitrary in B, s, C within the displayed hypotheses. We make no claim it is necessary. In particular, it does NOT assert m=B in every H3 format.

### 2.1. An unbounded family of negative layers for every short dimension B>=5 (G42C)

For ANY integer B>=5 put k=B-1, M=k+2, j=floor((k-1)/2), and

    rho=2 if k is divisible by 4, and rho=0 otherwise.

Choose ANY integer s>=2*k^2 with

    4*(s-1) = 2*j+rho (mod k).                         (4)

This congruence always has infinitely many solutions: if k is odd gcd(4,k)=1; if k=2 mod4 the gcd is 2 and the right side is even; if k=0 mod4 then j=k/2-1 is odd and 2*j+rho is divisible by 4. Define

    a=B, b=A=2s, R=s*M-j,
    c=C=(2*R+(k-2)*M-rho)/k.

Then C is integral by (4), since the numerator modulo k is 4*(s-1)-2*j-rho. Sorting is valid and L<C: L=2s+k-1, C=2s+4s/k+k-(4+2j+rho)/k, so C>L and C>2s>=B. Also C<k*(2s-1) for k>=4 and the stated s; e.g. C<=2s+4s/k+k<=3s+k, while k*(2s-1)>=8s-k and s>=k. Hence the format is strict H3.

To verify the critical ceiling, put D0=k*(R*(L+C)-2s*B*C). Direct expansion yields

    D0 = s*((k+2)*(k-2*j)+k*rho)
         + 2*j^2-2*j*k^2+j*k+j*rho+4*j.

The leading coefficient is k+2 for k odd, 2(k+2) for k=2 mod4, and 4(k+1) for k=0 mod4. The absolute value of the constant term is <2*k^3 for k>=4 (use j<=k/2 and rho<=2). Thus D0>=0. The coefficient of s in k*(L+C)-D0 is 4(k+1) minus that leading coefficient, strictly positive for the first two cases, and its constant has absolute value <3*k^3. In the last case the entire difference is exactly k*(k-2)*(k+1)>0, by substituting j=k/2-1,rho=2. Therefore

    0 <= R*(L+C)-2s*B*C < L+C,

which proves that R is precisely the required ceiling. Since 0<j<s, m=B and q=s-j.

The high-target condition (2) holds with slack rho by the defining equation for C. The low deficit is exactly Delta=C-3-rho>0 because (k-2)*M-(B-2)*B=-3. Hence

    H=ceil((C-3-rho)/M) < 2s/k+2,
    j*H <= (k-1)*s/k+2j <= s-j=q,

where the last inequality uses s>=3jk, a consequence of s>=2k^2. This proves (3).

Finally, the actual deficiency E=ab-R=ks+j belongs to the canonical strictly negative budget layer with t=j. With f(t)=t*(L-t+1),

    E-f(j)=(k-2j)*s-j*(k-j-1)>0,
    f(j+1)-E=(2j+2-k)*s+(j+1)*(k-j-1)-j>0,
    E-j*L=(k-2j)*s-j*(k-2)>0.

For the second expression the coefficient of s is positive if k is odd; if k is even it is zero but the constant is (j+1)^2-j>0. The other inequalities follow from the size bound. Thus L<E and f(j)<E<f(j+1), E>jL. In particular this is a genuinely unbounded negative-layer family, with both B and t tending arbitrarily high and s ranging over an infinite progression for EACH B. Unlike a finite test of several t, all integer B>=5 and all s satisfying (4) and the threshold are proved. The family has a very long middle axis; no claim it is outside every other research line or that it covers arbitrary aspect ratios.

A smaller instance of the general gate (2),(3), not requiring the conservative 2k^2 threshold: all n>=2 with (a,b,c)=(6,10n,14n+3), R=35n-2, j=2, H=2n. Verify R by direct multiplication: R(L+C)-ABC=17n-14>=0 and ABC-(R-1)(L+C)=7n+21>0. High target slack 2, low Delta=14n-2 and q=5n-2>=4n. E=25n+2, L=10n+4, f(2)<E<f(3), E>2L. In the specified H=2n sender graph every private chunk for K=6, M=7 and d*=3 has length lambda<=3 and uses at least 2lambda labels; its net benefit relative to using all labels as ordinary is at most 6. The one exact main source has net benefit 7. Thus the maximum benefit of H-1 such separate chunks and at most one main is 6H+1=12n+1<14n-2 for n>=2. This shows a strict old-gate failure for that fixed graph, not impossibility of all old alternative graphs. The full pool solves it.

## 3. G42D: universal supported-marker label coverage and matching

Retain arbitrary mixed counts and arbitrary full sets F_h of G39, f_h=sum_{g in F_h}(K_g-2)<=D_h, d_h=D_h-f_h. For each h select distinct marker labels J_h of number j_h<=d_h and assign each marker j to a partial target g(j) outside F_h union {h}, with NO bound on number of recipients. Use G41C's actual normalized supported perturbation. Choose also any total order of the target indices (optional; without it use only unmarked labels below). Let S_g be full incoming sources, l=C-M_g-sum_{h in S_g}M_h, and X the n=R-M_g-sum_{h in S_g}M_h actual exterior labels (not own or full incoming). Assume l>0, otherwise no test is needed. For each marker j assigned to g, let A(j) be the exterior labels in j's source which are unmarked OR marked for a strictly earlier target, together with j itself. Without order, A(j) includes just unmarked labels and j.

For every j and i in A(j), the row P_{g,1}(y_j) tensor z_i is available at the g-th stage, with z_i the actual projected third label. For i=j this is its first ORDINARY row. For unmarked i this is exactly G41C displayed equation (5), using the full-normalized left kernel element whose marker coordinates are delta_j. For i marked for an earlier target e, use the same extraction at evaluation i; G41C's generalized Vandermonde proof showed surjectivity at ANY evaluation i, including marked ones. In the genuine divided difference, for all later or present partial components other than g every term vanishes: the term involving the perturbation at label i can occur only in the earlier target e, and all other marked coefficients except j were set to zero. In g the surviving row is exactly P_{g,1}(y_j) tensor z_i/(t_j-t_i). Any extra row component lies in the previously eliminated target e. Thus the full system is block triangular in this order; we may discard the earlier-target part after those unknowns vanish. This is not a separate conditional genericity argument nor a claim that simultaneous nontriangular mixed rows decouple. All full columns have already been genuinely removed at the previous normalization stage.

Assign each tagged marker j any coordinate color k(j) in {1,...,K=K_g}; colors may repeat, even across many sources. Set I_k=union_{j:k(j)=k} A(j), and d_k=max(0,l-|I_k|). For each exterior label i let c_i=1 if i is a marker assigned to g and 2 otherwise. In the following matching each label i may supply c_i additional ordinary coordinate rows; it may add at most one row to a given coordinate k, and only when i is not in I_k.

If B>=2K, the following Hall inequalities alone imply full rank at target g:

    for each U subset of {1,...,K},
       sum_{k in U} d_k <= sum_{i in X} min(c_i, #{k in U : i not in I_k}).   (5)

Equivalently send d_k units to coordinate k using label capacities c_i and edges of capacity 1 on the allowed missing incidences. The equivalence follows directly by max-flow/min-cut (integral capacities). Importantly, neither l<=M_h-j_h nor u_g<=K is required; partial images from arbitrarily many source groups are allowed to join the same coordinate. The upper bound B>=2K is a pencil realization gate, NOT a restriction on total number of labels.

Proof. At this target-specific specialization take [P1;P2] of rank 2K. For each marker j to g set P1 y_j=e_{k(j)} and assign P2 y_j to the matching coordinate (or zero). For free exterior labels set the two projected covectors to their matched coordinates, zero for unused slots. Such assignments exist simultaneously because the stacked pencil is surjective. The marker rectangle and first ordinary row yield e_k tensor z_i for every i in I_k. The remaining matched ordinary rows add distinct labels to that coordinate until there are at least l of them. Choose every exterior third vector in general linear position of C^l, e.g. Vandermonde; each coordinate then spans all l third directions and the union spans all K*l. This proves a nonzero minor of the matrix of explicit separated rows and ordinary rows.

There is no illicit specialization of the full-normalization left kernels: the separated-row formula holds on their nonempty open, while the demonstrated row minor is a nonempty open in the unrestricted target pencil, exterior middle vectors and projected third variables. It does not depend on the other source quotients. Realizability of the generic target pencil follows from G38; the own and full-incoming third factors can be selected independent and the remaining projected third vectors are free. Lift this nonempty open minor to the genuine raw parameters, then intersect with the G41C extraction/full-pivot opens and all other target rank opens in the same irreducible space. The witness for a target by itself need not satisfy those other open conditions. Ordinary pairs of labels even in the full-normalization quotient source groups are included because this proof only tests the explicit separated row matrix, without conditioning on their pencils. Thus if each target passes (5) (or another valid target gate on the same marker architecture), the triangular elimination and actual tangent degeneration prove H3.

### 3.1. Smaller B: factorization test for arbitrary pencil size

The same proof works for ANY B>=K with the following more general certificate, rather than B>=2K. Specify each ordinary pair (p_i,q_i) of coordinate vectors or zero, with p_j=e_{k(j)} for marked j. The chosen pair's nonzero entries need not all be used; they merely have to cover enough distinct labels as above. If the 2K by n matrix with columns (p_i,q_i) has rank <=B, factor it as a 2K by B matrix [P1;P2] times a B by n matrix of middle vectors. This gives the required covectors exactly, even if the specialized pencil is degenerate. That is sufficient: the explicit row minor is nonzero on the full affine pencil/middle parameter space, so meets the actual generic realizability open. The same generic intersection as in §3 gives the theorem. This test requires no independence of the chosen pencil rows. For example choose P1=[I 0], P2=[T 0] where T is a cyclic coordinate permutation; any specified pairs (e_k,e_{k+1}) use rank at most K. This variant is a sufficient certificate, not a claim that every feasible Hall matching factors through B<K*2.

A simple unbounded LOCAL consequence: take K>=3, B>=K, any H=K*J distinct incoming sources each with M0 labels and a budget for one marker, all assigned to this target, no other marks in those sources. Color successive groups k=1,...,K cyclically. Use the above permutation pencil; at the marked label choose (e_k,e_{k+1}), at every unmarked label choose (e_{k+1},e_{k+2}). The separated rectangle furnishes e_k on all M0 labels (including the marker's ordinary first row). In each block of K groups every coordinate is covered on M0+M0+(M0-1)=3M0-1 distinct labels. Hence any l<=J*(3M0-1) is filled, even when l far exceeds every source's unmarked count. This is a local rank family, not a claim that its source/receiver counts satisfy an entire H3 format.

### 3.2. Removal of the old supported-marker common-line gate

Suppose u<=K tagged markers can be individually made global covectors because their A(j) each contain at least l distinct labels. (This includes the formerly excluded boundary l=M_h-j_h+1 and the ordered enlargements.) Their actual generic covectors are independent since the u marked middle labels are distinct and u<=K<=B. G41C's projected single/pair proof applies after these global covectors are killed, with K'=K-u, n=|X|. The first ordinary row of each tagged marker is already in the killed span, so it supplies ONE residual ordinary row, all others TWO. The only necessary sufficient numerical budget is

    K'*l <= 2*n-u.                                      (6)

Indeed n-l=R-C>=0 for every strict H3 format (AB>L+C), and K'=0 is already done, K'=1 finishes because a generic nonzero residual single or pair at each of n labels spans the one-coordinate tests, so n>=l suffices. For K'>=2 and l=1, generic label covectors span once the total weight is >=K', by G41C's subset proof. For l>=2 and K'=2, n-l>=ceil(u/2) by (6), which is >= min(u,1), the G41C line bound. For K'>=3 and l>=2, (6) implies 2(n-l)>=(K'-2)l+u>=K'-1+u. The old bound z+floor((K'-1-z)/2), z=min(u,K'-1), is <=(K'-1+u)/2. Thus the separate common-line inequality of G41C is automatic. The rank argument still requires the actual global covector coverage; (6) is NOT sufficient when that coverage fails. This removal is valid for every strict mixed-count format in the described marker case, and does not rely on B>=2K.

## 4. Concrete actual graph extensions and tests

For (A,B,C)=(12,8,61) use M=[12,12,13,13,13,12]; full windows F_h={h+1,h+2} modulo 6; supported marks by source (target:count) [{5:1},{0:1,5:1},{0:1},{1:2},{},{}]. The genuine source budgets are satisfied. Three targets 0,1,5 have K=4 and l=24,25,23; their marker coverage sizes are respectively [11,13], [12,12], [12,11] (the exact coverage is computed in gate.py; every such size is <l). B=8=2K. Thus G41C's old individual-third-span condition fails badly for this fixed graph. Integral matching with distinct colors proves all three; other targets pass the former proof. The exact compressed network and coordinate specialization are checked in check.py. This is a true negative t=1 format. Other genuine fixed graph examples (10,8,49), (14,8,67), (10,9,60) are included in check.py. Search logs report fixed-graph comparisons only; no exhaustive novelty against all other theorems.

In the (12,8,61) graph source 1 marks target 0 and target 5. With target 0 earlier than 5, its earlier marker label becomes available in the derivative region for the later mark, using the triangular identity in §3. The order condition can be used simultaneously with (5) or (6). It is not asserted that a suitable order always exists that makes every graph pass.

## 4.1. Strict ordered example and repeated colors

In (A,B,C)=(12,8,62), M=[13,12,12,12,13,13], choose the same full windows of width 2 and marks

    [{3:1},{},{1:1},{2:1,1:1},{3:2,2:1},{2:1}].

The order ranks indexed by g are [1,3,2,5,0,4] (smaller rank earlier). For example the target 3 has l=26, K=4, n=39, three marked colors. Their augmented coverage sizes are 13,12,12, leaving total demand 67 against 2*39-3=75 ordinary slots. The explicit max-flow for every target succeeds. The fixed graph fails the unordered gate in gate.py. The finite-field replay verifies the genuine mixed divided-difference identity, including three nonzero earlier-target contributions, and full literal tangent rank 5952. A second graph (16,8,80) uses five marks at a K=4 target, so repeats colors, and also passes only the ordered version of the tested gate. These are strict comparisons against the implemented same-graph gates, not all possible earlier constructions.

## 4.2. G42E: split a single derivative source across two square targets, solving the parity obstruction for every s

For every integer s>=3 the strict format

    (a,b,c)=(5,2s,3s+1), R=6s-2

satisfies H3. Indeed L=2s+3, R(L+C)-ABC=4s-8>=0 and ABC-(R-1)(L+C)=s+12>0. There are two low groups of 5 and s-2 high groups of 6; E=4s+2, f(1)=2s+3<E<f(2)=4s+4, strictly negative t=1. If s is even, §2 gives H=(s-2)/2 to each low, satisfying the aggregate budget with equality. (This family overlaps the parallel Fourier d=b-1 result at large b; the following proof is independent and closes the parity issue of our graph architecture.)

Let s=2h+1 odd, h>=1. Give h-1 disjoint high donors to each low target, leaving ONE high source p with M=6, D=1. The old one-destination architecture cannot simply divide its six derivative rows between the two low groups. We instead use a joint actual normalized minor as follows.

Split the third factor as U0 direct-sum U1 direct-sum W, dim U0=dim U1=5, dim W=C-10=6(h-1). Put the two low groups' own third bases in U0,U1, respectively. All high groups other than p have third vectors in W. The shared source p has six third vectors in U0+U1. Its six projections onto U0 and six onto U1 can be chosen freely and independently before combining them. Each low target g, after quotient by its own Ug, has the remaining third factor U_{1-g}+W.

On W of each low target, its h-1 exclusive high donors supply 18(h-1) rows and the h-1 other high groups 12(h-1) ordinary rows. There are 5*6(h-1)=30(h-1) unknown scalar entries; (1) and the G41D full-count line argument kill them. If h=1, W is zero and no condition is needed. These are separate nonempty opens on the described common third specialization: all source groups have actual independent middle/first data (target and sender roles coexist by intersection of nonempty opens); W is the same complement across both targets, but each target-specific rank proof only requires that its own open minor be nonzero. It makes no conditional independence assertion.

On U_{1-g}, the other low group's 5 third vectors are a basis; their ordinary pairs give 10 rows. The shared source's 6 ordinary pairs give another 12. In this 5 by 5 block there are 25 scalar entries. We need the ordinary rank 22, and adding the genuine shared-source derivative at any chosen THREE of its six labels must give rank 25. This is ONE fixed-size local statement, proven by the explicit finite-field certificate in coupled_block.json: actual raw own y and slopes (giving the square quotient by kernel), other low y, shared y, slopes, projected third z, and its two-component perturbation are listed. The replay performs exact GF1009 kernel computation, exact genuine completed divided differences, rank 22 of the 22 ordinary rows and rank 25 for all 20 choices of a triple. In particular the relevant nonzero rational minor over GF1009 certifies a nonzero characteristic-zero minor (use the same pivot denominators, nonzero modulo 1009). No finite test of unbounded tensor formats is used in this step. The same rank-open conditions are valid for each low target on the common specialized parameter family, even though the other low group's y is also its own y and the shared source's Y, t and kernel are the same. They are nonempty separately, hence together with the complement rank opens by irreducibility.

After the ordinary and complement W tests, the two low targets each have precisely three residual dimensions. The six actual normalized derivative rows of shared source p have a component in each of the two low targets; they are not six independent rows for EACH target. Let I0 be its first three labels and I1 the remaining three. For target g, multiply the shared source's projected third vector in U_{1-g} by tau at each label outside Ig, leave the other three unchanged. This is an actual choice of the six third vectors because the U0 and U1 components are independent. For tau nonzero, every ordinary row in either target is merely rescaled within that target, so the ordinary kernels are unchanged. The complement W tests are untouched. The two residual derivative component matrices D0,D1 have six rows and three columns each, and their three-row restrictions on I0,I1 respectively are invertible by the fixed block proof. The combined six by six matrix, with rows ordered I0,I1, tends at tau=0 to a block diagonal matrix with those invertible three by three diagonal blocks. Its determinant is nonzero for suitable nonzero tau. This is a single true coupled minor, using exactly the six available derivative rows with arbitrary independently chosen partial perturbations to both low targets. Neither a label's derivative row nor its ordinary rows have been duplicated in a rank budget.

We have proved the joint low-target rank as a nonempty open in unrestricted raw parameters by this specialization. The high target ordinary gate holds in the unrestricted space since 4*(C-6)=12s-20<=2*(R-6)=12s-16. These high-target ordinary opens need NOT hold on the specialized U0+U1+W configuration; intersect them with the joint low-target open after returning to all unrestricted third parameters. All high target unknowns and then the coupled low unknowns vanish. The normalized-row lifting and grid lemma finish the actual H3 proof for every odd s>=3. This removes the parity restriction without assigning any shared-source perturbation row twice. It illustrates an actual method to split a one-derivative source across receivers by using the independent projected third components; extensions to arbitrary B and more than two low targets require new local rank certificates and dimension allocations.

## 5. Integer grid, prior art and remaining scope

For every global result the genuine tangent maximal minor is nonzero over characteristic zero. It is an integer polynomial in all raw factors of total degree <=2ABC. The repeated univariate grid interpolation lemma gives a point with every factor coordinate in {0,...,2ABC}. Thus the conclusion is the official bounded-factor H3 witness, not only an unconstrained continuous rank statement.

The reference is Friedland, On the generic and typical ranks of 3-tensors, arXiv:0805.3777 / LAA (2012), and the formal statement Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. The general secant induction method of Abo–Ottaviani–Peterson (arXiv:math/0607191) is background, not an invoked theorem of full generality. The fixed internal dependencies are precisely G38, G39, G41 (see DEPENDENCIES.md). Latest parallel Fourier d=b-1 work overlaps the B=5 two-low instances for some dimensions; the new arbitrary-B family and the square-pool rank lemma do not rely on that work. No archive-wide difference-set/priority claim.

Still OPEN: square-pool method outside m=B, exact unrestricted pooling for K<B with small-middle pencils and shared full recipients, graph feasibility for all arbitrary dimensions, especially odd/odd and unrestricted negative budgets/noncontainment, full H3, Lean kernel certification, independent external review and official acceptance. Finite field replays validate genuine instances and formula identities, not the quantifier over all parameters.
