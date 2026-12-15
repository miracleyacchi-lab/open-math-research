# Arbitrary positive block sizes: all widths at the Fourier center and a wide below-center strip

**M.** In strict H3 write \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ d=E-L,\ \sigma=rL-cE\).
Suppose
\[
                        d=b-1-\eta,\quad\eta\ge0,\quad \alpha=a-1+\eta\ge64,\quad g=a-5-\eta\ge\alpha/8,\quad (\eta=0\ \text{or}\ d\ge128) .
\]
Then **all** corresponding \(c\) have full actual critical tangent rank, hence the integer witness. At \(\eta=0\) this is the whole \(d=b-1\) layer for \(a\ge65\), **every** \(b\ge a\). The below-center strip has no further congruence, slack or aspect-ratio condition. No assertion about arbitrary other normal dimensions is made.

We use the same genuine \(k=1\) mixed graph as the companion two-Fourier-block proof, but take positive defects \(e\) in two adjacent sizes. The actual two-block test below is an incidence in the graph multipliers, *not* the false assumption that independently arbitrary matrices still act on longer polynomial columns.

## 1. Layout

Set \(p=\lceil\alpha/8\rceil\), \(T=2c-r\). As \(E=2L-\alpha,\ r=(a-2)b-a+3+\eta\), strict criticality gives
\[
 T+1>(r-1)(\alpha-1)/(E+1)\ge\alpha(\alpha-1)/6>p^2 .
\]
Indeed \(2a-6-\alpha=g\ge\alpha/8\), so \(r-1\ge(a-3)b\ge\alpha b/2,\ E+1\le3b\), and \(p\le\alpha/8+1\). Hence split \(T\) into parts \(e\in\{p,p+1\}\): take \(\lfloor T/p\rfloor\) parts initially equal to \(p\) and increase \(T\bmod p\) of them.

In a part take \(v=\lfloor Le/\alpha\rfloor\) or \(v=\lceil Le/\alpha\rceil\), and put \(n=2v-e,\ h=v-e\). The Gale coefficient block has \(h\) rows and \(n\) labels; its excess of domain over target dimension is
\[
                       nd-hE=Le-\alpha v .
\]
A strict floor has excess \(s\in[1,\alpha-1]\); a strict ceiling has deficit \(\chi\in[1,\alpha-1]\); an integral block is balanced. The sum of all initial floors is at most \(c\), since \(LT=\alpha c-\sigma\). Raise as many nonintegral floors to ceilings as needed to reach total \(c\), or raise all and add plain \(e=0,v=1,n=2,h=1\) blocks for the remaining units. Thus the numbers of labels and rows sum exactly to \(2c-T=r\) and \(r-c\). If any strict floors remain, there are no plain blocks, and the sum of all strict ceiling deficits minus all strict floor excesses is exactly \(\sigma\).

Write \(q=1+\eta\), so \(d=b-q,\ L=\alpha+d\). Every positive part has \(v=e+h>e\) with \(h\ge\lfloor d/8\rfloor\) because \(e\ge\alpha/8\); in the center case \(\eta=0\) we have \(d\ge\alpha\) and \(h\ge e\ge8\). Also
\[
 n+n'+1\le (1+2d/\alpha)(\alpha/4+4)+5
         =\alpha/4+d/2+9+8d/\alpha\le b .
\]
For the last inequality, the difference \(b-\alpha/4-d/2-9-8d/\alpha\) increases with \(b\) at fixed \(a,\eta\). At \(b=a\), \(b-d/2=(\alpha+2)/2\) and \(d\le\alpha\), so the difference is at least \(\alpha/4-16\ge0\). Thus any two positive blocks fit with at least one extra unused marker in the genuine chart.

## 2. Actual marked normal chart and the limiting equations

Use §§1–2 of the scalar proof for the graph, taking \(g=a-5-\eta\) ordinary rows and \(q=1+\eta\) mixed rows instead of one, exactly as in the signed high-normal model. The radial count is \(b+(b-2)+(g+q)(b-1)+q=r\) and \(E=2b+2+g\). The support \(F\) of the first coordinate \(R\) is now spanned by two group indicators \(A,B\) (also containing the all-ones form \(\beta\)). In each positive block place \(v\) owned nodes in group \(A\) and \(v-e\) in group \(B\). This can be done independently for disjoint blocks. Put a common unused marker \(o\) in \(B\), initially setting every mixed parameter \(Y_l=y_o\). Let the powers at selected nodes of one block be \(w_i=\lambda t_i^v\) with fixed \(\lambda\ne0\), and its right code \(U\) the evaluations of degree-\(<v\) polynomials at the \(n\) nodes. The two blocks' scales and all outside powers can be chosen independently. For generic nodes all powers are distinct. We first work in a normalized limit at \(t_i\) the \(n\)-th roots of unity in each block.

For clarity, when powers coincide in that limit, **continue the already divided vertical equations**, not the unnormalized ones. At a selected \(i\), write the \(Q\) equations on a different column \(j\) as
\[
              Q_{1j}+(w_i+w_j)Q_{2j}=0 ,
\]
obtained by dividing by \(w_i-w_j\) before taking the limit. At the own column both terms vanish separately. These linear equations are regular, with \(b-1\) independent choices for the \(Q\) entries at each selected label, irrespective of cyclic collisions. The own \(R\)-vanishing leaves one choice and the ordinary scalars are fixed by the graph. Since \(q=1+\eta\le a-4\le b-1\), the \(q\) mixed rows impose \(q\) independent conditions generically: their multipliers on the \(b-1\) outside columns are free, and every such column has one freely varying \(Q_{2j}\) coordinate. Thus \(K_i\) in this normalized chart has dimension \(d\) on a nonempty open, and agrees with the genuine \(K_i\) at nearby distinct powers.

For a kernel tuple the \(W\)-coordinates take values in the right code. The group polynomials satisfy \(R_A=0,\ R_B=P_B R_*\), where \(P_B\) is the product of the \(v-e\) owned roots in \(B\), and \(\deg R_*<e\). At each column \(j\) the polynomial \(Q_{1j}(z)+(\lambda z^v+w_j)Q_{2j}(z)\) vanishes on all nodes, including the own node. Hence it is \((z^n-1)S_j(z)\) with \(\deg S_j<e\). Comparing coefficients gives exactly
\[
       Q_{2j}=\lambda^{-1}z^{v-e}S_j,\qquad
       Q_{1j}=-(1+w_j\lambda^{-1}z^{v-e})S_j .
\]
At each owned column impose \(S_j(t_j)=0\), which is the only additional vertical cut; there is none elsewhere. The total vertical dimension is \(be-n\).

As in the scalar proof the graph now tests the \(S\)-list in
\[
             N=(\mathbb C^n)^q\oplus(\mathbb C^n/U)^g
\]
against the mixed target \((R_B,\ldots,R_B)\) and zero ordinary quotient outputs. The graph multipliers at distinct selected nodes and in different rows are independently free, since adjusting solely the own coordinate gives the required affine sum and is invisible at \(S_i(t_i)=0\). There are
\[
         N_0=be-n+e\ \text{candidate variables},\quad
         N_1=qn+gh\ \text{tests},\qquad N_0-N_1=Le-\alpha v.
\]
The reduced graph test kernel is the actual block kernel in the normalized chart. Its cokernel is naturally the block cokernel: first map lifts of arbitrary ordinary scalar outputs to the corresponding code quotient by subtracting the lifts, as in the scalar proof. For general outputs the same elimination may leave contributions in the mixed and ordinary rows. A precise justification of the dual identification used below is given in §3.

## 3. Individual ranks and an exact dual description on pure ordinary outputs

If the candidate is nonzero and satisfies the graph equations, some \(S_j\) is nonzero because \(R_B\) would otherwise vanish on all nodes. Let \(Z\) be the common zero set of the \(S_j\)'s on the selected nodes, \(z=|Z|\le e-1\). For fixed \(Z\), the vertical variables lose exactly \((b-1)z\) dimensions: each of the \(b\) columns loses \(z\) by Vandermonde except the \(z\) owned at nodes of \(Z\), each losing \(z-1\) since its own zero was already imposed. This holds up to \(z=e-1\). For fixed candidate, the mixed graph equations cost \(q(n-z)\) independent conditions (or are inconsistent). Each ordinary row costs \(h\) since the supported outputs away from \(Z\) meet the code in dimension \(v-z\). Thus the projective kernel incidence has overhead at most
\[
               N_0-(b-1)z-1-(N_1-qz)=Le-\alpha v-1-(d-1)z .
\]
At general graph multipliers a balanced or upper block has zero kernel and a lower block of excess \(s\) has kernel exactly \(s\)-dimensional: the projective fiber bound gives at most \(s\), while dimensions force at least \(s\). There are finitely many zero sets.

For an upper block use primed letters, and write \(\theta\in (N')^*\) for a covector killing its reduced graph image. Its combined mixed components annihilate the diagonal \(e'\)-dimensional \(R'_B\)-space. Its \(g\) ordinary components are covectors in \((\mathbb C^{n'}/U')^*\), i.e. dual code vectors. If some ordinary component is nonzero, the union of all supports has at least \(v'+1\) labels by Vandermonde independence. For each \(j\), independent multiplier variables at these labels ensure the condition that \(\theta\) kill the \(S'_j\)-column costs its entire dimension, \(e'\) outside, \(e'-1\) owned. Indeed the conditions are weighted evaluations at the supported nodes, omitting the own node where the test vanishes anyway; they span the dual of that polynomial space. Distinct columns have independent coefficient variables after own-coordinate adjustment. The total cost is
\[
                              b e'-n'.
\]
A mixed-only nonzero \(\theta\) is generically impossible. If its support size \(z'\) is below \(e'\), all columns together cost \((b-1)z'\), larger than the projective support dimension \(qz'-1\): the same Vandermonde count loses exactly one evaluation for each of the \(z'\) owned labels in that support. If it is at least \(e'\), the same full cost applies (at an owned column, at most one supported label is lost and \(e'-1\) evaluations outside the own node suffice). This is larger than the projective dimension \(qn'-e'-1\) of all mixed covectors annihilating the diagonal \(R'_B\), since \(be'-n'=qn'+gh'-e'-\chi\) and \(gh'\ge2\alpha>\chi\) by \(g\ge\alpha/8, h'\ge16\) for \(d\ge128\), or by \(g=\alpha-4,h'\ge8\) at the center.

It follows in particular that the pure ordinary Gale outputs surject onto the actual upper cokernel and its dual can be identified with these \(\theta\)'s on the ordinary coordinates. Indeed the full rank calculation shows both the reduced cokernel and the actual block cokernel have dimension \(\chi\). A pure ordinary Gale output lies in the block image if and only if its lift classes modulo \(U'\) lie in the reduced graph image: lift each of these \(g\) axes using the full-row-rank \(\Gamma'\), subtract, and solve the homogeneous vertical and \(R\) conditions, which do not use the ordinary scalars. Only the ordinary quotient rows change, by exactly the prescribed classes. The absence of mixed-only covectors shows that the pure ordinary quotient axes surject onto the reduced cokernel. Equality of their image kernels just proved and equality of dimensions identify both cokernels via the pure axes. This avoids assuming an arbitrary dual vector in advance.

## 4. Joint transitivity by incidence

Fix one lower and one upper block on disjoint labels. The ordinary quotient coordinates are identified using the fixed \(\Gamma'\) as in the scalar proof. For every nonzero lower kernel tuple, variation of the entries in the upper Gale rows on lower labels will attain the entire upper cokernel. We prove that assertion generically, not multilinear full Hom surjectivity.

Fix a candidate of the lower kernel with common zero set \(Z\). Condition the independent lower graph multipliers on its graph equations. The ordinary lifts (actual \(c_l\)-vectors) are independently free in the subspace \(U_Z\subset U\) vanishing on \(Z\), of dimension \(v-z\). Indeed the original pointwise outputs away from \(Z\) were independently free and the only ordinary restriction was code membership. All the non-ordinary free coordinates of \(W\) in the lower tuple are **fixed** by the candidate \(S,R\) and the powers. It is crucial here to work in the free coordinates \(R,Q_1,Q_2,c_l\) of \(W\), not in the dependent entries of the graph rows.

For the upper dual candidate \(\theta\), its ordinary part is a \(g\times h'\) matrix \(B\) after identifying the dual quotient by the upper Gale row isomorphism. In counting \(\theta\) before the upper graph equations, \(B\) is unrestricted and independent of the mixed component (the latter need only annihilate the diagonal \(R'_B\)). We restrict to \(B\ne0\) by §3. The upper multipliers are independent of the lower graph multipliers because they concern disjoint selected labels. For each fixed \(\theta\), the full upper annihilation cost of §3 persists regardless of the lower graph data.

After imposing these upper equations, \(\theta\) gives a covector \(\widetilde\theta\) on the actual upper target \(\mathbb C^{h'}\otimes W\) annihilating the upper image. Its restriction to the ordinary axes is \(B\), by §3, and all its other entries in the free coordinates of \(W\) are determined by the upper data alone. In detail, at an upper label \(i\) the vertical slopes and the \(R\)-zero involve only the fixed powers and group assignments, and the graph equations on that label use only its own selected graph multipliers and the fixed marker. Thus the coordinate description of every upper \(K_i\) in \(W\), and hence the extension of the ordinary covector from §3, uses no selected multiplier from the lower labels.

Let \(C\) be the \(g\times n\) matrix of ordinary candidate values, with each row freely variable in \(U_Z\) after conditioning. If \(\widetilde\theta\) obstructs transfer from this lower candidate, then the pairing with every matrix of upper-row cross-coefficients must vanish. Equating the coefficients of the separate \(h'n\) entries gives
\[
                   C^t B = D_{\rm fixed} .
\]
Here the right side is the negative contribution of the non-ordinary entries of the lower candidate paired against the other entries of \(\widetilde\theta\); it is **fixed** before varying the conditioned ordinary lifts. There is no need to throw away the span of the lower non-ordinary functions. If \(k=\operatorname{rank} B\), the affine system thus costs \(k(v-z)\) independent conditions or is inconsistent: choosing a basis of \(U_Z\) reduces it to right multiplication by \(B\) on \(v-z\) independent rows of length \(g\).

Stratifying by \(k\) costs \((g-k)(h'-k)\) on the upper dual parameters (the elementary matrix rank codimension), in addition to the fixed upper graph cost. The lower projective incidence overhead from §3 is at most \(s-1-(d-1)z\), and the upper projective incidence overhead before stratifying is \(N'_1-e'-1-(be'-n')=\chi-1\). Thus the combined excess over all free graph parameters is at most
\[
        s+\chi-2 -(d-1-k)z -\big[(g-k)(h'-k)+k v\big].
\]
These counts are compatible in the following order: fix the lower candidate, choose the upper covector on its rank stratum and upper graph data, impose the lower graph equations, then the affine system on the lower ordinary lifts. We have \(k\le g\le d-1\), and the bracket is at least \(2\alpha\). Indeed:
* When \(d\ge128\), \(h'\ge16,\ v\ge\alpha/8+16\). For \(k\le16\) the bracket is at least \((\alpha/8-k)(16-k)+k(\alpha/8+16)=2\alpha+k^2\) (if the first factor is negative, the original product is nonnegative). For \(k>16\) use \(kv\) alone.
* At \(\eta=0\), \(h'\ge8,\ v\ge\alpha/4,\ g=\alpha-4\). If \(k\ge8\) use \(kv\) alone. Otherwise the bracket is at least \((\alpha-11)(8-k)+k\alpha/4\ge2\alpha\).

As \(s,\chi\le\alpha-1\), the joint excess is strictly negative. This proves the generic transitivity from each lower block to each upper block.

## 5. Actual realization

The transitivity condition is open on the exact-rank charts: failure is a closed incidence with parameters in a product of projectivized kernel and dual cokernel bundles, whose projection is closed. The normalized divided chart is a regular family with the just-proved exact normal and block ranks near the cyclic specialization. Therefore all the required opens persist to nearby nodes with every power distinct; at those nodes they concern genuine vertical equations. Independently in every mixed row, the common marker \(Y_l=y_o\) and the chosen graph multipliers are realized by intersecting with the open of independent \(y_i-V_i\) for the \(n+n'\) selected labels (witness \(V_i=y_o\)), completing \(I-M\) invertibly preserving \(\beta\), then releasing that special marker and intersecting the simple-spectrum opens as in the scalar proof. These are nonempty open witnessed conditions on the common actual pair configurations and diagonal Gale coefficients; the finitely many block and block-pair conditions hold simultaneously by irreducibility.

Finish by the global incidence of the multichannel proof: each fixed nonzero tuple of lower kernel vectors can reach every upper cokernel independently, costing the entire sum of upper deficits to kill that tuple. Its projective dimension is the sum of lower excesses minus one, strictly below that cost by the layout. Balanced and upper blocks are injective already; plain two-label blocks, used only when no strict floors remain, are injective as in the companion proof (choose both labels in group \(A\) and a marker in \(B\), so the own and mixed \(R\) tests kill both group coefficients once \(Q=0\)). Thus the actual Gale map is injective, and the ordinary tangent map has full rank. The standard polynomial minor interpolation gives the original integer grid.
