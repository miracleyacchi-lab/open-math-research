# Arbitrary positive block sizes: additive-width closure at d=b−1

**M.** In strict H3 write \(\alpha=a-1,\ L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ d=E-L,\ \sigma=rL-cE\).
Suppose
\[
                        \alpha\ge64,\qquad b\ge a+136,\qquad d=b-1 .
\]
Then **all** corresponding \(c\) have full actual critical tangent rank, hence the integer witness. This is an additive width threshold, without congruence, slack or aspect-ratio conditions. The constant 136 is chosen for transparent estimates. No assertion about arbitrary other normal dimensions is made.

We use the same genuine \(k=1\) mixed graph as the companion two-Fourier-block proof, but take positive defects \(e\) in two adjacent sizes. The actual two-block test below is an incidence in the graph multipliers, *not* the false assumption that independently arbitrary matrices still act on longer polynomial columns.

## 1. Layout

Set \(p=\lceil\alpha/8\rceil\), \(T=2c-r\). As \(E=2L-\alpha,\ r=(\alpha-1)b-\alpha+2\), strict criticality gives
\[
 T+1>(r-1)(\alpha-1)/(E+1)\ge(\alpha-2)(\alpha-1)/3>p^2 .
\]
Indeed \(r-1\ge(\alpha-2)b,\ E+1\le3b\), and \(p\le\alpha/8+1\). Hence split \(T\) into parts \(e\in\{p,p+1\}\): take \(\lfloor T/p\rfloor\) parts initially equal to \(p\) and increase \(T\bmod p\) of them.

In a part take \(v=\lfloor Le/\alpha\rfloor\) or \(v=\lceil Le/\alpha\rceil\), and put \(n=2v-e,\ h=v-e\). The Gale coefficient block has \(h\) rows and \(n\) labels; its excess of domain over target dimension is
\[
                       nd-hE=Le-\alpha v .
\]
A strict floor has excess \(s\in[1,\alpha-1]\); a strict ceiling has deficit \(\chi\in[1,\alpha-1]\); an integral block is balanced. The sum of all initial floors is at most \(c\), since \(LT=\alpha c-\sigma\). Raise as many nonintegral floors to ceilings as needed to reach total \(c\), or raise all and add plain \(e=0,v=1,n=2,h=1\) blocks for the remaining units. Thus the numbers of labels and rows sum exactly to \(2c-T=r\) and \(r-c\). If any strict floors remain, there are no plain blocks, and the sum of all strict ceiling deficits minus all strict floor excesses is exactly \(\sigma\).

For positive parts \(v\ge2e+17\) since \(L=2\alpha+b-a\) and \(e\ge\alpha/8\). Any two such blocks with sizes \(n,n'\) fit, with at least one additional outside coordinate, in the \(b\)-coordinate chart:
\[
 n+n'+1\le (2b/\alpha+1)(\alpha/4+4)+5
          \le (1/2+8/\alpha)b+\alpha/4+9 < b.
\]
Here \(2L/\alpha-1\le 2b/\alpha+1\) and \(\alpha\ge64,\ b\ge a+136\).

## 2. Actual marked normal chart and the limiting equations

Use §§1–2 of the scalar proof for the graph, taking \(g=a-5=\alpha-4\) ordinary rows and one mixed row. The support \(F\) of the first coordinate \(R\) is now spanned by two group indicators \(A,B\) (also containing the all-ones form \(\beta\)). In each positive block place \(v\) owned nodes in group \(A\) and \(v-e\) in group \(B\). This can be done independently for disjoint blocks. Put a common unused marker \(o\) in \(B\), initially setting the mixed parameter \(Y=y_o\). Let the powers at selected nodes of one block be \(w_i=\lambda t_i^v\) with fixed \(\lambda\ne0\), and its right code \(U\) the evaluations of degree-\(<v\) polynomials at the \(n\) nodes. The two blocks' scales and all outside powers can be chosen independently. For generic nodes all powers are distinct. We first work in a normalized limit at \(t_i\) the \(n\)-th roots of unity in each block.

For clarity, when powers coincide in that limit, **continue the already divided vertical equations**, not the unnormalized ones. At a selected \(i\), write the \(Q\) equations on a different column \(j\) as
\[
              Q_{1j}+(w_i+w_j)Q_{2j}=0 ,
\]
obtained by dividing by \(w_i-w_j\) before taking the limit. At the own column both terms vanish separately. These linear equations are regular, with \(b-1\) independent choices for the \(Q\) entries at each selected label, irrespective of cyclic collisions. The own \(R\)-vanishing leaves one choice and the ordinary scalars are fixed by the graph. The mixed row removes one dimension generically: for \(i\in A\) it fixes \(R_B\), and for \(i\in B\) a freely nonzero outside multiplier tests \(Q_{2j}\). Thus \(K_i\) in this normalized chart has dimension \(d\) on a nonempty open, and agrees with the genuine \(K_i\) at nearby distinct powers.

For a kernel tuple the \(W\)-coordinates take values in the right code. The group polynomials satisfy \(R_A=0,\ R_B=P_B R_*\), where \(P_B\) is the product of the \(v-e\) owned roots in \(B\), and \(\deg R_*<e\). At each column \(j\) the polynomial \(Q_{1j}(z)+(\lambda z^v+w_j)Q_{2j}(z)\) vanishes on all nodes, including the own node. Hence it is \((z^n-1)S_j(z)\) with \(\deg S_j<e\). Comparing coefficients gives exactly
\[
       Q_{2j}=\lambda^{-1}z^{v-e}S_j,\qquad
       Q_{1j}=-(1+w_j\lambda^{-1}z^{v-e})S_j .
\]
At each owned column impose \(S_j(t_j)=0\), which is the only additional vertical cut; there is none elsewhere. The total vertical dimension is \(be-n\).

As in the scalar proof the graph now tests the \(S\)-list in
\[
             N=\mathbb C^n\oplus(\mathbb C^n/U)^g
\]
against the mixed target \(R_B\) and zero ordinary quotient outputs. The graph multipliers at distinct selected nodes and in different rows are independently free, since adjusting solely the own coordinate gives the required affine sum and is invisible at \(S_i(t_i)=0\). There are
\[
         N_0=be-n+e\ \text{candidate variables},\quad
         N_1=n+gh\ \text{tests},\qquad N_0-N_1=Le-\alpha v.
\]
The reduced graph test kernel is the actual block kernel in the normalized chart. Its cokernel is naturally the block cokernel: first map lifts of arbitrary ordinary scalar outputs to the corresponding code quotient by subtracting the lifts, as in the scalar proof. For general outputs the same elimination may leave contributions in the mixed and ordinary rows. A precise justification of the dual identification used below is given in §3.

## 3. Individual ranks and an exact dual description on pure ordinary outputs

If the candidate is nonzero and satisfies the graph equations, some \(S_j\) is nonzero because \(R_B\) would otherwise vanish on all nodes. Let \(Z\) be the common zero set of the \(S_j\)'s on the selected nodes, \(z=|Z|\le e-1\). For fixed \(Z\), even one outside column loses \(z\) dimensions by Vandermonde. For fixed candidate, the mixed graph equation costs \(n-z\) independent conditions (or is inconsistent). Each ordinary row costs \(h\) since the supported outputs away from \(Z\) meet the code in dimension \(v-z\). Thus the projective kernel incidence has overhead at most
\[
               N_0-z-1-(N_1-z)=Le-\alpha v-1 .
\]
At general graph multipliers a balanced or upper block has zero kernel and a lower block of excess \(s\) has kernel exactly \(s\)-dimensional: the projective fiber bound gives at most \(s\), while dimensions force at least \(s\). There are finitely many zero sets.

For an upper block use primed letters, and write \(\theta\in (N')^*\) for a covector killing its reduced graph image. Its mixed component annihilates the \(e'\)-dimensional \(R'_B\)-space. Its \(g\) ordinary components are covectors in \((\mathbb C^{n'}/U')^*\), i.e. dual code vectors. If some ordinary component is nonzero, the union of all supports has at least \(v'+1\) labels by Vandermonde independence. For each \(j\), independent multiplier variables at these labels ensure the condition that \(\theta\) kill the \(S'_j\)-column costs its entire dimension, \(e'\) outside, \(e'-1\) owned. Indeed the conditions are weighted evaluations at the supported nodes, omitting the own node where the test vanishes anyway; they span the dual of that polynomial space. Distinct columns have independent coefficient variables after own-coordinate adjustment. The total cost is
\[
                              b e'-n'.
\]
A mixed-only nonzero \(\theta\) is generically impossible. If its support size \(z'\) is below \(e'\), even one outside column costs \(z'\), larger than the projective support dimension \(z'-1\). If it is at least \(e'\), the same full cost applies (at an owned column, at most one supported label is lost and \(e'-1\) evaluations outside the own node suffice). This is larger than the projective dimension \(n'-e'-1\) of all mixed covectors annihilating \(R'_B\), since \(e'\ge2\) and \(b>n'\).

It follows in particular that the pure ordinary Gale outputs surject onto the actual upper cokernel and its dual can be identified with these \(\theta\)'s on the ordinary coordinates. Indeed the full rank calculation shows both the reduced cokernel and the actual block cokernel have dimension \(\chi\). A pure ordinary Gale output lies in the block image if and only if its lift classes modulo \(U'\) lie in the reduced graph image: lift each of these \(g\) axes using the full-row-rank \(\Gamma'\), subtract, and solve the homogeneous vertical and \(R\) conditions, which do not use the ordinary scalars. Only the ordinary quotient rows change, by exactly the prescribed classes. The absence of mixed-only covectors shows that the pure ordinary quotient axes surject onto the reduced cokernel. Equality of their image kernels just proved and equality of dimensions identify both cokernels via the pure axes. This avoids assuming an arbitrary dual vector in advance.

## 4. Joint transitivity by incidence

Fix one lower and one upper block on disjoint labels. The ordinary quotient coordinates are identified using the fixed \(\Gamma'\) as in the scalar proof. For every nonzero lower kernel tuple, variation of the entries in the upper Gale rows on lower labels will attain the entire upper cokernel. We prove that assertion generically, not multilinear full Hom surjectivity.

Fix a candidate of the lower kernel with common zero set \(Z\). Condition the independent lower graph multipliers on its graph equations. The ordinary lifts (actual \(c_l\)-vectors) are now independently free in the subspace of \(U\) vanishing on \(Z\), of dimension \(v-z\): the original pointwise outputs away from \(Z\) were independently free and the only restriction was code membership. Every non-ordinary coordinate of this candidate lies in the span of the \(S_j\), their multiples by \(z_{\rm var}^{\,v-e}\), and the single polynomial \(R_B\); here \(z_{\rm var}\) is the polynomial variable. Since all \(S_j\) have the \(z\) common zeros this span has dimension at most \(2(e-z)+1\). Thus projecting the ordinary lifts off that span retains at least
\[
                   v-z-2(e-z)-1\ge v-2e-1\ge16
\]
independent directions. Choose a 16-dimensional quotient of the surviving space. This can be done on finitely many rank charts using only the fixed candidate and nodes; equivalently choose 16 linear functionals on the label lists killing the non-ordinary span and independent on the supported code. Accordingly, after conditioning, the projected ordinary coordinates form a freely variable \(g\times16\) matrix \(D\).

For the upper dual candidate \(\theta\), its ordinary part is a \(g\times h'\) matrix \(B\). In counting possible \(\theta\)'s before testing the upper graph columns, \(B\) is unrestricted and independent of the mixed component (the latter need only kill \(R'_B\)). We may restrict to \(B\ne0\) by §3. The upper and lower graph multipliers are independent because they concern disjoint selected labels. For each fixed \(\theta\) the full upper annihilation cost in §3 persists regardless of the lower graph data.

If \(\theta\) obstructs the transfer from this lower candidate, then \(D^t B=0\). Indeed one may apply independent linear combinations of the 16 coefficient functionals to the lower labels in each upper row. Such cross-coefficients yield pure ordinary outputs and the fixed inverse quotient isomorphism allows every \(16\times h'\) coefficient array. Pairing with \(\theta\) gives the matrix of coefficients \(D^t B\).

For rank \(k\) of \(D\), the extra codimension in the joint parameters \(D,B\) is therefore at least
\[
                  (g-k)(16-k)+k h'\ge2\alpha .
\]
Here \(g=\alpha-4,\ h'\ge\alpha/8+17\). For \(k=0\) the claim is immediate. For \(1\le k\le14\) use \(2(g-k)+kh'\ge2\alpha\); for \(k=15\) use \(g-15+15h'\), and for \(k=16\) use \(16h'\). The estimate is the elementary rank-\(k\) matrix codimension followed by the \(k\) independent annihilator equations in each column of \(B\). Since this condition is homogeneous in \(\theta\), the same cost applies after projectivization.

The lower projective incidence overhead before this extra condition is at most \(s-1\) by §3. For the upper covector it is at most
\[
               N'_1-e'-1-(be'-n')=\chi-1 .
\]
The two together are at most \(2\alpha-4\), strictly below the extra cost. These dimension counts are compatible: choose the lower candidate, then its conditioned multipliers (with \(D\) free), then the upper projective covector (with \(B\) free subject to the stated extra condition), and finally the upper multipliers with their constant full cost. Hence no obstruction occurs generically. This proves the asserted transitivity.

## 5. Actual realization

The transitivity condition is open on the exact-rank charts: failure is a closed incidence with parameters in a product of projectivized kernel and dual cokernel bundles, whose projection is closed. The normalized divided chart is a regular family with the just-proved exact normal and block ranks near the cyclic specialization. Therefore all the required opens persist to nearby nodes with every power distinct; at those nodes they concern genuine vertical equations. The common marker \(Y=y_o\) and the chosen graph multipliers are realized by intersecting with the open of independent \(y_i-V_i\) for the \(n+n'\) selected labels (witness \(V_i=y_o\)), completing \(I-M\) invertibly preserving \(\beta\), then releasing that special marker and intersecting the simple-spectrum opens as in the scalar proof. These are nonempty open witnessed conditions on the common actual pair configurations and diagonal Gale coefficients; the finitely many block and block-pair conditions hold simultaneously by irreducibility.

Finish by the global incidence of the multichannel proof: each fixed nonzero tuple of lower kernel vectors can reach every upper cokernel independently, costing the entire sum of upper deficits to kill that tuple. Its projective dimension is the sum of lower excesses minus one, strictly below that cost by the layout. Balanced and upper blocks are injective already; plain two-label blocks, used only when no strict floors remain, are injective as in the companion proof. Thus the actual Gale map is injective, and the ordinary tangent map has full rank. The standard polynomial minor interpolation gives the original integer grid.
