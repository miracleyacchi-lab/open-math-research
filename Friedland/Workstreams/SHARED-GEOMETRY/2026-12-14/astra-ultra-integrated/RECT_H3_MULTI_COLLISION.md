# RECT-H3: multiple disjoint collisions per transfer source

**Scope.** A self-contained complex paper argument for a parameter region of
[the exact H3 statement](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3).
Compare the actual-factor collision setup in
[the earlier repository note](https://github.com/miracleyacchi-lab/open-math-research/blob/84de3d5acb2b43a26b7d2466ba67b2b572cdf233/Friedland/Workstreams/RECT-H3/2026-12-12/hierarchical-collision-and-saturated-transfer/PROOF.md).
We use no finite rank certificates, unverified small-format lists, or assumptions
on earlier private proof drafts. No Lean or official checker claim.

Let \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\),
\(n=\lceil abc/(L+c)\rceil=kc+y,\ 0\le y<c\), and
\(d=ab-n-kL\) (the residual \(\Delta\), not the grid size).

**Theorem.** H3 holds whenever
\[
             d\ge3,\qquad k\ge3d,\qquad L\le kd/2.                 \tag{1}
\]
In particular there is no quadratic lower bound on \(k\) in this region.
The key is to let a single source perform many independent pair collisions
in a matching, *not* to assign independent coefficients to all cross cells.


## 1. Setup and elementary incidence facts

Positive \(d\) implies \(y>0,\ ab>k(L+c),\ cd\le yL\) by the ceiling.
Thus \(a>2k\), and \(L\ge6k-2\): if \(S=a+b\le6k-1\), then
\(ab/(L+c)\le S^2/(4(3S/2-1))<k\), using monotonicity for \(S\ge8\).
In (1) this forces \(d\ge12,\ k\ge36\).
Write \(W\) for the bilinear forms vanishing at all \(n\) generic diagonal
pairs \((x,y')\in\mathbb C^a\times\mathbb C^b\) (here \(y'\) is a vector).
Partition \(kc\) of the pairs into \(c\) groups of \(k\), writing \(X_i,Y_i\)
for their left and right spans. The other \(y\) pairs are outputs. Fix a
cycle of groups and denote the predecessor of \(i\) by \(u(i)\).
Set
\[
 B_i=\{F\in W:F(X_i,-)=F(-,Y_i)=0\},\quad
 K_i=\{F\in B_i:F(X_{u(i)},Y_{u(i)})=0\}.
\]
Their dimensions are \(k(k-1)+d\) and \(d\): quotient out the own
spans, impose the independent donor rectangle in the second case,
then impose each remaining generic diagonal by one scalar. This last rule
holds on any fixed space of bilinear forms since decomposable evaluations
span the dual.

Every nonzero form vanishing on any \(n-k\) of the generic diagonals has
matrix rank at least \(r=\lfloor k/2\rfloor+1\). Indeed
\(n-k\ge kb\), and the projective rank-at-most-\(r-1\) variety has
dimension \((r-1)(a+b-r+1)-1<kb\); every diagonal costs one.
We will repeatedly use this elementary corollary: independent forms spanning
a pencil or linear system of minimum nonzero rank at least \(m\), of
dimension \(m\), have common zero locus of codimension at least \(m\)
in the affine pair space. For fixed \(x\), if the \(m\) row covectors
have deficiency \(j>0\), the incidence of \(x\) and a projective dependence
has dimension at most \(a-m+(m-1)=a-1\), with fiber dimension \(j-1\).
Thus \(x\) costs at least \(j\), and the right vector costs \(m-j\).

At an output pair \((p,v)\) use
\(E(F)=(F(-,v),F(p,-))\) in \(V=p^\perp\oplus v^\perp\), dimension \(L\),
for forms vanishing there. The own-restricted output space
\(V_i=(X_i+\langle p\rangle)^\perp\oplus(Y_i+\langle v\rangle)^\perp\)
has dimension \(L-2k\); any two such spaces span \(V\), since
\(a,b\ge2k+1\). All genericity assertions below involve finitely many
index choices for the given format; nonempty polynomial opens intersect.

## 2. Sharp one-output interpolation up to \(r\) groups

For any \(m\le r\) groups, the map
\(\bigoplus_i K_i\to V,\ (F_i)\mapsto\sum_i E(F_i)\)
has rank \(\min(md,L)\). Here and below a sum over groups in a local
assertion runs over the chosen groups.

Freeze those groups and their donors, a total of \(f\le2mk\) pairs,
and freeze the output. There are \(N=n-f-1\) free generic diagonals.
Before imposing them write \(H_i\) for the corresponding versions of
\(K_i\). Then \(\dim H_i=N+d\) and \(E(H_i)=V_i\). Indeed the quotient
by own spans and the further quotient by the output lines have independent
donor rows and columns, since \(a,b\ge2k+1\). In the evaluation kernel
one loses precisely \(L-2k\) dimensions, after taking the already imposed
output diagonal into account. All other frozen diagonals are individually
generic for this count. There is room since
\(N\ge k(L+2)/2-(k+2)k-1\ge L\) for \(k\ge36,L\ge6k-2\).

Any two \(H_i\) have sum of dimension at least \(N+md\). To see this,
their intersection has dimension at most
\(\max(0,(a-2k)(b-2k)-(f-2k)-1)
=\max(0,N+d-kL+4k^2-2k)\),
by keeping just the two own conditions and all other frozen diagonals.
The assertion follows from \(N\ge k(L+2)/2-(k+2)k-1\),
\(kL-4k^2+2k\ge2k^2\), and \(md\le(k/2+1)k/3\).

First, no minimally dependent nonzero tuple from the final \(K_i\)'s
is possible. For its support of size \(l\ge2\), absorb the relation
coefficients in the forms, so \(\sum F_i=0\). The projective dimension
of these tuples before the free cuts is at most
\(l(N+d)-(N+md)-1\). Their span has dimension \(l-1\) and, for any
tuple that survives generic cuts, minimum rank at least \(r\). Restrict
the incidence to such high-minimum-rank tuples; each free diagonal costs
\(l-1\) by §1, giving negative relative dimension. Thus for generic cuts
every nonzero tuple on its support consists of independent forms.

Now impose \(\sum E(F_i)=0\) on a support of size \(l\ge2\).
This costs \(L\) before the free cuts by the two-space image assertion.
The same incidence, this time costing \(l\) per free diagonal, bounds
the generic projective fiber dimension by \(ld-L-1\). A singleton
costs \(L-2k\) before the cuts and hence is impossible as
\(d\le L-2k\). Taking the finite union over supports proves the claim.
Negative relative dimension means no generic solution throughout.

## 3. Uniform control of bad cross pairs

Fix a donor \(u=u(i)\). Take two other groups \(j,j'\notin\{u,i\}\),
distinct, and nonzero \(F\in K_j,G\in K_{j'}\). For donor labels \(l,m\)
write \(\theta_{lm}(F)=(F(x_l,y_m),F(x_m,y_l))\).
Call the unordered pair bad if \(\theta_{lm}(F),\theta_{lm}(G)\)
are dependent. Uniformly in these choices the number of bad pairs is at most
\[
                              J=\binom{2d-1}{2}.                   \tag{2}
\]

Temporarily remove the donor's \(k\) diagonals. The two form spaces now
have dimension \(d+k\) apiece, zero intersection (impose both own
conditions and the remaining diagonals, giving the upper bound
\(\max(0,(a-2k)(b-2k)-n+3k)=0\)), and minimum pencil rank at least \(r\)
by §1. Fix the projective pair of forms. A vertex \((x,y')\) satisfying
both diagonal equations is called degenerate when either its two row
covectors or its two column vectors are dependent. A degenerate vertex
costs at least \(r\) dimensions: a pencil dependence on the left costs
\(r-1\) in \(x\), and the remaining right equation costs one; if both rows
vanish, \(x\) alone costs at least \(r\). Transpose for the other case.

On ordinary vertices a forest of bad pairs costs one further condition per
edge. Root each component and add a child after its parent. The extra
determinant is a bilinear form of rank two in the child variables, by
independence on both sides of the parent. Together with the two diagonal
equations its common zero locus has codimension at least three: for ordinary
child \(x\) the first two rows are independent, and dependence of the third
costs at least one dimension in \(x\). Indeed a dependence using either of
the first two forms belongs to a projective two-parameter family of rank
at least \(r-2\), and a dependence using only the third costs two.
Here \(r\ge5\).

Consequently \(v_0\) degenerate vertices and a forest of \(g\) bad edges
among ordinary vertices cost \(2k+v_0(r-2)+g\). Varying the forms costs
at most \(2(d+k)-2\), so generic donors force
\(v_0(r-2)+g\le2d-2\), also for the maximal forest.
For \(k\ge3d,d\ge12\) one has \(v_0\le1\). If zero, the number of edges
is bounded by \(\binom{g+1}{2}\) by grouping connected components.
If one, \(k<4d\), \(g\le\lceil d/2\rceil\), and the number is at most
\(k-1+\binom{\lceil d/2\rceil+1}{2}\le J\). This proves (2).

## 4. Several independent repairs from each donor

Treat \(s\) groups at a time with \(t\) outputs, \(1\le t\le d\),
\(sd\le tL\). Assign the corresponding output points general third
vectors supported on these \(s\) group coordinates, with entries \(z_{hi}\).
Their test on the forms in these groups is the map
\[
 T_0:\bigoplus_i K_i\longrightarrow\bigoplus_{h=1}^t V^{(h)},\qquad
      (F_i)\longmapsto \left(\sum_i z_{hi} E_h(F_i)\right)_h .
\]
A nonzero element of \(P_0=\ker T_0\) has at least four nonzero
components by §2 applied to one output with nonzero weights. Put
\(C_0=\operatorname{coker}T_0,\ P=\lfloor L/d\rfloor,\ x=L-Pd\).
We have \(P\ge17\), and \(P+1\le r\) by (1).
If \(s\le tP\), allocating at most \(P\) groups to each output makes
\(T_0\) injective by §2. Otherwise \(s=tP+w,\ 1\le w<t\);
assign \(P+1\) groups to \(w\) outputs and \(P\) to the others.
The rank lower bound from §2, valid at general weights, gives
\[
 h_0=\dim P_0\le w(d-x)\le t x(d-x)/d\le td/4,
\]
since \(wd\le tx\). Moreover \(\dim C_0\ge h_0\).

For each donor use at most \(M=\lfloor k/12\rfloor\) disjoint pairs,
avoiding vertices already used there. Denote the remaining label set by
\(I\), so \(|I|\ge5k/6\). Even if any \(J\) unordered pairs in \(I\)
are also forbidden, the subspace of \(B_i\) on which donor off-diagonal
entries vanish except at the remaining allowed pairs has dimension at least
\[
       d+|I|(|I|-1)-2J \ \ge\ L .                                  \tag{3}
\]
Indeed \(2J<4d^2\), so the left side exceeds \(k^2/4-5k/6\ge k^2/6\).
For every output this restricted space maps onto \(V_i^{(h)}\).
To check it, impose own vanishing, then the designated donor entries
(including all diagonal entries), then the output diagonal, then the other
generic diagonals. Before and after quotienting additionally by the output
lines the donor vectors are independent. Thus adding the two output-line
annihilations costs precisely \(L-2k\) beyond the output diagonal, as in §2,
and (3) leaves enough room. Consequently any \(2t\) such restricted spaces
give the full combined output under
\(F\mapsto(z_{hi}E_h(F))_h\), by assigning two to each output and using
the transverse pair property of §1. This holds simultaneously for all
choices of restrictions at general weights. This conclusion concerns
the larger restricted \(B_i\)'s, not the \(K_i\)'s.

The donor cross-coordinate map \(B_i\to\mathbb C^{k(k-1)}\) is onto
by the dimension of its kernel \(K_i\). Fix a linear right inverse \(S_i\).
For a chosen donor pair \(e\) and a group \(j\notin\{u(i),i\}\), consider
the elementary repair \(P_0\to C_0\) sending a tuple to the class of
\[
                 \big(z_{hi} E_h S_i(\iota_e\theta_e(F_j))\big)_h,
\]
where \(\iota_e\) inserts the two ordered entries in the cross coordinates.

Start with \(A=0:P_0\to C_0\). Until \(A\) is injective, choose nonzero
\(\xi\in\ker A\) and nonzero \(\eta\in C_0^*\) annihilating its image.
Before \(h_0\) steps fewer than or equal to \(h_0/M\le4t/3\) donors
have been exhausted, since \(M\ge k/16\) and \(k\ge3d\).
There are at least \(2t\) unexhausted donors since \(s>tP\).
For each such donor choose two distinct nonzero components of \(\xi\)
outside the donor and its target, possible by support size. By §3 all
but at most \(J\) pairs give independent cross vectors for these components.
If every admissible elementary repair paired to zero with \(\xi,\eta\),
then \(\eta\) would kill the output from each restricted space in (3)
with these bad pairs forbidden. Indeed the two cross vectors span their
two coordinates, and the \(K_i\) contribution vanishes modulo \(\operatorname{im}T_0\).
This contradicts generation from \(2t\) donors.

There is therefore an elementary repair \(B\) nonzero from \(\ker A\)
to \(\operatorname{coker} A\). Some scalar multiple added to \(A\)
raises rank: in bases adapted to its image and kernel, a bordered minor
has nonzero linear coefficient. Record this pair in the donor matching
and continue. In at most \(h_0\) steps a linear combination of elementary
repairs is injective on \(P_0\) into \(C_0\).

## 5. Realization by the three actual tangent arms

Partition the \(y\) outputs into blocks of \(d\) and a final smaller
block if needed. Their capacities \(\lfloor tL/d\rfloor\) sum to
\(\lfloor yL/d\rfloor\ge c\); assign all \(c\) groups in these capacities,
allowing empty blocks. The donor cycle need not respect the partition.
Each donor has exactly one target, so no donor is asked to execute
two incompatible matchings. Use coordinates \(e_i\) in the third factor.
For label \(l\) of donor \(u=u(i)\), choose the genuine third vector
\[
 e_u+\varepsilon\left(\lambda_l e_i+
                     \delta\sum_j w_{lj} e_j\right),
\]
where the \(j\)'s are in the block of target \(i\) and differ from \(u,i\).
The \(\lambda_l\)'s are distinct within the donor. A dual tensor is a
tuple of forms \(F_i\). Third-arm equations give exactly \(F_i\in W\).
The two other arms at labels \(l,m\), evaluated on the corresponding
cross cell and subtracted, yield after division by
\(\varepsilon(\lambda_l-\lambda_m)\) the exact condition
\[
 F_i(x_l,y_m)+\delta\sum_j
       \frac{w_{lj}-w_{mj}}{\lambda_l-\lambda_m}F_j(x_l,y_m)=0,
 \qquad l\ne m .
\]
Keep these equations and the original equations. At \(\varepsilon=0\)
the original owner arms impose \(F_i\in B_i\), while the output arms
are precisely the tests of §4 on these larger spaces.

For each matched pair \(l,m\) choose \(\lambda_m\) a distinct center,
\(\lambda_l=\lambda_m+\tau\); unmatched vertices get their own centers.
If the pair was assigned group \(j\) and coefficient \(\mu\), put
\(w_{lj}=\tau\mu\), with all other entries for that pair zero.
Because the pairs form a matching, as \(\tau\to0\) the only nonzero
divided differences are exactly the selected pair coefficients in both
orientations. Thus the matching is simultaneously realizable.

In this limit, at \(\delta=0\) the cross equations on the complements
\(S_i\) are the identity. Solve them near zero; the remaining free
variables lie in \(\bigoplus K_i\), and the first derivative of the
remaining output map on \(P_0\) modulo \(\operatorname{im}T_0\) is
precisely the negative of the injective combination in §4. This gives
injectivity for some nonzero \(\delta\): split off an invertible minor
of \(T_0\), then the Schur complement has an \(h_0\)-minor with nonzero
leading coefficient at order \(h_0\). Choose common nonzero parameters
in order \(\delta,\tau,\varepsilon\), preserving full column rank by
openness, first in the limiting equations and then in the genuine ones.
For nonzero parameters all added equations follow from the actual arms.
Hence the full conormal is zero, i.e. the original tangent map surjects.

Finally some \(abc\)-square minor of the actual Jacobian is a nonzero
polynomial of degree at most \(2abc\). Repeated univariate interpolation
makes it nonzero at an assignment of all entries in
\(\{0,\dots,2abc\}\). This gives fixed factors in the exact H3 grid
before the universal complex tensor quantifier. **This is not an
all-parameter proof of H3.**

