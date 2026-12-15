# Graph quotients and Kronecker batches: all bounded ratios, with no aspect gate

**M.** Fix **any** real \(Q_0\ge2\). For all sufficiently large \(a\) depending only on \(Q_0\), every strict admissible rectangular H3 format with \(1\le Q=E/L\le Q_0\) has surjective genuine critical tangent map, hence the bounded integer witness. There is no bound, even polynomial, on \(b\) in terms of \(a\). In particular the entire first layer, and each fixed layer, is covered also at arbitrarily large aspect. The argument uses the all-first-stationary exclusion in this packet and the pinned earlier inputs below. It is not an unconditional theorem for arbitrary \(a,Q\).

## 1. Realizing quotient tests by genuine radials

Let \(Y=\mathbb C^b\). Here \(B=b-1,\ A=a-1,\ N=ab,\ E=N-r,\ r=R,\ L=A+B\). Write \(V=(\mathbb C^a\otimes Y)/\langle x_i\otimes y_i\rangle\) of dimension \(E\). For each label denote by \(U_i\) the image of \(x_i\otimes Y\) in \(V\), of dimension \(B\) for generic labels.

We will test incidence against **arbitrary generic configurations** of a specified number of these planes. Justifying this replacement is essential. Put \(q=\lceil E/b\rceil\), and use a model \(V=\bigoplus_{j=1}^q V_j\) where the \(V_j\) have dimension \(b\) except possibly the last. Fix quotient maps \(\pi_j:Y\to V_j\). Reserve \(q\) first-coordinate rows \(e_j\), with quotient maps \(\pi_j\) to their own blocks. The kernels are imposed by radial products \(e_j\otimes y\) with \(y\) ranging over kernel bases.

To implement a linear map \(F:Y\to V\), allocate \(q\) private first-coordinate rows \(e_{F,j}\), and choose diagonalizable operators \(D_{F,j}\) on \(Y\) with \(\pi_jD_{F,j}=F_j\). If \(v_l\) is an eigenbasis with respective eigenvalues \(\lambda_l\), impose the \(b\) genuine radial products
\[
       (e_{F,j}-\lambda_l e_j)\otimes v_l,\qquad 1\le l\le b .
\]
Elimination of these private rows realizes \(F\) on \(x_F=\sum_j e_{F,j}\). Use disjoint private rows for different maps. All unused first rows are killed by a full coordinate basis of radial products. The prescribed products are independent by private-row projection and block independence, and number exactly \(ab-E=r\), so they form a basis of the desired kernel. Whenever the test marks \(x_i\otimes y_i\) are independent elements of this kernel, they may replace basis members: extend the independent list by a subset of the original radial basis. This preserves the actual quotient and gives exactly \(r\) genuine labels, including the tests.

Two applications follow.

* For \(q(1+k)\le a,\ k\le r\), any \(k\) generic \(B\)-planes in \(V\) are realized. For each take an arbitrary generic map \(F:Y\to V\) killing a prescribed line \(\mathbb C y_i\), of rank \(B\), and use \(x_i=x_F\). The block lifts \(D_{F,j}\) may also kill \(y_i\): projection of such matrices onto maps \(Y/\mathbb C y_i\to V_j\) is surjective, and the simple-spectrum locus is dense open in that linear space of lifts (diagonal matrices in a suitable basis with one zero and distinct nonzero remaining eigenvalues suffice). Thus the choices dominate the spaces of such maps, and hence the Grassmannians of their images. The test radials are independent by private rows.

* If \(E=b+\delta,\ 1\le\delta<b,\ h=\delta+1,\ t=\lfloor E/h\rfloor\), and \(a\ge10,\ 2t\le r\), **\(2t\)** arbitrary generic \(B\)-planes are realized. Here \(q=2\). Use two independent batches, each implemented by just two maps \(F_0,F_1\), thus \(2+4\cdot2=10\) rows in total. Construct a pencil \(F_0+\lambda F_1:Y\to V\) with \(t\) scalar blocks \(\lambda-\lambda_i\) at distinct nonzero parameters, and \(\delta\) blocks of sizes \((n_j+1)\times n_j\) whose columns are \(e_{l+1}-\lambda e_l\), \(1\le l\le n_j\). Take \(\sum n_j=b-t,\ n_j\ge t-1\), possible by \(t(\delta+1)\le b+\delta\). At \(\lambda_i\) the rank is \(B\), with kernel the corresponding scalar-block coordinate line \(\mathbb C y_i\). In the dual \(V^*\) the annihilator has that scalar coordinate and one vector \((1,\lambda_i,\ldots,\lambda_i^{n_j})\) in each rectangular block. The \(t\) annihilators of dimension \(h\) sum directly by Vandermonde. As general linear transformations act transitively on ordered direct tuples of \(h\)-planes, an independent general postcomposition in \(\mathrm{GL}(V)\) for each batch yields arbitrary generic plane tuples in the two batches jointly. Both coefficient maps are full column rank. Consequently, for each one its postcomposition by a general automorphism is a generic full-column-rank map, and each block map admits simple-spectrum square lifts on a dense open by surjectivity of linear projection. All finitely many such open conditions meet for the same batch automorphism. Use the test first marks \(x_{F_0}+\lambda_i x_{F_1}\) and the corresponding \(y_i\). Their radials are independent within each batch by the distinct coordinate second factors and across batches by the disjoint private rows.

For a claimed exclusion of incidence with an auxiliary \(H\)-plane, this construction suffices: failure of such incidence is open, since the incidence is closed and the auxiliary Grassmannian is projective. Work on the open of independent radial marks and of the indicated \(U_i\) having full dimension \(B\). The construction meets it for the indicated labels. A single specialization there outside the closed incidence proves generic failure. **It is not necessary that the specialized points realize any other generic contact data.**

## 2. The genuine incidence inequality

Assume a generic defect, \(p<c\). Use the contact notation of uniform-high-rank-contact/{LIFTS,PROOF}.md, with \(S=\sum J_i=P^\perp\) inside \(V\), \(H=\dim S=E-p,\ m=\dim J_i>0,\ s=\dim(P\cap K_i),\ w=p-s>0,\ j=\dim B_i-m,\ w+j=L-m\). In the actual projective pair tangent \(B_i\) is the preimage of \(S\), since it is the kernel of evaluation against \(P\). Pure second velocities project injectively to \(U_i\). Therefore for \(M=\dim(S\cap U_i)\), uniform by symmetry,
\[
 M=\dim B_i-\dim\pi_1B_i\ge m-A,\qquad
 p-B+M=s+A-\dim\pi_1B_i\ge s .
\]
If \(k\) generic \(B\)-planes are realizable by §1, the necessary Schubert inequality is
\[
               k M s\le k M(p-B+M)\le pH .                 \tag{1}
\]
Indeed for fixed \(S\) and one generic \(B\)-plane requiring intersection at least \(M\) costs \(M(E-H-B+M)\): choose an \(M\)-plane in \(S\), then a \(B\)-plane containing it. This gives the necessary codimension even by an upper dimension bound. Sum over the independent generic test planes and charge \(H(E-H)=pH\) for \(S\). As just proved, this obstruction to generic incidence applies to the **actual** radial quotient.

## 3. Uniform contradiction for bounded ratios

All older paths in this section are under Friedland/Workstreams/RECT-H3/2026-12-15 at fc4491bbedbd05bc0d8fc3bcf819d26e5ab588f9. The \(Q=1\) layer is archived. We may take \(b\ge a^2/[1000(Q_0+1)]\): below this, use G62 transpose-frames-and-near-two-a-descent/FIRST_LAYER_EXACT_EXCESS.md for \(1<Q<2\), and G63 linear-width-and-upper-color-second-layer/FIXED_HIGHER_LAYERS.md for the finitely many other layers, whose individual cutoffs all exceed the displayed coefficient with a fixed margin. If \(d=E-L\le4a\), use the archived \(d\le9\) layers or normal-eight-nine-and-coupled-cauchy-modules/AXIS_SUM.md for \(b\ge16a^2\); at smaller \(b\) use G62 through \(1.2a^2\), then the initial theorem of multi-shared-descent-and-quadratic-short-axis/FAREY_FIRST_LAYER.md through \(16a^2\), since \(d\le4a<.3a^2,\ 16a^2\le a^{5/2}\) for large \(a\). Thus \(d>4a\).

Uniformly \(r=ab-E=(1-O_{Q_0}(1/a))ab,\ c=ab/Q+O_{Q_0}(b)>E\), so \(p<c,\ c>L,\ L/c=O_{Q_0}(1/a)\). Write \(u=Q-1,\ u_c=H-m\). The actual movement inequalities in G62/G63 give
\[
 u_c<\frac{c}{c-w}u m,\quad s=d-u_c+j,\quad
 s>u w(1-L/c),\qquad
 H\le(1+o(1))Qm,\quad s/p\ge (1-o(1))\,d/E.
\]
The last estimate follows by dividing \(s>w u(1-L/c)\) by \(p=s+w\) in ratio form, using \(u/(1+u)=d/E\). The relative errors are uniform even when \(u\to0\).

For \(m>20a\), we have \(M>.95m\).
If \(Q\ge1.05\), take \(k=\lceil100Q_0\rceil\). The row budget \(q(1+k)\le a\) holds for all sufficiently large \(a\), and \(d/E\ge1/21\). This contradicts (1).
If \(1<Q<1.05\), then \(h=E-B=d+A\), \(h/E<.06\) for large \(a\), and \(t=\lfloor E/h\rfloor\ge .94 E/h\). Use the two-batch specialization (\(2t\le2E<r\)). Then
\[
 \frac{2t M s}{pH}
 \ge(1-o(1))\,2(.94)(.95)\frac{d}{h Q}
 >1 ,
\]
since \(d/h>4/5\). This contradicts (1), without any lower bound on \(d/L\).

## 4. Small contacts, including unbounded aspect

For \(m\le20a\) use the all-first-stationary exclusion in this packet. A defect gives a genuine nonzero tangent relation because the projectively normalized tangent matrix has kernel dimension \(\nu+\sigma>0\). Its first projection is nonzero, so \(n_1=\dim\pi_1J_i>0\) by the actual contact lifts and symmetry. If \(u_c=0\), the common-tangent contradiction in diagonal-threshold-and-larger-defect-free-band/COMMON_TANGENT.md applies as \(r>5L+11\).

Otherwise \(u_c+1\le2u_c\) and \(s\ge d-u_c=(1-o(1))d\) as a lower bound, since \(m/L=o(1)\). Hence
\[
        t_*=\lfloor (u_c+1)p/s\rfloor+1
            \le (2+o(1))Qm+1=O_{Q_0}(a).
\]
Use the long-selection proof and inequality (3) in linear-50-and-global-negative-packets/LONG_RADIAL.md. Its actual lift independence needs \(n_1>0,\ 2t_*<b,\ r>3t_*,\ r-t_*\ge b\), all satisfied. The exact radial correction bounded-gale-closure-and-extended-negative-routing/EXACT_RADIAL_KERNEL.md (8)–(9) therefore supplies a nonzero symmetric old coefficient tuple of span \(e\le t_*\). Here \(R_0=r-t_*,\ N-R_0=E+t_*=O_{Q_0}(b),\ q_{\rm old}\le e+a=O_{Q_0}(a)\), and \((a-.99a)(b-.99a)>E+t_*\) gives rank floor \(>.99a\). The left in (3) exceeds \(.48a^2b\) for large \(a\), whereas the right is \(O_{Q_0}(ab+a^3)=o(a^2b)\), uniformly even for arbitrarily large \(b\). This last estimate uses only \(b/a\to\infty\), not an upper bound on \(b\). This contradiction eliminates all remaining contacts.

The genuine critical tangent matrix is therefore generically onto. Its nonzero full minor of total degree at most \(2abc\) cannot vanish on the whole grid \(\{0,\ldots,2abc\}\) by coordinatewise interpolation. This gives the literal H3 conclusion on the stated range. No finite computation or checker claim enters this proof.
