# Balancing the odd four-row two-plane degeneration by paired labels

This note relies on the two-plane even-rank manuscript, especially its quotient openness, moment markers, polynomial bins and cyclic endpoint transport. It treats the missing odd capacities. It does not use a finite-dimensional search as proof. Work over $\mathbb C$.

Write $r=2m+1,\ n=m+1$, $D=m-b,\ d=D+2,\ k=b-D-1,\ \ell=c-n$. We consider the strict high side $c>b+2$; $c=b+1$ has even rank and $c=b+2$ is known. We have $m\ge b,\ k\ge d$ by $r\le3b-2$, and $0<\ell<m$ since $c>b+2$, $r\le b+c$ and $r>c$. Put
$$
 \delta=k\ell-md,\qquad
 \sigma=r(b+c+2)-4bc=n(d+1)-(k+1)(\ell+1)-\delta
 =3D+3-\ell-2\delta .
$$
The ordinary two-plane construction with $m$ labels in $G$ and $n$ in $H$ works if both capacities hold. In fact the second surplus $3D+3-\ell-\delta$ is always nonnegative: for $\delta>0$ this is $\delta+\sigma$, and for $\delta\le0$ one has $\ell\le md/k=d+(2D+1)d/k\le 3D+3$. We now assume $\delta>0$. Since $m=k+2D+1$,
$$
 \ell=d+\frac{(2D+1)d+\delta}{k}>d,\qquad 1\le\delta\le D,\qquad k\ge d+1.
$$
Indeed $2\delta\le3D+3-\ell$, and $k=d$ would give $\ell>m$.

## 1. Paired stratum and actual rows

Split $B=B_0\oplus\bigoplus_{s=1}^\delta\mathbb C b_s$ with $\dim B_0=b-\delta$. In $G$ take $M=m-\delta$ regular labels $i$ with $y_i\in B_0$, $x_i=(1,t_i)$ for distinct finite nonzero $t_i$. Choose $\delta$ distinct regular indices $i_s$ and give each a new partner $j_s$ with $x_{j_s}=x_{i_s}$ and $y_{j_s}=b_s$. In $H$ use $n$ ordinary labels as before. All $z$ remain free. These data and the first-factor perturbations are an irreducible parameter family (one may vary the splitting via $\mathrm{GL}(B)$). Assume any regular $M-1$ middle factors span $B_0$; this is a nonempty open since $D\ge1$.

As in the even argument a form at order zero has $F_H$ valued in $K_H=\mathrm{ann}(x_j\otimes y_j:j\in H)$ of dimension $k$, and vanishes on the third factors of $H$. Its unknown map therefore has $k\ell$ entries. Likewise $F_G$ takes values in $K_G$ of dimension $k+1$. On $z_i$ for an ordinary non-twin or for a partner, the distinct-first-factor subtractions and its own A-arm still force $F_G(z_i)=0$: for a partner use the spanning property of the regular labels other than its twin. For $i_s$, only its partner's $B$ coordinate is missed, so
$$
 F_G(z_{i_s})=\lambda_s \alpha_s,\qquad
 \alpha_s\in K_G,\quad
 \mathbb C\alpha_s=\mathrm{ann}_G(x_{i_s})\otimes\mathbb C b_s^*.
$$
Here $b_s^*$ vanishes on $B_0$ and all other $b_j$. Thus $F_G$ has $(k+1)(\ell+1)$ ordinary entries on a complement of the $G$ third factors, plus $\delta$ scalar entries.

Rows detecting $F_G$ come from the $n$ ordinary $H$ labels exactly as in the even proof. For $F_H$, use the ordinary two A-arm rows on every $G$ label and all $D$ divided-difference derivative rows at each regular label, using $w$ in the kernel of the regular middle factors only. At partner $j_s$ use those same rows with denominator $t_r-t_{i_s}$ and $w_{i_s}=0$ (dimension $D-1$); in the derivative use $x'_{j_s}$ for the subtracted factor. There are also the two genuine order-zero dependencies $C_{j_s}(z_{i_s})-B_{i_s}(y_{j_s})$ and $C_{i_s}(z_{j_s})-B_{j_s}(y_{i_s})$. Their derivatives give one additional row each, testing the difference of the perturbations at the *other* middle vector. Thus a regular twin has $d+1$ rows, a partner $d$ rows, and every other regular label $d$ rows, a total $md+\delta=k\ell$. All these row combinations are identically zero at order zero except the ordinary A-arms which are imposed there directly.

## 2. Detecting $F_H$: polynomial bins with a short uncovered tail

Write $m=q\ell+v,\ 0<v<\ell$ ($q\ge1$; $v=0$ would imply $\ell\mid\delta$). Lay out $k$ columns of length $\ell$, cut off $d$ complete bins of length $m$, leaving a final tail $\delta<\ell$ in the last column. Each width $N$ is $q+1$ or $q+2$, with sum $\le k+d-1=b$. Use the incident columns in order as coefficients of each bin polynomial of degree $<N$. If the tests have the polynomial-module model
$$
 f(T)=M_0(T)g(T),\qquad M_0(0)=I,
$$
where the first $\ell-v$ columns of $M_0$ have degree $q$ and the last $v$ degree $q+1$, and the leading columns form the cyclic shift by $v$ times a nonsingular diagonal, the endpoint proof of the even manuscript applies word for word. It needs only the constant and leading terms, not the intermediate coefficients. In particular the last column vector is supported on its final $\delta$ coordinates, and its vanishing implies backward vanishing in all bins. Hence it suffices to test that column once more at each regular twin, with the $\delta$ testing covectors independent on those final coordinates.

We construct the test indices as the roots of $\det M_0(T)$ of total degree $m$, with exactly $\delta$ double roots having nullity two, the rest simple, all nonzero. Use a basis of the left kernel at each root as the $\zeta$ covectors: one at each regular index and one more at each partner (project third factors modulo those of $H$). At a double root the basis can include a designated regular covector. The module assertion is exact: if $f$ satisfies these tests then $M_0^{-1} f$ is polynomial. Indeed in the factorization below exactly one factor is singular at any root, with semisimple zero there, and its inverse has only a simple pole. Membership of $f(t)$ in the column space of $M_0(t)$ cancels that pole, as seen by subtracting $M_0(T)$ times a constant solution at $t$. The converse is immediate.

Use
$$
 M_0(T)=(I+T A_1)\cdots(I+T A_q)
 \operatorname{diag}(I_{\ell-v},I_v+T B'),
$$
all matrices in the linear factors invertible as coefficient matrices on their indicated spaces. The leading columns are $A_1\cdots A_q\operatorname{diag}(I,B')$; prescribe this as the weighted shift $S$ by solving for $A_q$.

If $q\ge2$, distribute the $\delta$ double eigenvalue pairs among $A_1,\ldots,A_{q-1}$ with at most $\lfloor\ell/2\rfloor$ pairs each. There is room for $q\ge3$ by $\delta\le\ell-3$; for $q=2$ one has $k=(md+\delta)/\ell<3d+1$, so $k\le3d$ and $\ell>d+(2D+1)/3>(3D+3)/2\ge 2\delta$ (the last inequality follows from $2\delta\le3D+3-\ell$). Take diagonalizable matrices with these multiplicities and otherwise distinct nonzero eigenvalues, avoiding coincidences between factors; take $B'$ simple. The designated left covectors at the paired roots can generically be chosen independent on the last $\delta$ coordinates. Indeed for each successive factor the preceding product is invertible at its new roots, and one may freely choose its left eigenbasis, subject only to independence. The designated covectors are those left eigenvectors right-multiplied by the inverse preceding product at their respective roots. This allows the required open conditions successively. The further condition that $A_q$ be simple and have disjoint spectrum from the prior factors and $B'$ is also nonempty: take those preceding factors and $B'$ diagonal, when $A_q$ is a weighted permutation with free nonzero weights, and each permutation cycle has simple spectrum avoiding any finite set generically. Intersect the opens in the irreducible space of bases, eigenvalues and weights.

For $q=1$, $v=m-\ell\ge3D+3-\ell\ge2\delta$. Put all pairs in $B'$. Its designated left eigenvectors can be chosen independent on the last $\delta$ coordinates. With $A_1=S\operatorname{diag}(I,(B')^{-1})$, the left covectors of $M_0$ at the paired roots approach those of the last factor when all weights of $S$ tend to zero. The required independence thus holds on a nonempty open; simplicity and disjointness of $A_1$ follow on another such open by the same diagonal example.

## 3. Realizing those tests with the paired $G$ labels

As $K_H^*$ is a general quotient (even proof), the two maps $P_1,P_2:B\to K_H^*$ evaluating the two $H$ basis directions can be specialized arbitrarily for this determinant test. Reserve two bins for ordinary A-arm rows, and order the other $D$ bins by decreasing widths $N_j$. Use the even manuscript's monic interpolation basis on the $M=m-\delta$ distinct regular parameters. The initial block has size
$$
 e=b-\delta-\sum_{j=1}^D(N_j-1)\ \ge\ N_*+N_{**}+D-\delta
$$
where $N_*,N_{**}$ are the reserved widths. Then take blocks of $N_j-1$ retained exponents followed by a marker $a_j$. These lengths total $M$. Keep the same regular middle vectors $y_i$ and extraction weights $w_{a,i}$ as in the even proof. Each $w_{a,i}=t_i^{M-1-a}/H_0'(t_i)$ is nonzero, by expanding $H_0(T)/(T-t_i)$ in the monic basis, where $H_0(T)=\prod_{i\text{ regular}}(T-t_i)$.

Take
$$
 x'_i=t_i^{q+2}h_1-\frac{1}{t_i-A}h_2
$$
with $A$ tending to infinity. Complete the divided difference by its derivative as in the even proof. Before projection the regular marker row is
$$
 h_1\otimes R_j(t_i)+
 \frac{h_2\otimes U_j(A)}{t_i-A},\qquad
 U_j(A)=\sum_r \frac{w_{a_j,r}y_r}{t_r-A}.
$$
The coefficient of retained exponent $s$ in $R_j(T)$ is $T^{q+1-a_j+s}$ for $1\le a_j-s\le q+1$, zero otherwise. This is the same moment identity, since $a_1\ge q+1$. If $N_1=q+1$, the first marker may reach one exponent in the initial block: in that event **use the modification below**. For $N_1=q+2$ it never reaches the initial block.

For $N_1=q+2$, multiply the row by $1-t_i/A$. The $P_1$ part on its own block now gives the basis $(1-T/A)T^l$ with $l=0,\ldots,q$ when $N_j=q+2$ and $l=1,\ldots,q$ when $N_j=q+1$. The $P_2$ part is the constant $-P_2 U_j(A)/A$. With this constant allowed, a width $q+2$ bin gives the whole degree-$<q+2$ polynomial space for each finite nonzero $A$ (evaluate the constant at $A$). A width $q+1$ bin gives a basis tending to $1,T,\ldots,T^q$, which suffices. Thus choose the desired polynomials exactly for large bins and convergently for short ones.

More precisely, at fixed $A$ assign the $P_1$ images on the initial block to the first reserved polynomial and on block $j$ assign the nonconstant-basis coefficients above multiplied by $\epsilon^{D-j+1}$. Earlier blocks disappear after dividing the marker rows by these respective powers as $\epsilon\to0$. Assign the $P_2$ images on the initial block to the second reserved polynomial. Solve for the images of the last exponent of each derivative block so that $-P_2 U_j(A)/A$ equals its desired constant times $\epsilon^{D-j+1}$; use zero elsewhere. This solves simultaneously since
$$
 U_j(A)=-A^{-2}e_{a_j-1}+O(A^{-3})
$$
by the first two moments. At $\epsilon=0$ the solved images are $O(A^{-1})$ because the leading coordinate never belongs to the initial block. Consequently in the ordered limits $\epsilon\to0$ then $A\to\infty$ the ordinary A-arm polynomials are precisely the reserved ones. In particular this procedure does not assume the constant terms arise from independent invented rows.

If all derivative widths are $q+1$, take the first power in $x'_i$ to be $t_i^{q+1}$ instead; its own block then gives $l=0,\ldots,q-1$ with no reach into the initial block. Adding the constant produces all polynomials of degree $<q+1$ at finite $A$. The same construction and limits apply.

To include the partners set $x'_{j_s}=x'_{i_s}+\eta h_2$. At fixed other parameters divide the two collision rows by $\eta$ and take $\eta\to0$ first. At a partner the regular dependency rows are precisely the completed rows at its twin restricted to $\sum_j c_j w_{a_j,i_s}=0$ (no completion term survives this restriction). In the different $\epsilon$ scales these yield every normalized marker row except the first: replace row $j>1$ by row $j$ minus $w_{a_j,i_s}/w_{a_1,i_s}$ times the first before normalizing, and this correction tends to zero. The collision row gives $P_2 y_{i_s}$, the second ordinary row. Set $P_1 b_s$ to the desired first marker polynomial evaluated at $t_{i_s}$, and
$$
 P_2 b_s=P_1 y_{i_s}+\rho e_{\rm last}
$$
where $e_{\rm last}$ tests the last unknown column. These two partner ordinary rows thus recover the missing marker and the first ordinary row as $\rho\to0$. At the regular twin the other collision row is $P_2 b_s$; subtract the first ordinary row and divide by $\rho$, giving exactly $e_{\rm last}$. This proves the asserted $\delta$ tail tests and all $m$ polynomial test sets. All operations are invertible scalings or row combinations before taking limits, so a nonzero limiting minor proves a genuine open condition.

## 4. Detecting $F_G$ including the extra entries

Write $K=k+1,\ L=\ell+1,\ d'=d+1$. We have $nd'\ge KL+\delta$. Put $a_0=\lceil n/L\rceil$. Then $K-a_0\ge d'-1\ge\delta$. In fact if $k\ge D+4$, then $n/L\le(k+2D+2)/(D+4)\le k-D-1$. If $k=D+3$, then $\ell=d+((2D+1)d+\delta)/k>3D+1$ and $n/L\le2=k-D-1$.

First regard the maps $P_1,P_2:B\to K_G^*\cong\mathbb C^K$ from the two basis vectors of $G$ as free subject to $\mathrm{rank}\,P_2=a_0$. Use $n$ ordinary $H$ labels with the one-power perturbation $t^u g_1$ of the even proof. For the $KL$ ordinary unknowns the full-column-rank gate is a nonempty open here: apply the polynomial bins of the even proof to $n$ labels, $d'$ bins, $K$ columns of length $L$. This uses only $n\ge\lceil KL/d'\rceil$, $K\ge d'$ and $b=n-(d'-2)$. Reserve a bin of width at most $a_0$ for the $P_2$ row: the first cut has this property or use any balanced bin in the balanced case. The derivative blocks may be reordered by width. The asymmetric count is $b=K+D_H-1$, $D_H=d'-2$, one fewer than in the equal-size proof. In the nonbalanced layout reserve two complete bins, including the first one for $P_2$. There are at least two complete bins, both widths at least two; the same total-width bound gives an initial block of length at least $N_*+N_{**}-2$, hence at least the larger width. Empty derivative bins need no retained exponents in this even-paper realization. In a balanced layout the total width is $K$, giving enough initial positions directly. In this construction $P_2$ has rank at most $a_0$, so a perturbation to rank exactly $a_0$ preserves a nonzero minor.

The $n$ ordinary $P_2$ rows alone are generically independent, since $n\le a_0 L$ and the ordinary middle vectors and projected third vectors are free for this test (use distinct coordinate pairs). Also at each label the remaining $d'-1$ row vectors are independent modulo $\mathrm{im}\,P_2$ generically. To see this before the general $P_1$ projection, make $d'-2$ disjoint pairs among the other labels, assigning the same basis vector to the two members of each pair, with the remaining labels assigned distinct unused basis directions. This uses $b$ basis directions and keeps the middle matrix full rank. The divided differences of $T^u$, $u\ge2$, on each pair differ generically, hence yield its basis direction, independent of the tested label's own direction. Now use $K-a_0\ge d'-1$. These nonempty opens intersect; the rank-$a_0$ matrix locus is irreducible.

Let $N=\mathrm{ann}(\mathrm{im}\,P_2)\subset(\mathbb C^K)^*$. An added unknown with direction $\alpha\in N$ and freely specifiable scalar coefficient at each label supplies a column of the test matrix. As $\alpha$ and these coefficients vary, their linear span contains *every* output supported off the ordinary $P_2$ rows, by the per-label independence just proved. The latter outputs surject onto the cokernel for the $KL$ ordinary columns because their projection to the ordinary $P_2$ rows is onto. The cokernel has dimension at least $\delta$, so choose $\delta$ such columns independent there, one at a time. Their directions $\alpha_s$ may moreover be taken independent by openness since $\dim N\ge\delta$. The scalar coefficients indeed come from independent coordinates on the $H$ third vectors: use the $m$ independent $G$ third vectors as part of a basis, then the $\delta$ twin coefficients and the $L$ complementary coordinates are freely variable.

It remains to realize these data by the prescribed $G$ labels, rather than by arbitrary extra columns. We may require that the map $(\alpha_s P_1)_s$ have rank $\delta$ on $\ker P_2$: this is another nonempty open for free $P_1$ and independent directions in $N$, since $b-a_0\ge\delta$. Set $B_0=\bigcap_s\ker(\alpha_s P_1)$ and choose $b_j\in\ker P_2$ with $\alpha_s P_1 b_j=\mathbf1_{s=j}$. On $B_0$ both projections land in $Q=\bigcap_s\ker\alpha_s$. There one may perturb them slightly to an arbitrary generic pair into $Q$, preserving all required nonzero minors. The pencil on $B_0$ now has target dimension $K-\delta$ and source dimension $b-\delta$, with difference $D$. Its kernel in $G\otimes B_0$ has dimension $m-\delta$ and is spanned by rank-one vectors by the companion example of the even paper. At the first direction $g_2$ choose $\delta\le D$ independent such products; extend to a basis by other rank-one vectors. This is possible with the remaining first directions distinct and finite because the rank-one products at generic finite parameters already span, by that same example and openness. The pencil at $g_2$ is surjective generically, so the $\delta$ chosen products can be perturbed to distinct nearby first directions by solving with fixed free coordinates, keeping independence. These are the regular twins.

Initially the partner products $g_2\otimes b_s$ lie in the kernel. As the twin first directions move to $g_2+\gamma_s g_1$, change $P_2 b_s$ to $-\gamma_s P_1 b_s$. This preserves the required quotient realization: all partner products lie in the kernel, the $\delta$ independent $P_1 b_s$ modulo $Q$ ensure surjectivity, and $\alpha_s$ restrict on the partner axes exactly to the required annihilating covectors. All full-rank conclusions survive the small change; the rank constraint on $P_2$ was only needed for the existence test before perturbing. Thus the full-rank open for detecting $F_G$ meets the actual paired stratum.

Intersecting both directional opens and invoking the genuine first-order dependency criterion proves tangent surjectivity in the imbalanced odd case. Together with the unpaired capacity cases this proves all strict four-row H3 on paper, not a Lean or official-checker statement and not a proof for arbitrary first dimension.
