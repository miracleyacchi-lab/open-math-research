# A marked interpolation block and arbitrary ordinary heights

**M.** This is a full-record dominance theorem, not a count of abstract tangent planes. It replaces the private-slot budget of HIGHER by two explicit packing inequalities in a different specialization. Work over $\mathbb C$.

## 1. Statement

Let $3\le k<a\le b$, $L=a+b-2$, $L<E<ab$, $f=E-L$. Pick $k\le M<b$ and set
$$
 B=b-M,\quad t=a+M-2,\quad s=a-k,\quad
 q_0=1+\lfloor f/B\rfloor,\qquad h=1+\lceil f/B\rceil.
$$
Suppose $h-1\le k$ and
$$
 \begin{split}
  (k-q_0)(h-1)&\le a-1,\\
  aM-t-k&\le \left\lfloor\frac{ks}{h-1}\right\rfloor+
       (M-k)\left(s+\left\lfloor\frac{a-1}{h-1}\right\rfloor\right).       \tag{1}
 \end{split}
$$
Then the joint $k$-mark record of SECOND §1 is dominant, with all crossed cells fixed by domain reparametrization. In particular the scalar defect tests of HIGHER §§1–2 apply without needing the reserve hypothesis of HIGHER §3. When $h=2$, (1) reduces simply to
$$
                   (a-k)M\ \ge\ (k-1)(a-2).
$$
There is no integrality, equal-height or slot-allocation hypothesis on the remaining $B$ columns.

Recall the setup. Fix the $k$ products $e_i\otimes e_i$ of the ordered bases of $X=\mathbb C^a$ and $Y=\mathbb C^b$. The domain $\mathcal D$ is the span of the coordinate cells in the first $k$ rows or columns, excluding the $k$ marked diagonals. Its subdomain $\mathcal D_i$ is the $i$th row and column without their common diagonal. Cells $(i,u)$ with $i,u\le k,\ i\ne u$ are crossed, and the others are private to their respective $\mathcal D_i$ or $\mathcal D_u$. The claim concerns the restrictions to $\mathcal D$ of actual quotients $\Phi:X\otimes Y\to V$ of dimension $E$ by independent lists of $ab-E$ rank-one products including the marks. We allow all quotient bases and all invertible changes on $\mathcal D$ preserving each $\mathcal D_i$ and fixing the crossed cells. The resulting maps are dense in $\operatorname{Hom}(\mathcal D,V)$.

## 2. A differential test

The following is the joint-domain form of the argument of POLES §1; fixed marks are not varied. Vary the remaining ordered products freely, the quotient basis and the allowed domain changes, at a point with independent products. If the differential is not onto, there is a nonzero cotangent annihilator $T:V\to\mathcal D$. Extend the codomain by the coordinate inclusion $\mathcal D\hookrightarrow X\otimes Y$, and write $T_{iu}$ for each coefficient covector. The quotient basis variations give $\Phi T=0$. Thus $T$ is the sum of rank-one products tensored with unique covectors. The $k$ mark coefficients merely cancel the marked diagonal entries and are determined by the other coefficients. Write these other terms as $R_\nu\otimes\beta_\nu$, where $R_\nu=x_\nu\otimes y_\nu$ is a non-marked product.

Infinitesimal motion of one non-marked product, using $\dot\Phi R_\nu=-\Phi\dot R_\nu$, gives
$$
 \beta_\nu\Phi(X\otimes y_\nu)=0,\qquad
 \beta_\nu\Phi(x_\nu\otimes Y)=0.                           \tag{2}
$$
The domain restriction and the allowed change at any single private cell give
$$
 \begin{array}{ll}
 T_{iu}=0 &i,u>k,\\
 T_{iu}\Phi(\mathcal D_i)=0&i\le k<u,\\
 T_{iu}\Phi(\mathcal D_u)=0&u\le k<i.
 \end{array}                                               \tag{3}
$$
Indeed we may add to that private cell any vector of its subdomain, leaving all others fixed. At every cell in (3) the value is $\sum_\nu x_{\nu i}y_{\nu u}\beta_\nu$. There is no constraint of this type at a crossed cell. If (2)–(3) force all non-marked $\beta_\nu$ to vanish, the mark coefficients vanish as well. The differential is then surjective and the map dominant. All variations are in the original product and quotient bundle, not just within the specialization used next.

## 3. Block specialization and targets in the marked block

Use one marked group of $M$ columns containing the first $k$ and $B$ further singleton columns. Its quotient has dimension $t$, and a singleton has height $q_0$ or $h$ with sum of all singleton heights $B+f$. These integers exist by division with remainder; if $q_0=h$ all heights are equal. They lie between $1$ and $a$. The total dimension is $t+B+f=E$.

On the marked group take the marks and $aM-t-k$ general additional products supported in this group. For a general such list the kernel products are independent; the quotient sends the affine tangent of each of these products onto the full marked quotient. Indeed, for any one of the products, all the other product projections generically span the quotient by its tangent, of dimension $(a-1)(M-1)=aM-t-1$. To see this first with no fixed marks, take the chosen product at a coordinate cell and take all products on the opposite rectangle. This is an open rank test, and independence of the full list follows there as well. Intersect these nonempty opens over the list and the open of independent first and second factors of the first $k$ marks. A change of the two bases normalizes these marks without changing the tests. Thus they hold generically also with the specified marks. This argument includes the marked products themselves, so $\Phi(\mathcal D_i)$ contains the full marked quotient for every $i\le k$.

On each singleton take $a-q$ products with general first vectors and second vector that column, so its quotient is a general surjection $F:X\to\mathbb C^q$. Use the direct sum of all these quotient maps. The tests (2)–(3) split over ordered source and target groups, by the support of $y_\nu$ and the target component of $\beta_\nu$. In fact the second equation of (2) splits by test column, the first affects only the source group as target, and all subdomains are spanned by individual cells.

When source and target are both the marked group, (2) kills the covectors by the tangent property above. When the source is a singleton and target the marked group, the entire contribution to $T$ vanishes by (3): there are only unselected or private cells in this source column, and each private subdomain covers the marked quotient. Independence of the singleton products kills their covectors in this target. When both groups are the same singleton, the first equation of (2) gives the result since $F$ is onto.

## 4. A singleton target and separate source columns

Take a singleton target with map $F$, of height $q$. If $q=1$, the second equation of (2) already kills each covector from a different source, since $F x_\nu\ne0$ generally. Assume $q\ge2$. It suffices to establish each ordered-pair test on some specialization of its sources and target. These tests concern the rank of the linear system on the component covectors, a nonempty open once witnessed. The factors in different groups are independent parameters, and the product of the parameter spaces is irreducible. Thus the tests can be witnessed separately and all their opens, together with the independence and rank conditions of §3, intersect. In particular specializations for a rank test need not on their own obey the other opens.

For any source column $u>k$, use up to
$$
                 s+\left\lfloor\frac{a-1}{q-1}\right\rfloor                  \tag{4}
$$
products whose second vector is $e_u$. For each one the unknown $\beta_\nu$ kills $F x_\nu$. With no other products using this column the conditions (3) include
$$
 \sum_\nu x_{\nu i}\beta_\nu=0\quad(i>k),\qquad
 \sum_\nu x_{\nu i}\beta_\nu F e_i=0\quad(i\le k).              \tag{5}
$$
These force zero for general data. For the first $s$ products use the unselected coordinate vectors $e_i,\ i>k$. For the remaining products choose disjoint sets of $q-1$ indices from $2,\ldots,a$ and take as first vector the sum of the corresponding vectors plus $e_1$. For a selected index of the set, the scalar equation in (5) forces the associated extra covector to kill $F e_i$. For an unselected index use the vector equation in (5) paired with $F e_i$; the coordinate covector kills this by (2). Therefore the extra covector kills the $q-1$ images of its set and also $F e_1$ by (2). These $q$ vectors are independent for general $F$. The vector equations finish the coordinate covectors. Any shorter list follows by deleting products, i.e. restricting a full-column-rank system to fewer unknowns.

This suffices for any different singleton as source, since its count is at most $a-q_0$, which fits (4) by the first inequality of (1). Even if particular source vectors in the displayed test are dependent, the full-rank test is open in all the source vectors, and genuine independence is a simultaneous open since the actual singleton count is at most $a-1$.

## 5. Packing the marked source

The last case is a marked source and a singleton target. In each of its $M-k$ unselected columns we may use (4) exactly as before. For the selected columns jointly we can accommodate a further
$$
                      \left\lfloor\frac{ks}{q-1}\right\rfloor               \tag{6}
$$
products. Assign each of these products $q-1$ distinct selected columns, using consecutive entries of the cyclic list $1,\ldots,k,1,\ldots,k,\ldots$, never restarting the list between products. Each selected column occurs at most $s$ times, and within a product the assigned columns are distinct since $q-1\le k$. Let the second vector be the sum of the assigned column vectors and the first vector be general. For a selected column $u$ the private test in (3), using its row $u$ in the target, gives
$$
           \sum_{\nu:\,u\ \text{assigned}} x_{\nu i}\beta_\nu F e_u=0
                           \qquad(i>k).
$$
The unselected portions of these at most $s$ general first vectors are independent, so each corresponding $\beta_\nu$ kills $F e_u$. Together with $F x_\nu$ this yields $q$ independent vectors annihilated by the covector. Thus all covectors vanish. This packing does not interact with the separate unselected source columns because their second vectors are disjointly supported.

The second inequality of (1) guarantees enough total capacity even at $q=h$, and decreasing $q$ only increases the capacities. We may delete unused positions. Hence every ordered component test passes on a nonempty open, giving the claimed joint differential and dominance. The specialization has supplied only actual rank-one products. No inference from an abstract matching to genuine tangents is required.

**O.** Dominance here is an input to the charged incidence test. By itself it is not a proof for all critical dimensions.

