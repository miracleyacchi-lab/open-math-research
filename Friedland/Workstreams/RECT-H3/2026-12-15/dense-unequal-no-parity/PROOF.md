# Dense unequal transfers: no parity, width, or frequency restriction

**Target.** RECT-H3, Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. A partial paper proof over the complex numbers. We use the actual first-order map of [coupled slices](../sliced-matching-transfer/PROOF.md), at 03c85198c6c08a76d30fb3dbbb3732413e8a251b; neither its equal-count nor its directed matching hypotheses are assumed. The assignment and simultaneous tie-breaking below are new arguments for the positive-residual regime. No Lean verification or assertion for all H3.

## Theorem and routing

Let \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(r=\lceil abc/(L+c)\rceil=kc+y\), \(0\le y<c\), \(d=ab-r-kL\) and \(S=yL-cd\ge0\). Suppose
\[
d>0,\qquad k(k-1)\ge L+1+\lceil S/c\rceil .
\]
Then the required tangent span is full. No parity or additional size or frequency conditions are imposed.

First \(0<y<c\), \(d<L\). Since \(r>kc\), the strict inequality \(ab>k(L+c)\) holds. In particular \(k(a-1)<b(a-2k)\), so \(a>2k\) and \(b\ge3k\) (use \(a\le b\) and \(a>k(2b-1)/(b-k)\)). In fact \(a\ge2k+3\): if \(a\le2k+2\), the latter bound \(k(a-1)<b(a-2k)\) implies \(b>k^2+k/2\), whereas the density hypothesis gives \(b\le k(k-1)+1-a\). Hence \(L\ge5k+1\) and the density hypothesis forces \(k\ge7\); also \(A=c\ge3k+1\ge22\).

Use \(A\) output slices, with other spaces \(Y,Z\) of dimensions \(a,b\). At positions \(i=1,\ldots,A\) define
\[
h_i=\lceil iy/A\rceil-\lceil(i-1)y/A\rceil,\quad K_i=k+h_i,\quad
J_i=K_i(K_i-1),\qquad F_i=J_i+d-h_iL.
\]
All \(F_i\) are nonnegative. Extend \(h_i\) periodically. Choose \(g=3\) or \(-3\) so that \(u=\{gy/A\}\le1/2\), and pair position \(i\) with donor \(\pi(i)=i-g\bmod A\). Use
\[
D_i=J_{\pi(i)}-\lfloor iS/A\rfloor+\lfloor(i-1)S/A\rfloor .
\]
Write \(t=iy/A\). The prefix discrepancy is exactly
\[
\Delta_i=\sum_{v\le i}(D_v-F_v)
=L(\lceil t\rceil-t)+\{iS/A\}
+2k(\lceil t-u\rceil-\lceil t\rceil).
\]
Indeed the shifted high-bit sum telescopes to \(\lceil t-u\rceil\). The last difference of ceilings can only be \(0,-1\); it equals \(-1\) only if \(0<\{t\}\le u\), when \(L(\lceil t\rceil-t)\ge L/2\ge2k\). Consequently \(0\le\Delta_i<L+1\), and \(\Delta_0=\Delta_A=0\). Since \(D_i\ge L+1\), route \(D_i-\Delta_i\) columns from donor \(\pi(i)\) to receiver \(i\), and \(\Delta_i\) to receiver \(i+1\) when positive. Incoming totals are \(F_i\). As a bipartite graph of donor and receiver copies this is a forest contained in a path. On the **owner** labels, directed edges have cyclic offsets \(\{3,4\}\) or \(\{-3,-2\}\), so there is no loop, reverse pair or transitive triangle since \(A\ge22\).

## Transfer and leading assignments

Start with \(K_i\) marks \((e_i,y_{it},z_{it})\) on slice \(i\). All first-axis arms are present. Modulo them, the base cokernel at receiver \(j\) is
\[
C_j=((Y/Y_j)\otimes(Z/Z_j))/\langle \bar y_{it}\otimes\bar z_{it}:i\ne j\rangle,
\]
where \(Y_j,Z_j\) are the local factor spans. The basis tests below establish \(\dim C_j=(a-K_j)(b-K_j)-(r-K_j)=F_j\) with the prescribed specializations. Perturb the first factors to \(e_i+\epsilon\sum_j d_{ji,t}e_j\) with zero coefficients on nonedges. The difference of the two base directions producing \(y_{it}\otimes z_{iu}\), \(t\ne u\), gives after division by \(\epsilon\) the column
\[
(d_{ji,t}-d_{ji,u})[\bar y_{it}\otimes\bar z_{iu}]\quad\text{at }j.
\]
These are genuine differences of the variations of the third factor at \(t\) and second at \(u\). Surjectivity onto the base cokernel suffices by specialization.

At a donor with two neighbors, call them left and right in path order. Set \(d_{\rm left,t}=\delta^{K_i t}\), \(d_{\rm right,t}=\delta^{K_i-t}\), numbering labels \(1,\ldots,K_i\) at that donor. For \(t<u\) the difference of the left and right valuations is \(K_i t-K_i+u\), distinct for all unordered pairs. At a one-neighbor donor use distinct constants. Retain precisely the outgoing total of columns. For an even total retain both orders of that many half-pairs. For an odd total retain both orders of \(\lfloor D/2\rfloor\) pairs and one orientation of a further pair, placing this singleton at the boundary so that it goes to the neighbor with odd load: sort the retained pairs by increasing valuation difference and select the singleton at the end of the left block or beginning of the right block respectively. This is possible by first choosing \(\lceil D/2\rceil\) distinct unordered pairs and sorting them.

Expand the square determinant by receiver row groups. Every contributing term has the prescribed loads because vertex sums determine every edge count in a forest. The least possible valuation sends the least-cost columns left and the rest right. The only ties are at donors whose two loads are odd: one unordered pair has to split, and its orientations may be interchanged. Fix one desired orientation for each split. The following construction makes the opposite assignment vanish at the left receiver, while retaining nonzero determinants for the desired assignment.

## Killing the wrong orientation

For each tie, write \(i\to j\) for its donor and left receiver. The \(i\)'s are distinct and the \(j\)'s are distinct. Let \((T,U)\) denote the ordered cross that is **not** to be sent to \(j\). Match each tie injectively to an owner \(h\) different from and nonadjacent to both \(i,j\) in the undirected owner graph. Indeed each owner has degree at most four, so a tie forbids at most ten owners, and each owner is forbidden by at most ten ties. A set of at most \(A-10\) ties has enough neighbors, and any larger set has more than ten ties and hence all owners as neighbors. This proves Hall's condition.

For each tie choose two different labels \(t,u\) of \(j\) and one sacrificial label \(v\) of \(h\). Within each owner, its possible split pair \(T,U\), its possible pair \(t,u\), and its possible sacrificial label \(v\) are required to be disjoint. This uses at most five labels and is possible **after** the valuation choices. The only constraints on actual factors are
\[
 y_{hv}=\lambda y_{jt}+\mu y_{iT},\qquad
 z_{hv}=\lambda' z_{ju}+\mu' z_{iU}
\]
with separate parameters per tie. This is a common irreducible family: all right-hand labels are free and never sacrificial. At receiver \(j\) this outside diagonal projects to \(\mu\mu'\) times the wrong cross. Take \(\mu\mu'\ne0\) generically. Thus every least-valuation assignment using a wrong orientation has a zero column in the corresponding quotient.


## Nonvanishing for the chosen assignment

For each receiver \(r_0\) separately put \(B=a-K_{r_0}\), \(C=b-K_{r_0}\). It suffices to prove that the projected diagonals of all outside owners together with the prescribed incoming ordered crosses form a basis of the \(B\)-by-\(C\) rectangle. Their number is \(r-K_{r_0}+F_{r_0}=BC\). Call the at most two incoming donor owners heavy; all outside owners not heavy are light. We will use a separate specialization for this receiver on the common family. Allow coefficients to be zero for a witness of nonvanishing; the finitely many nonempty opens, including all generic coefficient conditions, subsequently intersect.

For each tie use the following prescriptions in this receiver's quotient.

1. If \(j=r_0\), retain the \(i\)-cross \((T,U)\) as the sacrificial diagonal. Its owner \(h\) is light. This is an **additional, distinct** heavy edge, because the wrong orientation was not selected on this receiver.
2. If \(h=r_0\), both \(i,j\) are light. Choose nonzero coefficients giving \(\bar y_{jt}=\bar y_{iT}\) and \(\bar z_{ju}=\bar z_{iU}\), so the sacrificial vector pair projects to zero on both sides. The four involved outside labels then contribute two two-edge stars, one with a common \(Y\) vertex and one with a common \(Z\) vertex.
3. In all other cases choose the sacrifice to be exactly the \(j\)-cross \((t,u)\) if \(j\) is light, and otherwise the \(i\)-cross \((T,U)\). In the latter case \(j\) is heavy, so \(i\) is outside and light: a reverse pair would result from \(i=r_0\), a transitive triangle from \(i\) heavy. Thus the two native endpoint labels used for this prescription always belong to a light owner.

These quotient prescriptions can be lifted. Choose fixed quotient maps with kernels of dimension \(K_{r_0}\), and lift the owner's free labels to independent kernel vectors. In case 2 the chosen linear combination for its one sacrificial label can be lifted to the remaining basis vector by adjusting the kernel part of one external free endpoint, on each side separately. This affects none of the prescribed projections. In every case the non-owner free vectors have arbitrary images except for the stated identifications; other sacrifices are determined by the equations. Disjointness of the endpoint labels prevents any further identifications.

Consequently the projected list is the edge set of the following simple bipartite graph, an edge representing one pure tensor. The heavy owners give subgraphs of disjoint \(K_i\)-by-\(K_i\) rectangles including their diagonals and the possible extra edge in case 1. In case 3, if \(h\) is heavy, its sacrificial label is identified separately with one native light \(Y\) endpoint and the other native light \(Z\) endpoint: the two light diagonals now attach one fresh \(Z\) neighbor to a heavy \(Y\) vertex and one fresh \(Y\) neighbor to a heavy \(Z\) vertex. There are at most two such pairs of attachments. If \(h\) is light in case 3, the native diagonals and sacrifice form a separate three-edge path. Besides these components and case 2's stars the other light diagonals are isolated. There are at least
\[
Ak-3(k+1)-3A-2\ \ge\ A
\]
isolated edges: exclude the receiver and heavy owners, charge at most three outside labels per tie (a sacrifice and its two used native endpoints), and allow two extra for case 2. Here \(A\ge3k+1,\ k\ge7\).

To see independence, use **the Z vertices** for basis colours \(1,\ldots,C\), each with capacity \(B\), assigning distinct colours to any two vertices sharing a \(Y\) neighbour. Here \(C=b-K_{r_0}\), \(B=a-K_{r_0}\ge k+2\). We first colour the Z vertices of the at most two heavy rectangles, including all their attachments when computing degrees. Each has degree at most \(k+2\): the wrong orientation is an edge within the rectangle, and at most one extra leaf can attach to its Z vertex. Give each heavy rectangle distinct colours internally. This is immediate with disjoint palettes if only one is present, or if their sizes \(K_1,K_2\) total at most \(C\); in particular this always holds for \(b\ge3k+3\).

In the remaining case put \(p=b-3k\in\{0,1,2\}\), and \(w=K_1+K_2-C>0\). In each heavy rectangle take its \(w\) lowest-degree Z vertices. We claim the sum of the two \(w\)-th smallest degrees is at most \(B\). If it were larger, the total degree of heavy Z vertices would be at least
\[
\min(K_1-w+1,K_2-w+1)(B+1)\ge(C-k)(B+1).
\]
But that degree is at most \(F_{r_0}+K_1+K_2+3\le F_{r_0}+2k+5\): count the selected incoming crosses, diagonals, at most one additional wrong cross and at most two attached leaves. From \(a>3k-k(p+1)/(2k+p)\), we have \(a\ge3k\) when \(p\le1\) and \(a\ge3k-1\) for \(p=2\). If \(h_{r_0}=1\), the upper bound is at most \(k^2+3k+4\) whereas the lower is at least \((k-1)(2k-1)>k^2+3k+4\). If \(h_{r_0}=0\), the upper is at most \(k^2+7k+6\) since \(L\le6k+2\); the lower is at least \(k(2k+1)>k^2+7k+6\), using the bounds on \(a\) separately for \(p\le1\) and \(p=2\). These inequalities hold for \(k\ge7\). This contradiction proves the claim. Thus pair those \(w\) vertices across rectangles arbitrarily and share a colour for each pair, leaving other colours disjoint. No two paired vertices share a Y neighbour since the rectangles and their attachments are disjoint.

For each of the at most two fresh Z vertices attached to heavy Y vertices use a distinct colour outside its heavy owner's palette. There are at least \(C-(k+1)\ge k-2\) such choices, each containing at most one vertex of the other heavy rectangle; at most one can be saturated since the other rectangle's own degrees before attachments are at most \(k+1<B\), and it has at most one attachment to a heavy Z vertex. Hence suitable colours exist. On each remaining path or star put its possible degree-two Z vertex first on a colour with at least two vacancies; give a degree-one vertex a colour different from a previous vertex sharing its Y. For a star with two degree-one vertices choose distinct colours. At every such step there are more than \(A\ge\max(B,C)\) vacancies since the isolated edges have been reserved, so the choices exist. Fill remaining capacities with the isolated edges. Assign distinct Y vertices generic full-spark vectors of dimension \(B\). Each colour now gives \(B\) independent vectors and the desired basis follows.

The joint open therefore makes all selected receiver determinants nonzero. At least valuation precisely the chosen assignment survives, since every orientation swap is killed by its designated outside diagonal. Its coefficient is a product of the nonzero receiver determinants and nonzero scalar leading coefficients up to sign. This proves full cokernel transfer, hence full rank for genuine tangents. Interpolating a nonzero \(abc\)-minor of degree at most \(2abc\) gives the prescribed fixed integer factors. The specialization resolves the orientation ties in this range only; small capacities and the unrestricted global theorem are not addressed here.
