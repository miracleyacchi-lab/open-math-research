# Cyclic predecessor and two-cluster Cauchy transmission in the first negative layer

**M.** Put \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ J=r-2c\). For strict H3, suppose
\[
 E=2L+1,\qquad a\ge8,\quad b\ge a+2,\quad
 6\le\lfloor c/J\rfloor,\qquad 2\lceil c/J\rceil+2\le b .
 \tag{1}
\]
Then the actual critical tangent map is surjective, giving the original integer-grid witness. Here \(J>0\) follows from \(rL\ge cE\). The criterion proves, for example, all odd \(a\ge9\), even \(b>(a-1)^2\), and \(c=((a-2)b-3a+5)/2\), with no upper bound on either dimension. It is not all rounding in \(E=2L+1\), nor a general negative-layer theorem.

## 1. Literal conormal reduction and packet assignment

Give each of the \(c\) third axes two owner labels \(p_i,q_i\), cyclically indexed. Choose their third vectors \(e_i\) and \(e_i+\epsilon e_{i+1}\). Partition the axes into \(J\) consecutive packets whose lengths differ by at most one. Each extra label \(o\) has third vector the sum of the axes of its own packet. Let \(W\) be the common annihilator of all \(r\) first/second radial pairs, and \(K_i\subset W\) the subspace annihilating both arms at mark \(i\). Thus the unknowns \(F_i\in W\) obey
\[
 F_i\in K_{p_i},\qquad F_i+\epsilon F_{i+1}\in K_{q_i},\qquad
 \sum_{i\in I_o}F_i\in K_o.
\]
Comparison on the true crossing evaluations at \(p_i,q_i\) gives, after division by \(\epsilon\), the two exact additional consequences
\[
 F_{i+1}(x_{p_i},y_{q_i})=F_{i+1}(x_{q_i},y_{p_i})=0.
\]
Append these consequences to the system and take \(\epsilon=0\). Now each \(F_i\in K_{p_i}\cap K_{q_i}\) kills its predecessor's two crossings and the only coupled tests are the extra donor constraints, one per packet. We prove that each such packet has a nonempty actual factor open where this limiting linear system is injective. Its predecessor outside the packet exists because (1) and \(c>b\) imply \(J\ge3\). We will use coordinates for its \(2|I_o|\) owners and the preceding two marks. Equation (1) provides enough second-axis basis marks. This local witness does not prescribe other packets' first/second pairs afterward: the finitely many nonempty opens live in the same irreducible actual pair space and intersect there. The limit minor then persists at \(\epsilon\ne0\), where every appended equation was a true consequence.

## 2. A marked graph in the actual rank-one radial list

In the first factor use axes \(e_0,e_1,e_2,e_3\), one mixed and \(g=a-5\) ordinary additional rows. Fix \(b\) second basis marks \(y_j\) and \(\beta(y_j)=1\). At all distinguished marks use
\[
 x_j=(t_j^2+v_j\varphi_j)e_0+t_j e_1+v_j e_2+e_3 .
\]
Within each selected pair (and the preceding pair), use the same distinct positive \(t=t_i\), the same scalar \(\varphi=\varphi_i\), and \(v=0,1\) at the two marks. For any other distinguished coordinate use a distinct positive \(t_j\) different from all selected values and choose \(v_j,\varphi_j\) freely.

Partition the labels into \(f=a+2\) nonempty groups; \(F\subset B^*\) is the span of their indicators. Use \(b-f\) additional radial pairs \((e_0,y)\) spanning \(F^\perp\) in the second component. Write \(R\in F,Q_1,Q_2\in B^*\) for the e0,e1,e2 rows; the distinguished diagonal radial equations determine row e3 uniquely. Each graph row \(\ell\) is specified using a map \(M_\ell:B\to\ker\beta\): for the \(b-1\) eigenvectors \(z_\theta\) of its restriction to \(\ker\beta\), use true radial pairs \((e_\ell+\theta e_s,z_\theta)\), with source \(P\) the row on \(e_s\). This gives row \(-P M_\ell+c_\ell\beta\). The source is \(P=R\) except for one ordinary donor row, where \(P=Q_1\). For the mixed row add the fixing pair \((e_\ell+e_0,(I-M_\ell)^{-1}g_0)\) with \(\beta(g_0)=1\), giving \(c_\ell=-R(g_0)\). These are
\[
 b+(b-f)+(g+1)(b-1)+1=ab-2L-1=r
\]
actual radial pairs, with independent free coordinates \(R,Q_1,Q_2\) and the \(g\) ordinary \(c_\ell\)'s. The specially designated donor label \(o\) will be one nonzero-eigenvalue pair of the row with source \(Q_1\).

Consider a form in \(K_{p_i}\cap K_{q_i}\) for one packet pair. Its \(R,Q_1,Q_2\) vanish on both own columns. At each other column \(j\), comparing the first arm equations of the two owners gives the exact vertical solution
\[
 Q_{2j}=-\varphi_i R_j,\qquad
 Q_{1j}=-\left(t_i+t_j+v_j\frac{\varphi_i-\varphi_j}{t_i-t_j}\right)R_j .
 \tag{2}
\]
Indeed subtract the two equations, whose first/third coordinates differ by \(\varphi_i,v=1\) slope, then use either equation and the distinguished radial of column \(j\). The second crossing tests at the preceding pair reduce to \(R(y_{p_{i-1}})=R(y_{q_{i-1}})=0\), because the crossing evaluation is the corresponding \(R_j\) times \(\pm(\varphi_{i-1}-\varphi_i)\) (the two predecessor labels have the same \(t\)). We will arrange \(\varphi\)'s distinct, so no factor here vanishes. The other graph constraints on \(R\) are two mixed tests \(R(g_0+M_{\rm mix}y_{p_i})=R(g_0+M_{\rm mix}y_{q_i})=0\), and \(g\) ordinary tests \(P(M_\ell(y_{p_i}-y_{q_i}))=0\) after equating the two prescriptions of \(c_\ell\). Once they hold the ordinary scalars are uniquely fixed.

## 3. Two clusters and prescribed residual lines

Write the packet length \(q\ge6\); split it into consecutive left and right clusters of sizes \(\lceil q/2\rceil,\lfloor q/2\rfloor\). Put the outside predecessor in the left cluster. In either cluster the pairs alternate between two types of disjoint two-group supports: groups \(1,2\) of that cluster for one type and \(3,4\) for the other, always giving the two marks of a pair distinct groups of their type. No group is shared across the clusters. Hence each packet pair and its predecessor impose four distinct zero group coordinates on \(R\), leaving dimension \(f-4=a-2\). Refining groups only preserves this property; we will use refinement to obtain exactly \(f\) groups, keeping separate all \(v=0\) and \(v=1\) marks within these groups.

Prescribe a line for \(R\) at each pair as follows. For a regular pair take \(R_i\) equal to 1 on all \(v=1\) distinguished marks in the opposite cluster, 0 elsewhere. The first right pair is special (its predecessor is left); if \(q\) is odd also declare one left pair special. For each special pair choose a different \(v=0\) marked column not belonging to its own pair or predecessor, refine that column into a singleton, and prescribe \(R_i\) as its coordinate indicator. Such distinct choices exist: there are \(q+1\ge7\) \(v=0\) eligible pair columns before deleting at most two for each pair. The special choices leave at least two other \(v=0\) marks for the use below. The left and right clusters each have at least three pairs, so all eight initial groups occur. Refinements including at most two special singletons use at most ten initial groups. Place any unused coordinates into the groups or split arbitrary groups further to reach \(f\le b\); identify the opposite-cluster support with the union of its indicated refined groups. In particular one can start by placing unused columns in prescribed group types and retain at least the selected opposite-cluster \(v=1\) slots, with no effect on the test minor. The prescribed \(R_i\)'s vanish on all four required groups: this is immediate for regular pairs, while for special pairs singleton refinement excludes exactly their own and predecessor marks.

Choose two distinct nonspecial-output \(v=0\) marks and let \(z\) be the difference of their \(y\)'s, so \(z\in\ker\beta\) and \(Q_1(R_i)(z)=0\) for every prescribed line. Use donor mark \(x_o=e_\ell+e_1,y_o=z\) with \(M_\ell z=z\) in the donor row with source \(Q_1\). Start it at a rank-one projection \(M_\ell=z\otimes h\), \(h(z)=1\). In that limit the donor first-arm row \(Q_1(I-M_\ell)+c_\ell\beta\) reduces modulo \(\beta\) to \(Q_1(R_i)\) on each prescribed line.

There is no need to keep the rank-one projection exactly. Prescribe the differences \(M_\ell(y_{p_i}-y_{q_i})\) independently in \(\ker\beta\), arbitrarily close to their rank-one values, subject to giving nonzero functionals on the four-group-zero space that annihilate the designated \(R_i\). This is possible: (2) has all \(Q_1\)-diagonal coefficients nonzero at the relevant columns for generic \(\varphi\)'s, and its restriction to the four-group-zero space has image avoiding \(\beta\) (it vanishes on own columns); thus pairing with \(\ker\beta\) is onto its dual. The rank-one starting difference already kills \(R_i\). The fixed equation \(M_\ell z=z\) only prescribes a difference of two \(v=0\) columns, so independently adjusting the \(v=1\) column at each packet pair allows every prescribed pair difference, preserving \(M_\ell z=z\). The \(g-1\) other ordinary and two mixed constraints are then independently arbitrary functionals on the four-group-zero space and can complete the donor row's functional to the full annihilator of the designated \(R_i\). For the ordinary differences use free \(\ker\beta\)-values at distinct owner coordinates, and for the mixed rows use free \(g_0+M y_i\) of \(\beta\)-value 1, with the own coordinate adjusting the affine sum invisibly. Consequently the individual scalar residual spaces are exactly the lines prescribed in this witness.

## 4. Exact simultaneous transfer on the prescribed packet

It remains to prove independence of \(Q_1(R_i)\) modulo \(\beta\), which then persists for sufficiently small perturbations of the donor \(M_\ell\). On all common unselected-output \(v=0\) slots these forms vanish, whereas \(\beta\) is nonzero; it suffices to prove independence as forms. The special profiles each have their own nonzero coordinate at the chosen singleton by (2) (their entry is \(-(t_i+t_j)\ne0\)); ordinary profiles do not touch those slots. Among regular left pairs, \(Q_1(R_i)\) is tested on distinct \(v=1\) slots of the right cluster, and vice versa. The right size \(\lfloor q/2\rfloor\) bounds the number of left regulars by the extra special left pair when odd; the left size suffices for the right regulars. The two blocks act on disjoint columns and vanish on the other block's tests. Set the \(\varphi_i\) to distinct fixed small offsets plus \(0\) or \(\lambda\) according to left or right cluster. On each of these square test blocks the highest \(\lambda\)-coefficient in (2) is the Cauchy matrix \(\pm1/(t_i-t_j)\), with disjoint distinct lists of \(t\)'s. Its determinant is nonzero, proving the desired independence at generic \(\lambda\). All pair and predecessor \(\varphi_i\)'s can simultaneously be distinct and all \(Q_1\) coefficients needed in §3 nonzero (within either cluster choose arbitrary distinct offsets, where each resulting coefficient avoids one affine equality). The donor first-arm equation alone therefore kills all residuals in this packet.

The preceding calculations are regular in the graph parameters, so the full packet rank is an open witnessed condition there even before requiring simple spectra. For the donor \(M_\ell\) keep the affine condition \(M_\ell z=z\), but no longer keep the prescribed individual scalar tests or near-projector witness. Its simple-eigenvalue locus on \(\ker\beta\) is nonempty, and other graphs have independent nonempty spectral opens (with \(I-M_{\rm mix}\) invertible as required). These intersect the packet rank open on the irreducible parameter space. Thus the witness is realized by actual eigenpairs, with \(o\) one of those actual labels, and all remaining labels correctly counted. The actual packet-rank open in all first/second factors follows; no prescribed chart specialization is imposed on a different packet. Combine these opens and pass out of the \(\epsilon=0\) limit as in §1. This gives a full actual tangent minor; its total degree \(\le2abc\) gives the bounded integer-grid witness.

## 5. Explicit infinite band

For odd \(a\ge9\), even \(b>(a-1)^2\), take \(r_0=(a-2)b-2a+3\), \(c=((a-2)b-3a+5)/2\). Then \(J_0=r_0-2c=a-2\). The critical slack \(r_0L-c(2L+1)=(a-2)L-c\) is nonnegative and is \(<L+c\) exactly under \(b>(a-1)^2\), so \(r=r_0\) and \(E=2L+1\). The strict H3 inequalities on \(a,b,c\) hold, and \(\lceil c/J_0\rceil=b/2-1,\ \lfloor c/J_0\rfloor=b/2-2\). Thus (1) holds for this whole unbounded family. This does not cover the other admissible \(c\)'s with smaller \(J\), where the two-mark ownership bound can fail.
