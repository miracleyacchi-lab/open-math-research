# Exact intermediate graph triple theorem

2026-12-08 JST. New actual-factor construction, with a separate independent review in `../core/INTERMEDIATE_TRIPLE_FAMILY_AUDIT.md`. This proves an infinite slice of the intermediate marked range; it does not assert the false unrestricted expected-corank formula for every intermediate triple format.

## 1. Statement

Let s>=1, e>=0, c>=1, and E>=0 be integers, and set

\[
b=2s+e,\qquad t=3s,\qquad c\ge\max(b,3s).
\]

In A tensor B tensor C, with dimensions3,b,c, take t generic full tangent points and E generic first-arm-only probes A tensor y tensor z. Their exact generic conormal dimension is

\[
\boxed{
\left[3bc-t(b+c+1)-3E\right]_+
=3\left[s(c-2s-1)+e(c-s)-E\right]_+.
}
\tag{1}
\]

The quantity in the second bracket is an integer. For s>=2 and e<s, the range 2s<=b<3s lies in the intermediate marked range b<t<2b-1. The case s=1,e=0 lies on the earlier overmarked boundary t=2b-1. The theorem also permits e>=s, where it overlaps the earlier ordinary marked theorem.

## 2. One common system of actual own points

Decompose

\[
B=B_1\oplus\cdots\oplus B_s\oplus
\mathbb C f_1\oplus\cdots\oplus\mathbb C f_e,
\qquad \dim B_j=2.
\]

Fix a basis y_{j,0},y_{j,1} in B_j. Choose a diagonalizable linear map T_j on A* with three distinct eigenvalues lambda_{j,i}. Let x_{j,i} in A, i=1,2,3, be an eigenbasis of the transpose map T_j^*, with the corresponding eigenvalues. Assign the own points

\[
\bigl(x_{j,i},\ y_{j,1}-\lambda_{j,i}y_{j,0},\ z_{j,i}\bigr),
\]

where the3s vectors z_{j,i} are different coordinate vectors of C. The remaining c-3s coordinate vectors are unmarked.

The C-arms of these points first constrain every column of a conormal tensor to

\[
L=L_1\oplus\cdots\oplus L_s\oplus(A^*)^{\oplus e},
\]

where each three-dimensional graph block L_j consists of the two evaluations

\[
F(-,y_{j,0})=v,\qquad F(-,y_{j,1})=T_jv,
\qquad v\in A^*.
\]

The rank-one spans generating these constraints are independent, by their disjoint B supports and the eigenbasis in each support.

At a marked column z_{g,i}, the remaining own A and B arms have the following exact effects:

* In L_g, the A arm requires T_gv=lambda_{g,i}v. The B arm then requires v(x_{g,i})=0. The simple eigenvalue and the dual eigenbases imply v=0.
* In L_j with j!=g, the A arm is already zero by B support. The B arm requires
  \[
  v(x_{g,i})=v(T_j^*x_{g,i})=0.
  \]
  For generic choices these two constraints are independent, leaving one line.
* In each singleton B coordinate, the B arm leaves the plane x_{g,i}^perp in A*.

Every unmarked C column retains the whole space L. Thus a marked column has dimension s-1+2e, and an unmarked column has dimension3(s+e). The resulting own conormal dimension is

\[
3s(s-1+2e)+(c-3s)3(s+e)
=3[s(c-2s-1)+e(c-s)]
=3bc-3s(b+c+1).
\tag{2}
\]

It equals the parameter-count lower bound. In particular the own specialization already has the generic expected rank.

## 3. The foreign triples of lines are independent simultaneously

For each ordered pair j!=g, identify L_j with A* by evaluation at y_{j,0}. The three foreign marked columns are the lines

\[
\ell_{j;g,i}=\operatorname{Ann}\langle x_{g,i},T_j^*x_{g,i}\rangle,
\quad i=1,2,3.
\]

Their independence is a nonempty open condition on the common eigenbasis/eigenvalue parameters. To verify nonemptiness for one ordered pair, take T_j diagonal with eigenvalues1,2,3 and take the foreign eigenbasis

\[
x_{g,1}=(1,1,0),\quad x_{g,2}=(1,0,1),\quad
x_{g,3}=(0,1,1).
\]

This is an independent basis. Its three annihilator lines are the three different coordinate lines of A*, up to nonzero scalars. The foreign map T_g can have this basis and any three distinct eigenvalues.

All ordered-pair determinants are therefore nonzero rational functions on the SAME irreducible product of invertible eigenbases and distinct eigenvalues. Clearing the basis determinants does not change their nonvanishing. Their finite product is nonzero. Consequently the own points can be chosen once so that every required foreign triple is independent simultaneously. This does not presume that independently selected residual spaces can be imposed on shared marks.

## 4. An actual ordered probe list with optimal every-prefix rank

First fix own parameters in the preceding common open.

For a graph block L_j, use probes supported on B_j and evaluated at y_{j,0}:

* One coordinate probe for each unmarked C column kills its three free graph coordinates.
* For each foreign own group g!=j, one probe whose C vector is z_{g,1}+z_{g,2}+z_{g,3} kills the three scalar coefficients on its independent lines.

These probes affect different column groups, so each contributes exactly three new independent equations. Their number is

\[
(c-3s)+(s-1)=c-2s-1.
\]

For one singleton B coordinate, use one coordinate probe for each unmarked column. For a marked triple g, its variables lie in the three planes x_{g,1}^perp, x_{g,2}^perp, x_{g,3}^perp. Use the two C coefficient rows

\[
(1,1,0),\qquad(0,1,1).
\]

The first probe has rank3 because two distinct planes span A*. The kernel of both probes consists of (v_1,v_2,v_3)=(-v,v,-v) with v in the intersection of all three planes. That intersection is zero since the x_{g,i} form a basis. Therefore the two probes have ranks3 and6 on their successive prefixes. This singleton coordinate needs

\[
(c-3s)+2s=c-s
\]

probes in total.

All graph and singleton components have disjoint B support. Concatenating these probe lists gives exactly

\[
E_0=s(c-2s-1)+e(c-s)
\]

probes, with every prefix of length E<=E_0 having rank3E on the own conormal. For E>=E_0 add arbitrary probes after saturation. This proves (1) by the usual nonzero-minor open and the matching parameter-count upper bound. Every probe is an actual product y tensor z.

## 5. A uniform perfect-format consequence

Let n>=3 be odd, let b>=2s and c>=max(b,3s), and suppose

\[
bc\le s(n+b+c-2),\qquad r=ns.
\tag{3}
\]

Split the n-dimensional first factor into (n-3)/2 pairs and one triple. Give each pair2s own full points and give the triple3s own full points. There are exactly ns=r total points. Each pair lies in the ordinary exact pair range2s<=b. The triple satisfies this theorem with e=b-2s. Every group sees r-t external first arms, and its local parameter slack is nonnegative by (3). Hence every local map is full. Equality in (3) is the perfect-format subcase.

These local minors coexist on the same irreducible space of actual points with their prescribed first-factor group supports. For any one group, all outside long factors remain free to realize its supported probe witness. Taking the product of the finitely many nonzero minors proves a common full tangent map. This is the same actual-group gluing principle as in the predecessor pair/triple theorem.

In particular, let a,m be odd, a>=7 and m>=a+1. If the critical rank R_a(m) is divisible by m, write R_a(m)=sm. Then all the hypotheses in (3) hold for (n,b,c)=(m,a,m). The dimension inequality in (3) follows from criticality. To check the two capacities, note that the real critical ratio is less than am/2 and at most m^2/3, respectively. If 2s>a then sm exceeds the first bound by at least m/2>1; if 3s>m then sm exceeds the second bound by at least m/3>1. Either contradicts the error of less than one in a ceiling. Thus 2s<=a and3s<=m. Consequently **every such odd square with m dividing R_a(m) is proved** by this construction.

If the split dimension n is even, pairs alone give the same global conclusion under b>=2s and bc<=s(n+b+c-2), without the triple capacity c>=3s. Thus the divisibility argument also extends to even widths; the following explicit parameter description focuses on the odd-square case.

This divisibility family has an exact arithmetic description without scanning widths. Put b=a-2. Since r=sm has slack

\[
\sigma=m\{s(a+2m-2)-am\},
\]

and 2m<a+2m-2<3m in the ordered range, criticality is equivalent to

\[
s(a+2m-2)-am=k,\qquad k\in\{0,1,2\}.
\]

Therefore all such widths are precisely the eligible odd integers

\[
\boxed{m=\frac{s(a-2)-k}{a-2s},\quad
1\le s\le(a-1)/2,\quad k\in\{0,1,2\},\quad m\ge a+1.}
\tag{4a}
\]

Equivalently, let d=a-2s be a positive odd divisor of a(a-2)-2k, and take

\[
m=\frac{(a(a-2)-2k)/d-(a-2)}2
\]

when the parity and ordered-width conditions hold. For an odd width, k has the parity of s-1.

For a simple explicit perfect subfamily, choose an odd integer s>=3 and put

\[
\boxed{a=2s+1,\quad m_0=s(2s-1),\quad r_0=sm_0.}
\tag{4}
\]

Permute the format to (n,b,c)=(m_0,a,m_0). The conditions in (3) hold, and the exact denominator is a+2m_0-2=a(a-2). Thus (4) is an actual critical full-span family with unbounded a and width of order a^2/2. It lies below the general quadratic tail for large a. No literature-priority assertion is made.

## 6. Exact forward intervals from the perfect square family

For (4), width-two growth gives actual span at

\[
m=m_0+2j,\qquad r=r_0+aj\qquad(j\ge0).
\]

The exact slack is j(a-2), so this count is critical precisely when

\[
\boxed{j(a-6)<a(a-2).}
\tag{5}
\]

The width-one border budget at that source has gap

\[
r-s(m-\lfloor s/2\rfloor)
=j+s\lfloor s/2\rfloor\ge0.
\]

After adding s+1 points, the next width is m_0+1+2j and the exact slack is a(s+j). Its critical-count condition is

\[
\boxed{(a-4)j<a(s-1)+2.}
\tag{6}
\]

Thus (5) and (6) give explicit parity intervals from every member of the unbounded perfect family, using actual growth theorems and strict ceiling gates. For a>=7, the two integer upper endpoints are floor((a(a-2)-1)/(a-6)) and floor((a(s-1)+1)/(a-4)), respectively.

These intervals do not fill all the pre-tail widths. The theorem supplies a new explicit infinite local partial-rank family and the stated global consequences, with the previously identified intermediate defects outside its hypotheses still retained.
