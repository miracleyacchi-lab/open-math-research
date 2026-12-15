# A freed graph coordinate in the actual normal model

**M.** For \(3\le d\le b-1\), the graph model underlying the December 4 full-normal-sums theorem can use \(a-3\) freely and independently adjustable graph coordinates at up to \(b\) distinguished labels, rather than \(a-4\). Its base dimension is \(b+d+1\); any subset of \(t\) base normal \(d\)-planes has span dimension \(\min(dt,b+d+1)\) on a simultaneous nonempty open. For the application below only \(d\le b-2\) is needed. This gives the arbitrary-remainder period theorem with the weaker condition \(a\ge s+3\) for \(d\ge3\). The other arithmetic conditions, including the Plücker stabilization bound and the overlap distinguished-label count, are unchanged.

## Actual pairs and graph rank

In the pinned December 4 `Friedland/Research/2026-12-04/full-normal-sums-gale-period/PROOF.md`, take \(F\subset B^*\) of dimension \(f=d+1\) containing the all-ones functional \(\beta\), instead of dimension \(d+2\). Retain its \(b\) distinguished labels \((w_i e_0+v_i e_2+e_3,y_i)\), with the \(y_i\) the standard coordinate basis and \(v_i\) distinct. Retain the \(b-1\) eigenbasis labels \((e_1+\theta_j e_0,z_j)\) for \(L_1:B\to\ker\beta\) and the \(b-f\) annihilator labels with first factor \(e_0\). **Omit** the mixed label \((e_0+e_1,(I-L_1)^{-1}g_0)\). The extra annihilator label resulting from reducing \(f\) by one compensates exactly. Use the same \(b-1\) eigenbasis labels for each additional first row. Thus the number of actual pairs is
\[
 b+(b-1)+(b-f)+(a-4)(b-1)=ab-(a+b-2)-d =r .
\]

All radial equations now identify \(W\) with \((R,Q;c_1,c_4,\ldots,c_{a-1})\) as follows:
\[
 H_0=R\in F,\qquad H_2=Q\in B^*,\qquad
 H_3(y_i)=-w_iR(y_i)-v_iQ(y_i),\qquad
 H_j=-R L_j+c_j\beta\ \ (j=1,4,\ldots,a-1).
\]
Indeed in each eigenbasis row the equation determines the restriction to \(\ker\beta\); its single remaining scalar is free. Every displayed parameter assignment satisfies all equations, so \(\dim W=b+d+1+(a-3)=E\). At a distinguished pair \(i\), the normal equations are exactly
\[
 R(y_i)=Q(y_i)=0,\qquad
 Q(y_j)=\frac{w_j-w_i}{v_i-v_j}R(y_j)\quad(j\ne i),\qquad
 c_l=R(L_l y_i)\quad(l=1,4,\ldots,a-1).
\]
These follow by requiring \(H(-,y_i)=0\) and \(H(w_i e_0+v_i e_2+e_3,-)=0\) and are also sufficient. In particular the base normal plane is parameterized by \(R\in F\) with \(R(y_i)=0\), of dimension \(f-1=d\). Each \(R(L_l y_i)\) is an independently arbitrary functional on this plane: choose the \(i\)-th column of \(L_l\) and adjust by a multiple of \(y_i\) to impose \(\beta(L_l y_i)=0\), which does not change the functional. Independence uses only that the \(y_i\) are a basis. The simple-spectrum opens required for the eigenbasis pairs intersect all nonempty rank-minor opens as in the pinned model.

The base normals are precisely the earlier enlarged Cauchy graph subspaces **before** the additional hyperplane cut. The proof of equation (5) in that paper's Section 3 depends only on \(f\ge4\), \(f\le b\), and gives span rank \(\min((f-1)t,b+f)\). Both hypotheses hold here for \(d\ge3\) and \(d\le b-1\). In detail it specializes \(F\) to a partition-indicator space, groups the selected labels as evenly as possible among the \(f\) nonempty blocks, and shows each target group has the maximal rank of its rectangular Cauchy matrix with a constant extra row. Distributing the extra unselected coordinates among unsaturated groups gives rank \(\min((f-1)t,b+f)\). This is the input before the old hyperplane selection, not a new independent-position assumption about the resulting actual normals.

## Complete \(d=3\) layer: general range

For \(d=3\), all \(a=4\) cases are covered by the archived all-four proof. Let \(a\ge5\) and \(b\ge11\). Since \(d\le b-2\), all full-normal-sum inputs apply. If \(E\bmod3=0\), use the usual single-row direct sums. For \(E=3m+1\) apply the remainder-one proof: \(E=a+b+1\), so \(m=(a+b)/3\le2b/3\) and \(m+3\le b\). If \(E=3m+2\), use the arbitrary-remainder proof with the freed coordinate: \(s=2\), \(v=3\), \(q=2\), \(a\ge s+3\), and \(m=(a+b-1)/3\). Then \(m-1+v+q=m+4\le b\) since \(b\ge11\). The Plücker capacity condition is
\[
 r-2\ge3m+\binom62-1 =3m+14 .
\]
Using \(r=ab-a-b-1\) and \(3m=a+b-1\) this is \(ab\ge2a+2b+16\), which holds for \(a\ge5,\ b\ge11\). Thus all \(b\ge11\) are proved by genuine tangent spanning; the remaining \(5\le a\le b\le10\) are separate finite literal certificates.
