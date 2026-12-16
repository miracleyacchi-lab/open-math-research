# Projective interpolation for the full marked records

**M.** This is a general differential dominance theorem. In contrast to a test on general abstract axes, the source of the map below consists of actual rank-one marks. Use the full-domain record of FOLDED_CROSSES §§2–3 and HIGHER §1 (under Friedland/Workstreams/RECT-H3/2026-12-16/half-billion-and-middle-strips and five-rows-and-third-width respectively at e4a9da0519249347ba7059daf27d2121e06b2634). Work over $\mathbf C$.

Write $X=\mathbf C^a,Y=\mathbf C^b$, $r=ab-E$, and take $3\le k<a\le b$, $r\ge k$. Choose positive integers $q_j\le a$ for the $b$ columns, with $\sum_jq_j=E+k$. Write $d\ge\max(2,\max_j q_j)$ for an integer with $d\le a$. For each output column $l$, suppose that for the other columns $j\ne l$ there are nonnegative integers $p_j,u_j$ with
$$
 \begin{gathered}
 p_j\le\min(q_j,k-1),\qquad u_j\le a-k,\qquad
 p_j+u_j\le\delta_j^*:=\min(a-d,\ a-1-(k-q_j)_+(d-1)),\\
 \sum_{j\ne l}p_j\ge(k-1)^2,\qquad
 \sum_{j\ne l}u_j\ge(k-1)d(a-k).                    \tag{P}
 \end{gathered}
$$
The assignments need not be the same for different outputs. Then the records of the genuine radial quotient on the $k$ marked pair tangents are dominant up to the row reparametrizations in FOLDED_CROSSES. Thus the full-domain incidence tests of HIGHER apply.

For use without a flow search, these integer conditions are equivalent, when all $\delta_j^*\ge0$, to the three inequalities from summing respectively
$$
 \min(\delta_j^*,q_j,k-1),\quad \min(\delta_j^*,a-k),\quad \delta_j^*
$$
against the two required totals and their sum. Indeed the two demands may be assigned to the columns with the indicated individual and joint capacities. The integral flow cut for both demands uses $\min(\delta_j^*,\min(q_j,k-1)+a-k)=\delta_j^*$. To see the equality, if $q_j\ge k-1$ use $\delta_j^*\le a-1$. Otherwise $\delta_j^*\le a-d\le a-k+q_j$ when $d\ge k-q_j$, while in general for $d\ge2$ one has $\delta_j^*\le a-1-(k-q_j)\le a-k+q_j$. In the stated flow equivalence we take $d\ge2$, as in the application. The separate cuts are the first two inequalities. This is also immediate by assigning the first demand in all positions not competing with the second before spending any shared position.

## 1. Independent projective conditions

For a general linear map $F:\mathbf C^{a'}\to V$ onto a space of dimension $d'\le a'$ and general vectors $x_1,\ldots,x_n$, the linear requirements
$$
                  A x_i\bmod F x_i
$$
on a variable map $A:\mathbf C^{a'}\to V$ are independent as soon as $n(d'-1)\le a'd'-1$. The first $k'\le\min(a',n)$ vectors may be fixed coordinate vectors: the simultaneous general linear group action and stability under basis change give the same assertion for any fixed independent first list and general remaining data.

Here is a proof. For $n\le a'$ this follows by independence of the vectors. Otherwise $v=n-a'>0$. Write $X_0$ for the matrix with columns $x_i$, $W$ for an $n$-by-$v$ basis matrix of its kernel, $w_i$ for row $i$ of $W$, and $Z=FX_0$. A dual dependence is a matrix of covectors $\phi_i$ with $X_0(\phi_i)_i=0$, $\phi_i Z_i=0$ for each column $Z_i$. Thus $(\phi_i)_i=W\Psi$ and the requirements on $\Psi$ are $w_i\Psi Z_i=0$.

They force $\Psi=0$ generically. Indeed $n\ge vd'+1$. Choose $vd'$ pairs $(w_i,Z_i)$ giving every coordinate product once and one more pair giving the negative of their sum (a pair of all-ones vectors with one sign changed). Pad with zero pairs. This gives $ZW=0$, both ranks full, and the required products span. Realize this witness by taking $X_0$ to be a quotient by the columns of $W$ and factoring $Z$ through it. The product-span condition is open at constant rank of $X_0$ and independent of the kernel basis; hence it holds for generic $F,X_0$, where no projected mark vanishes. The witness with padding is used only for this open condition. This proves the projective interpolation claim.

## 2. Linearizing a genuine quotient before the marked products

Fix the first $k$ marks as $(e_i,y_i)$ with $e_i$ the first coordinate vectors of $X$ and $y_i$ an independent general list in $Y$. Let $Y_s$ be their span, and split $X=P\oplus T$, $P=\langle e_i:i\le k\rangle$. Before killing these marked products, record the common map on
$$
         \widetilde{\mathcal D}= P\otimes Y\ \oplus\ T\otimes Y_s.
$$
The outside $r-k$ marks will be varied. At the point used to compute the differential, take $a-q_j$ outside owners in column $j$, with first vectors $x_{jm}$ independent and generic, second vector the $j$th coordinate vector. The outside products are independent. The quotient by them has dimension $E+k$, and the quotient map is block diagonal with maps $F_j:X\to V_j$ onto spaces of dimensions $q_j$ killing precisely the corresponding owners. Vary the outside marks and the frame of this quotient, and allow independent precompositions on each marked row by automorphisms of $Y$ fixing $Y_s$ pointwise. These operations preserve every marked domain, all common cells and all selected radial lines. Nearby quotients and frames are ordinary regular maps in minor charts.

We show that the resulting differential to $\operatorname{Hom}(\widetilde{\mathcal D},\bigoplus_l V_l)$ is surjective. Work in its dual, fixing one output $V_l=V$ of dimension $d'=q_l$ and writing $F=F_l$. A functional is a tensor in $\widetilde{\mathcal D}\otimes V^*$, with column coefficients $U_j\in X\otimes V^*$. We may analyze it separately for each $l$ because the following necessary constraints on an annihilator hold in each output:
1. Variation of the frame implies that every $U_j$ has image in $\ker F_j$: arbitrary postcomposition by a map $V_j\to V$ is allowed. Thus $U_j=\sum_m x_{jm}\otimes\phi_{jm}$ uniquely.
2. Varying a first mark at column $l$ gives $\phi_{lm}=0$. Varying each outside second mark in column $j\ne l$ toward column $l$ gives $\phi_{jm}(Fx_{jm})=0$. Indeed differentiating the condition that a moving product is killed gives the negative image of its velocity as the variation of the map on that product. All other products are held fixed and the indicated velocity has only output $l$.
3. Membership in $\widetilde{\mathcal D}$ means that the tail coefficients $U_{j,T}$ are lists in $Y_s$ in the column index. The marked-row precompositions varying toward column $l$ give the same condition for the $k$ scalar lists $U_{j,i}(Fe_i)$, $i\le k$: the input linear functional can be any form zero on $Y_s$. Here $U_{j,i}$ denotes the $i$th covector coefficient.

Thus for each column $j\ne l$ put
$$
 \Phi_j:(\phi_m\in(Fx_{jm})^\perp)_m\longmapsto
       \big(U_{j,T},(U_{j,i}(Fe_i))_{i\le k}\big).
$$
Its image lies in the fixed hyperplane $\mathcal X$ where the sum of the scalars plus the pairing of the tail coefficients with $F|_T$ is zero (sum the owner constraints). The recorded list is therefore in $Y_s\otimes\mathcal X$ and vanishes at column $l$. We will prove all $\Phi_j$ are injective and the only such list with each coordinate in $\operatorname{im}\Phi_j$ is zero.

## 3. Independent coordinate tests in the local annihilators

Elements of $\mathcal X^*$ are represented by maps $A:X\to V$ of the form $A e_i=c_i F e_i$ for $i\le k$, with arbitrary tail columns, modulo the line of $F$. Choose the unique representative $c_k=0$. The annihilator of $\operatorname{im}\Phi_j$ consists exactly of these maps satisfying $A x_{jm}\in\mathbf C F x_{jm}$ for all owners. The free coordinates on $\mathcal X^*$ are the $k-1$ anchor scalars and the $a-k$ tail columns.

For each $j\ne l$ prescribe any $p_j$ distinct anchor coordinates among $1,\ldots,k-1$ and $u_j$ distinct tail coordinates. We can simultaneously achieve injectivity of $\Phi_j$ and the following inclusions in its image annihilator:
* each prescribed scalar coordinate line;
* in each prescribed tail column, one arbitrarily general vector of $V$, supported on that tail column only.

Indeed omit these $p_j+u_j$ coordinates initially, leaving $a'=a-p_j-u_j\ge d'$ dimensions with $k'=k-p_j$ selected anchors. Place $a-q_j-u_j$ owners generically in this remaining space. This count lies in $[0,a']$ since $p_j\le q_j$ and $u_j\le a-d\le a-q_j$. The number of marks, including the $k'$ anchors, is $a'+k-q_j$. The projective conditions of §1 are independent because
$$
          a'-1-(k-q_j)(d'-1)\ge0
$$
by (P); $F$ restricted to this subspace is general. Place the remaining $u_j$ owners one at a time, each with a unit in its own omitted tail and otherwise supported in the remaining subspace. Their images under $F$ can be chosen as independent parameters (not necessarily linearly independent), since this restriction is onto. These owners retain linear independence with the previous owners, and their projective conditions are independently free on their own tail columns. The omitted anchors have their own independent projective conditions as well. Therefore all selected and owner projective constraints are independent for maps $A:X\to V$. Imposing the selected constraints first leaves independent owner conditions; quotienting the scalar $F$ does not change them. Dualizing this last assertion proves injectivity of $\Phi_j$. Since all owners avoid the omitted anchors, their coordinate scalings belong to the annihilator. Each omitted tail column can be mapped along the corresponding last owner's image, all other columns zero, again in the annihilator. This proves both inclusions without assuming special positions of the unknown contact planes.

## 4. Joining all input and output columns

In distributing the prescribed anchor coordinates across $j\ne l$, take cyclic consecutive sets of lengths $p_j$ in one repeated word on the $k-1$ anchors. Independently use lengths $u_j$ on the $a-k$ tail positions. By (P) each anchor is visited at least $k-1$ times, each tail at least $(k-1)d$ times, with no repetition within a column.

The subspace of $Y_s$ vanishing at $l$ has dimension $k-1$. For general $y_i$, the evaluations at any $k-1$ further columns are independent on it. Indeed these are minors of the same general coordinate matrix with the $l$th column adjoined. Tensor each local annihilator by the evaluation at its column. The visits at each anchor give every coefficient on that anchor. For each tail column partition $(k-1)d'$ visits into $d'$ batches of size $k-1$. To see that generic vector choices give spanning on that tail, choose the same basis vector of $V$ throughout each batch and different basis vectors for different batches. This is possible by the independent image parameters in §3. Thus all tensor tests together span the dual of the allowed list space. The only list is zero, and local injectivity kills all the $\phi_{jm}$.

This argument proves full rank of the corresponding output differential condition for one $l$. It is open in the outside owners, selected second marks and frames. For fixed $l$ the map $F_l$ may be general: its kernel is spanned by its own $a-q_l$ general owners and its quotient frame is free. The other owner choices in §3 are only witnesses for this one open. All finitely many such nonempty opens intersect on the irreducible parameter space; they need not be realized by identical witnesses. Conditions 1–3 then force every component of the original annihilator to be zero. Hence the full record map is dominant in characteristic zero.

Finally for a general record the $k$ marked products have independent images. Divide the target by their span and the domain by those marked products. This gives a general full-domain record in dimension $E$: any prescribed map on the quotient domain lifts by adjoining $k$ free independent images and choosing lifts on a complement. All allowed row automorphisms fix the selected and shared cells. The whole argument uses actual outside products and a change of recorded coordinates as in FOLDED_CROSSES. This proves the asserted dominance for the genuine quotient.
