# Seven genuine rows realizing six arbitrary core planes

**M+C.** For every integer $B\ge1$ and $2B\le H\le3B$, a quotient of $\mathbb C^7\otimes\mathbb C^B$ of dimension $H$ by $7B-H$ independent **actual rank-one products** realizes a general ordered list of six $B$-planes as its first six row images, up to common change of quotient coordinates. This is a dominance statement; it includes every near-integral remainder. It requires a constant $27\times25$ rank check, not an enumeration over $B$.

**Application.** In strict rectangular H3, the whole range $a=8,\ b\ge78,\ E\le3b$ has genuine full critical tangent rank and the bounded integer witness. One fixed scalar quotient on $8\times6$ is additionally certified. The application uses SECOND.md and HIGHER.md, with their inputs. The core theorem itself is independent of the contact theory.

## 1. The differential criterion

Let $X=\mathbb C^7$, $Y=\mathbb C^B$, and let $\Phi:X\otimes Y\to V$ be the quotient by the span of the independent products $R_\nu=x_\nu\otimes y_\nu$. Use $F_i(y)=\Phi(e_i\otimes y)$; assume $F_1,\ldots,F_6$ injective. We vary the ordered products and a quotient basis, in the open bundle where these ranks persist.

A cotangent annihilator of the resulting map to six Grassmannians can be written as maps $T_i:V\to Y$, $1\le i\le6$, satisfying $T_i F_i=0$, paired with the variation by $\sum_i\mathrm{tr}(T_i\dot F_i)$. This follows from the standard chart of linear maps $Y\to V/\operatorname{im}F_i$. Changing the quotient basis shows $\sum F_iT_i=0$. Consequently
$$
           T(v)=\sum_{i=1}^6 e_i\otimes T_i(v)
               =\sum_\nu R_\nu\,\beta_\nu(v)
$$
for unique $\beta_\nu\in V^*$. The pairing equals $\mathrm{tr}(\dot\Phi\,T)$; differentiating $\Phi R_\nu=0$ and varying each product freely shows
$$
 \beta_\nu\Phi(X\otimes y_\nu)=0,\qquad
 \beta_\nu\Phi(x_\nu\otimes Y)=0 .
$$
Moreover the seventh row of $T$ vanishes and $T_i F_i=0$, so
$$
 \sum_\nu x_{\nu,7}y_\nu\otimes\beta_\nu=0,\qquad
 \sum_\nu x_{\nu,i}y_\nu\otimes(\beta_\nu F_i)=0\quad(1\le i\le6).
                                                               \tag{1}
$$
Proving only the zero solution exists suffices: the map then has surjective differential, hence is dominant. All these equations are on actual products, not unconstrained tangent directions.

## 2. Grouping the second coordinates

If $s=3B-H>0$, split the $B$ columns into $s$ groups of positive widths differing by at most one. A group of width $n$ uses $4n+1$ products supported there; it has quotient dimension $3n-1$. If $s=0$, instead use $B$ singleton groups with four products each, of quotient dimension three. These subquotients are in direct sum.

The equations split over ordered pairs of groups: take source products in one group, and the component of their covectors in one target subquotient. Indeed (1) splits in the row coordinate $y_\nu$ and the argument of each $F_i$; singularity in the second variable splits by that argument. Singularity in the first variable affects only a group paired with itself. All injectivity and rank requirements are open in the original product variables on the rank charts. Each group has an irreducible parameter space of lists of first and within-group second vectors. Hence it suffices to give a witness for each ordered-pair test separately, together with generic radial independence and injectivity; the finite intersection of these nonempty opens is nonempty. There is no assumption that one independently chooses the same group's data twice in a final configuration.

A useful target specialization of width $m$ uses a surjection $F_v:X\to\mathbb C^3$ for each column $v$ of the group, with the temporary convention $F_v$ denoting a **column** map in §§2–5 only. Use four radial products in this column, a basis of $\ker F_v$ times the column vector. For the extra product if present, use $x'\otimes\mathbf 1$ where $\mathbf 1$ has all coordinates one. The target quotient is the sum of the $\mathbb C^3$ blocks modulo the one vector $(z_v)_v$, $z_v=F_v x'$; without an extra product there is no further quotient. For general maps and $x'$, independence is evident and the six row maps are injective: the vectors $F_v e_i$ are nonzero, with $z_v$ outside each such line. These conditions therefore hold generically. Write $f_{vi}=F_v e_i$. A target covector has components $\beta_v\in(\mathbb C^3)^*$ with the additional equation $\sum_v\beta_v z_v=0$ when there is an extra product.

For a source of width $n$ we may take four products per column $u$, with first vectors $x_{ut}$, $0\le t\le3$, and second vector the column basis vector. If present, one extra product has first vector $x_*$ and second vector $\mathbf 1$. All first vectors in this source may be normalized at seventh coordinate one.

## 3. The elementary cell and diagonal groups

For a source column $u$ and target column $v$, suppress $u,v$ in a cell. Denote the four covector components by $\beta_0,\ldots,\beta_3$; the extra component $\beta_*$ depends on $v$ but not on $u$, and is zero when absent. Write $F=F_v$, $f_i=F e_i$. The necessary conditions include
$$
 \sum_{t=0}^3\beta_t+\beta_*=0,\qquad
 \left(\sum_{t=0}^3 x_{ut,i}\beta_t+x_{*,i}\beta_*\right) f_i=0
       \quad(1\le i\le6),\qquad
 \beta_t F x_{ut}=0,\quad \beta_* F x_*=0.                    \tag{2}
$$

**Ordinary cell.** With $\beta_*=0$ these equations have only the zero solution for general source vectors and independent general target $F$. Here and below $I_t=\{2t-1,2t\}$, $1\le t\le3$. To see this take
$$
       x_{u0}=(l_u,1),\qquad x_{ut}=(l_u+d_{ut},1),
$$
with $d_{ut}$ supported in $I_t$ and both entries nonzero. Take the paired columns $f_i$, $i\in I_t$, independent, and $F x_{u0}$ outside their plane for every $t$. Using the first equality of (2), the six equations force $\beta_t$ to kill both columns in its pair. Singularity forces it to kill $F x_{u0}$ as well. Hence all vanish.

**Diagonal test.** Use the target specialization of §2 for the group, with its four products per column normalized as above at coordinate seven (without imposing the displayed special $l,d$ form). In a cell $u=v$, first-variable singularity forces every ordinary $\beta_t$ to vanish because that column map is onto $\mathbb C^3$. Equation (2) then kills $\beta_*$ there. Thus every extra component vanishes. In cells $u\ne v$ the ordinary-cell test applies: the source basis of a general four-dimensional kernel is a general independent list, and the target column map is independent of this source list. The extra product causes only additional equations, not a relaxation. This proves the diagonal test. For $s=0$ the ordinary-cell test also proves all off-diagonal tests.

## 4. Different groups when s > 0

Let their widths be $n,m$ with $|n-m|\le1$. We treat all cases except $(1,2)$ here. Use the displayed $l,d$ source specialization of §3 and $x_*=(b_*,1)$. Write $h_{uv}=F_v x_{u0}$ and $P_{vt}=\langle f_{vi}:i\in I_t\rangle$. The six scalar equations of (2) become
$$
          d_{ut,i}\beta_t f_{vi}=-(b_{*,i}-l_{u,i})\beta_* f_{vi}
                         \quad(i\in I_t).                    \tag{3}
$$
Call $(u,v,t)$ a hit when $h_{uv}\in P_{vt}$. We choose the data to ensure:
1. Each target column $v$ has precisely two hits.
2. Each source pair $(u,t)$ is used at most once.
3. On every hit $h_{uv}=\sum_{i\in I_t}c_i f_{vi}$ with both coefficients nonzero.

Here is an explicit configuration. In a fixed three-space with basis $q_1,q_2,q_3$, take the first six target columns independent in pairs, common to all $v$, in the order
$$
 q_2+q_3,\ q_2-q_3,\ q_1+q_3,\ q_1-q_3,\ q_1+q_2,\ q_1-q_2 .
$$
Thus $P_{vt}$ is the coordinate plane omitting $q_t$. Write $F^{(0)}$ for this six-column matrix. Choose $l_u$ so $F^{(0)}l_u=(10u,20u,C_u)$ with $C_u=30u$, except put $C_2=C_1$ when $m=n+1$ (then $n\ge2$). For $1\le v\le\min(n,m)$ set $f_{v7}=q_3-F^{(0)}l_v$. The two hits are $(v,v,1)$ and $(v,v,2)$; all other first and second coordinates are nonzero and all third coordinates are $1$ plus a multiple of 30. If $m=n+1$, put $f_{m7}=h'-F^{(0)}l_1$ with $h'$ general in the third coordinate plane. The only hits there are $(1,m,3)$ and $(2,m,3)$. The two nonzero-coefficient conditions on this last column follow by avoiding finitely many lines. This proves all three requirements.

For a hit, (3) and $\beta_t F_v x_{ut}=0$ force $\beta_*$ to kill
$$
             v_{ut}=\sum_{i\in I_t}
                    (b_{*,i}-l_{u,i})(1+c_i/d_{ut,i}) f_{vi}.
$$
Take $b_*$ general, so the factors $b_{*,i}-l_{u,i}$ are nonzero and $F_v x_*$ is nonzero and outside the third plane at the last column when necessary. The two hit vectors are general independent choices in their respective planes by varying their distinct $d$ variables. More precisely every coefficient ranges densely because $c_i\ne0$, and no $(u,t)$ is used twice. On a primary column the two different planes admit two vectors independent modulo any prescribed nonzero $F_v x_*$; on the extra column the two vectors in the third plane are independent modulo $F_v x_*$ by construction. Hence with $\beta_*F_v x_*=0$ we get $\beta_*=0$ at every target column. General choices also ensure the four source vectors in each column are independent and $x_*$ is not in their span, so the specified radial lists are independent.

It remains to kill ordinary covectors. By (3) and singularity every $\beta_t$ for $1\le t\le3$ is zero off its hits. On a hit it annihilates $P_{vt}$. For each fixed $(u,t)$ the target extra product imposes $\sum_v\beta_{ut,v}z_v=0$. At most one summand remains. A single general $x'$ makes every $z_v=F_vx'$ avoid all the required planes, proving the remaining covectors zero. Equation (2) eliminates $\beta_0$. This is the simultaneous target-extra step; discarding that radial would not justify the conclusion.

## 5. The one exceptional ordered pair (C)

For $n=1,m=2$ take five independent source vectors in $X$, and nine independent product rows in $X\otimes\mathbb C^2$ on the target, as specified in the replay poles.py. The target quotient has dimension five. There are 25 unknowns, the five target covectors. The ten second-variable singularity equations, five seventh-coordinate equations and twelve first-six-row equations (1) give a $27\times25$ matrix of rank 25 modulo 1009. The quotient map in that calculation is given by a basis of the nullspace of the nine product rows. The target radial rank is maximal, so its pivot minor is invertible over the localization at 1009 and a quotient basis lifts to characteristic zero with that reduction. The same applies to the displayed full column rank, proving the required open condition. Combined with §§2–4 this completes the general core theorem.

## 6. Application to eight rows

Use the notation and actual joint-record method of SECOND and HIGHER. Put $a=8,\ b\ge78$, $2b<E\le3b$, $L=b+6$, $Q=E/L,\ u=Q-1,\ U=L/(c-L)$, after the earlier cases. Write $z=E/b$. Then
$$
  1.86<Q<3,\qquad U<\frac{z+1/b}{8-2z-2/b}\le235/154 .
$$

**Lower part $E\le2b+29$.** Use HIGHER §3 with $k=5,t=11$. Then $h=2$ or 3, $p_0=7$ and $T\ge24$; the required slot count is 24. Here $Q\le2+17/(b+6)<2.21,\ U\le(2b+30)/(4b-60)<.74$. Thus $C_1<4.1,\ C_2<2.21+1.74/.86,\ C_3<1+1.21\cdot1.74+1/.86$, all below $5\cdot70/74\le\eta k$. This excludes the defect.

**Upper part $E\ge2b+30$.** Use $k=6$ and $B=b-6$ with a scalar quotient $\psi$ of dimension $t=18$. Then $2B\le E'=E-18\le3B$. On the first seven core rows use the six-plane dominance just proved. The eighth is a spare.

The scalar reserve on $8\times6$ is now fixed. Its kernel consists of the six marked coordinate products and 24 further independent products with eighth first coordinate one, exactly as generated in poles.py. For each marked scalar domain of dimension 12 the image has dimension 12; its annihilator $H_i$ inside the 18-dimensional quotient dual has dimension six. The first three $H_i$ sum directly, and so do the last three. The modular check gives ranks $30$, $42$ at every augmented tangent, and $18,18$ on the two triples of nullspaces. All are maximal, so the same pivot-lifting argument applies. The products, including the ones from the generator, are lifted as products of integer vectors.

To see that fixing $\psi$ loses no generality in the record test, let $\Phi_0$ be an arbitrary general record on the joint domain. Its 42 scalar non-diagonal images are independent; denote their span by $M$. Prescribe $\theta:V\to\mathbb C^{18}$ on $M$ to give $\psi$. We can extend it so $H_i$ kills the projection of the $i$th private core row for every $i$. Indeed the six $B$-planes $U_i$ given by the private images modulo $M$ are general, and
$$
                         \sum_{i=1}^6 H_i\otimes U_i
$$
is direct: specialize the first three $U_i$ to one $B$-plane and the last three to another disjoint $B$-plane, possible since $E-42\ge2B$. Directness is open. Dualizing proves simultaneous surjectivity of the linear extension equations on $V/M$. Thus the projected private images lie in their respective scalar tangent images. As in SECOND §2, subtract scalar directions from the private directions to kill these projections. Since $\theta$ is onto, a common quotient basis then gives the normalized form with this fixed $\psi$. The whole space of normalized maps times the allowed groups dominates the original record space.

Using the six-plane core, prescribe the scalar lifts in $V'$ freely by HIGHER §3: the first seven core rows span $V'$, and in fact three of the first six suffice since their images are general and $E'\le3B$. Use those three in the leading-term argument. The 24 extra scalar products use $3\cdot24=72\le B$ slots on row eight. All added kernel products and the simultaneous prescriptions are exactly as in the proof of (5) there, with the present verified scalar kernel replacing the transverse interpolation. This proves the required genuine record dominance.

Finally $C_1\le4.5$ and $C_2<4.81$ by convexity on $.86\le u\le2$ with $U\le235/154$. For small contacts when $u\ge1$, (2) of HIGHER gives the bound $Q+1+\max(U,1/u)<5.53$; its exact-flag gate holds since $\lceil E/(b-1)\rceil\le4$. When $u<1$, $C_3\le1+1+235/154+1/.86<4.70$. For the large case $x=w/L\le11/(b+6)\le11/84$. In HIGHER (4), the difference from setting $x=0$ is
$$
        \frac{x}{1-x}\frac{(u-y)(1+y-\gamma)}{y}
                         \le \frac{xu}{1-x}\le22/73 .
$$
The value at zero is bounded by $\max(C_1,C_2)$ on $u\alpha\le y\le u$; the case $y\ge u$ already has the $C_1$ bound. Thus the required upper bound is below $4.81+22/73<6\cdot68/73\le\eta k$. This also excludes the upper part.

Combining with SECOND and interpolation of a literal nonzero maximal tangent minor of degree at most $2abc$ gives the stated H3 application. **O.** Neither the eight-row widths below 78 nor the higher ratios beyond $3b$ are asserted closed by this application.

