# Integer-centred packets: fresh marks, rank-one returns, and a symmetric background

**M.** For $4\le a\le b<c<(a-1)(b-1)$ use $L=a+b-2<c$, $R=\lceil abc/(L+c)\rceil$, $E=ab-R$, $\sigma=RL-cE$. Put $K=E/a$ and choose an integer $2\le q\le a-3$. The true critical tangent rank is $abc$ and the H3 integer-grid witness exists whenever
$$
 K\ge\max(40a^2,6a(q+1)^2),\qquad
 c\ge qb,\qquad (q+1)K\ge b+q-1.                         \tag{0}
$$
This includes **every exact integer ray $c=qb$ in this $q$ range** with the displayed width gate. In particular at $q=2$ only $K\ge40a^2$ is needed. We also give an exact sufficient criterion below. Neither a parity nor a positive critical slack assumption is made. The proof avoids both the large-$d$ and the large-$n-2d$ gates of the earlier switch tests in this seam. No finite-field computations are used.

The genuine basic operations are those of the corrected PS §2 (2026-12-16/interior-switches-and-wide-diagonal/PRIMAL_SWITCHES.md), with the new returns described below. In particular the satellite scale is $\epsilon^{1/2}$, not one. All geometry is over $\mathbf C$.

## 1. Parameters and exact gates

Use cyclic owners modulo $a$, $K_i=\lfloor(i+1)K\rfloor-\lfloor iK\rfloor$, $M_i=b-K_i$. At source $i$ take $F_i=\{i+1,\ldots,i+q-1\}$ full, $g=i+q$ primary and $s=g+1$ satellite. Thus at $g$ the incoming source with satellite $g$ is $j=i-1$. Put
$$
 \begin{aligned}
 d_i&=M_i-1-\sum_{f\in F_i}(K_f-1),&
 h_i&=\min(d_i,K_s-1),\\
 \ell_g&=c-\sum_{h=i+1}^g M_h,&
 X_g&=K_g\ell_g-\left(R-\sum_{h=i+1}^g M_h\right).
 \end{aligned}
$$
Choose nonnegative integers $\sigma_g$ summing to $\sigma$, and solve
$$
 y_g-y_{g-1}=M_i d_i-X_g-\sigma_g .
$$
The increments sum to zero by the full-edge cancellation of PS §1. Take nonnegative integer solutions, allowing a common shift. Divide $y_g=l_i h_i+p_i$, requiring $0<p_i<h_i$. Use $l_i$ fully switched labels, one mixed label, and $n_i=M_i-r_i$ regular labels, $r_i=l_i+1$.

Here are sufficient gates at each source, with $K_+=\max K_u$:
$$
 \begin{gathered}
 0<K_i<b,\quad 1\le d_i\le K_g-1,\quad d_i\le K_s,\quad
 n_i\ge K_+,\quad n_i\ge K_s+d_i-p_i,\\
             \ell_g\ge M_i-l_i+l_j+1 .                        \tag{1}
 \end{gathered}
$$
We will also use the following reserve test. Call a source ordinary-only at $g$ if it is exterior (outside $i+1,\ldots,g$) and different from $i,j$. Put $m_u=M_u-K_{u+q+1}$, the dimension of the raw exceptional space at $u$. If all $m_u\ge K_+$ use the **wide** gate
$$
                     K_g-p_j-1\ge 2l_i .                      \tag{2a}
$$
Alternatively put $R_g^*=l_i+\sum_{u\ {\rm ordinary\!-\!only}}r_u$ and use the **narrow** gate
$$
 p_j+1+R_g^*\le\min(K_g,\min_u m_u),\qquad
                     K_g-p_j-1\ge R_g^*+l_i .                \tag{2b}
$$
The symbols $m_u,R_g^*$ here have no relation to contact dimension or critical rank.

## 2. Genuine source rows, including a rank-one return

Use generic quotient maps $P_v:\mathbf C^b\to V_v$ with $\dim V_v=K_v$, $U_v=\ker P_v$. At $i$ abbreviate $U=U_i$, $\pi_v=P_v|_U$, $d=d_i$, $p=p_i$, $n=n_i$. Let $\Psi$ be a basis of $U$ with ordered columns $u_k$, the exceptional columns (full switches and mixed $e$) lying in $\ker\pi_s$. As in PS §2 take
$$
 L_k=\{u\in U:\ \pi_f u\in\langle\pi_f u_k\rangle,\ f\in F_i\}/\langle u_k\rangle ,
 \qquad
 C_k=\pi_s\Psi D_k\Psi^{-1}|_{L_k}\quad (k\ {\rm exceptional})
$$
where $D_k$ has diagonal $(t_v-t_k)^{-1}$ away from $k$, zero there, for distinct slopes $t_v$. The full pivot dimension gives $\dim L_k=d$. Impose $\operatorname{rank} C_e=p$, $\operatorname{rank} C_k=d$ at the other exceptional labels. This is the **stronger** incidence before quotient at the mixed label, used here at all sources.

Use the genuine first radial limit, then the full and satellite limits exactly as in PS §2: middle vectors $u_k+\epsilon^2 u'_k$ at the exceptional labels (free $u'_k\in U$), full slopes $t_k$, satellite velocity $\epsilon^{1/2}$ times the exceptional indicator, primary velocity $\epsilon t_k$ (linear), all other velocities zero. Use $\epsilon$ the square of a parameter. Write $x'_k=\pi_s u'_k$. At the satellite an exceptional label gives its restored ordinary $x'_k$ and the image of $C_k$ modulo it. At the mixed label and at a full switch with $d<K_s$ take $x'_k$ off the image. At a full switch with $d=K_s$, $C_k$ is instead an isomorphism, and every nonzero $x'_k$ leaves a one-dimensional kernel modulo it. Thus the full-switch derivative count at the satellite is precisely $h_i$ in either case.

At each exceptional label the retained primary derivatives correspond to the kernel of $C_k\bmod\langle x'_k\rangle$. These are actual rows: after subtracting the order-$\epsilon^{1/2}$ satellite component along the restored ordinary, the residual satellite part is $O(\epsilon^{5/2})$ by the order-$\epsilon^2$ middle and pivot changes; divide by $\epsilon$ for the primary. This calculation is the same at each exceptional evaluation separately, including **every** one-dimensional return. At regular labels the full $d$ derivatives go to the primary. By linear velocity the primary derivatives modulo the ordinary $P_g u_k$ are just the projections of the corresponding subspaces of $L_k$. Generically
$$
          L_k\longrightarrow V_g/\langle P_g u_k\rangle
$$
is injective at every label: $P_g$ is independent of the one-source full, own and satellite choices, and $d\le K_g-1$. In the return case $d=K_s$ implies $K_g=K_s+1$ by balance and (1); this projection is an isomorphism. Therefore by choosing the line of $x'_k$ using the isomorphism $C_k$, one can prescribe **any** returned line modulo $P_g u_k$. No dimension is used twice. All the rows still carry their own free third vectors.

## 3. The ordered strong incidence

We justify the nonempty opens and the use of regular permutations. Over fixed generic maps choose independent exceptional marks in $\ker\pi_s$ (room follows from $n\ge K_s$), and their slopes. Require the mixed plane $L_e$ to miss the other exceptional classes in $U/\langle u_e\rangle$. As in PS §2, on that space an operator has the other exceptional classes as prescribed eigenvectors of eigenvalues $(t_k-t_e)^{-1}$. Modulo their span it is an arbitrary operator $A$ on an $n$-space $X$, on which we impose
$$
                     \operatorname{rank}(\pi_s A|_{\bar L_e})=p .
$$
Here $\bar L_e$ is the induced $d$-plane and $\pi_s:X\to V_s$ is surjective. This is an irreducible smooth rank stratum with free complementary coordinates, by surjectivity and full-rank factorization. The components into the exceptional classes are free. Choose simple nonzero eigenvalues avoiding the prescribed ones, order them, choose nonzero regular eigenvectors with lifts and set the regular slopes by their reciprocal differences from $t_e$. This is the actual ordered incidence, not merely its unordered version.

For the ordering argument the following observation removes the earlier $n\ge2d$ restriction. Take a hyperplane of $X$ containing $\bar L_e$, possible since $n>d$. A general restriction of $A$ to that hyperplane has no eigenvector. At a fixed projective vector in $\bar L_e$, the condition of being an eigenvector with nonzero eigenvalue has codimension at least $n-1$: on nonzero projected values, $\pi_s A$ at that vector varies with uniform fibre dimension over $V_s\setminus0$ by general linear symmetry, and the components in $\ker\pi_s$ are free. If the prescribed line projects to zero, imposing projected zero costs $p$ (by the rank-$p$ kernel Grassmannian), and requiring the kernel component on the line costs $n-K_s-1$, giving at least $d-1$ by (1). We may and do take $\pi_s$ injective on $\bar L_e$, possible by $d\le K_s$ and the witnesses below, so this latter nonzero-eigenvalue case is absent. A zero image costs $p+n-K_s\ge d$. Thus the union over $\mathbf P(\bar L_e)$ of dimension $d-1$ is proper. Outside that plane on the hyperplane the free columns give codimension $n-1$ for an eigenvector, against projective dimension $n-2$.

Hence the free last column prescribes the characteristic polynomial bijectively as proved in PS §2 (the adjugate coefficient forms are a basis). On this dense open ordering just chooses distinct free eigenvalues, so the ordered data are irreducible there. This is dense on the whole simple-root chart since the finite étale root ordering and subsequent eigenvector and lift charts are open. Projection of the incidence charts to the maps and exceptional choices is open as in PS §2. In particular nonempty opens in this family transfer to generic fixed maps, where all exceptional ordered columns can vary generically and simultaneously. The ordered regular labels can be permuted freely, preserving the family.

Here is a single-source witness for the required opens. Specialize the full maps on $U$ to have a common first row $\gamma$, with all other rows independent together with it, hence common kernel $W_0$ of dimension $d$. Take $\pi_s$ injective on $W_0$, $(\pi_s,\gamma)$ onto. This is possible since $M_i\ge K_s+1$ and $d\le K_s$. Let $W$ be a $d$-plane in the regular ones kernel, $H\subset W$ a $(d-p)$-plane, with
$$
 D_eH\cap W=0,\qquad D_eH\cap D_kW=0\quad(k\text{ a full switch}).
$$
Use $d-p$ disjoint two-coordinate differences for $H$, and $p$ further independent differences, each using one new coordinate and the same first old coordinate. This fits by $n\ge K_s+d-p\ge2(d-p)+p$. Projection to the new coordinates removes the latter differences in each intersection test; the remaining assertions follow from the two-coordinate Cauchy determinants for distinct poles, or one pole and a constant.

Take the kernel of $Y_s=\pi_s\Psi$ to be a generic $(M_i-K_s)$-space containing the exceptional coordinate span and $D_e H$. These fit by (1), and a generic extension misses $W$ and each full-switch $D_k W$ and meets $D_e W$ exactly in $D_e H$, by $K_s\ge d$ and the verified initial intersections. Map the quotient isomorphically to $V_s$ taking the image of $W$ to $\pi_s W_0$. The pair $(Y_s,\mathbf1)$ is onto since the exceptional columns vanish under $Y_s$. Match this pair to $(\pi_s,\gamma)$ by lifting bases, matching $W$ to $W_0$ via $\pi_s$ first and extending by kernel bases and complementary lifts. Thus a basis $\Psi$ exists and the full proportionality plane at each evaluation is represented by $W$: subtract the mark times the common first row. The mixed image has rank $p$, all full-switch images have rank $d$, and $\pi_s|_{\bar L_e}$ is injective. This verifies all claimed opens at once at this one source; the smooth incidence over the maps then gives the generic case. We have not imposed several common-row witnesses simultaneously.

## 4. A simultaneous rank test with independent tagged slots

Fix a receiver $g$; quotient out its own and full-incoming third labels as in PS, leaving third dimension $\ell_g$. All exterior third labels are independently free there. Assign distinct independent third slots to:

* the $n_i$ regular marks of the primary, with their ordinary and $d_i$ derivatives;
* its mixed mark with its ordinary and the $d_i-p_i$ retained derivatives;
* all $r_j$ incoming switches at their satellite $g$, each with its ordinary and the $h_j$ or $p_j$ satellite derivatives.

The number of these labels is $M_i-l_i+l_j+1$, so the last gate of (1) suffices. Their spaces in each slot have the stated dimensions by §§2–3. Complete to a third basis, with empty slots allowed.

In the incoming mixed slot, of current dimension $p_j+1$, also place the $l_i$ full outgoing marks at their primary, with each ordinary and its one returned derivative if applicable. In the narrow case place **all** exceptional marks of the ordinary-only sources there as well, using their ordinary vectors. The ordinary columns to be added are generic projections of exceptional marks of sources different from $j$. At generic maps, for each such source $u$ the available raw space is $U_u\cap U_{u+q+1}$ of dimension $m_u$ and has projected dimension $\min(K_g,m_u)$ since $P_g$ is distinct from both defining maps. At fixed maps their columns are generic in these spaces by §3 and independent across sources. The incoming mixed slot so far depends on $j$ alone. Thus each next column avoids the previous span on a nonempty open: its available space has dimension at least the total dimension required before the returns by (2a) or (2b). In the wide case only the primary outgoing columns are added in this step. Prescribe the returned lines last, freely modulo the corresponding ordinary vectors as shown in §2; the remaining room follows from (2a) or (2b). Their choices affect no other slot at this target.

Let $H_\alpha\subseteq V_g$ be the resulting subspace in each third slot, including zero for any empty slot. The remaining labels at this receiver carry ordinary rows only. We claim that for **each** $\alpha$, the projections of any subset of $t$ remaining middle columns to $V_g/H_\alpha$ have rank $\min(t,K_g-\dim H_\alpha)$ simultaneously.

First consider the remaining exceptional labels, present only in the wide case at ordinary-only sources. Their projected columns are independently generic at fixed maps by $m_u\ge K_g$, §3 and source independence; the slot spaces do not use those sources. This proves the rank assertion for these columns. For a regular background source, its whole regular list spans $V_g$ generically. At the incoming source $j$ the exceptional projections vanish at leading order, so regular columns already project onto $V_g$. At an ordinary-only source $u$ the map $P_g$ is not used by its own, full or satellite conditions, and its $n_u\ge K_g$ regular columns are independent before projection. Hence their projected span is all $V_g$ on a nonempty open, also at generic fixed maps.

Now adjoin regular columns one source at a time. The span of any already chosen columns together with $H_\alpha$ is invariant under permutations of the next source's regular labels. This includes the incoming source: its exceptional maps $C_k$ are unchanged when the regular columns and their slopes are permuted together. The returns and additional columns in the mixed slot also do not use the ordering of any background regular list. Since the ordered incidence is irreducible, every same-size subset of this next list gives the same **generic** rank increment over the given span. Some subset gives the maximum possible increment since the whole list spans $V_g$; consequently each subset does so generically. Induction and finite intersection of opens prove the claim. This argument neither requires freely prescribing the full regular list nor assumes it independent of derivative images.

In the quotient by the existing tagged slots, the spaces obtained by tensoring any $t$ remaining columns with the whole third space therefore span
$$
 \sum_\alpha\min(t,K_g-\dim H_\alpha)
 \ \ge\ \min\left(t,\sum_\alpha(K_g-\dim H_\alpha)\right).
$$
The independent-representatives lemma of PS §3 gives the corresponding rank up to saturation with just one free third vector per remaining label. Saturation follows because the number of rows available, counted exactly once, is
$$
 R-\sum_{h=i+1}^g M_h + M_i d_i-y_g+y_{g-1}
                       = K_g\ell_g+\sigma_g .
$$
The coalesced third choices were single-receiver witnesses only. The actual ordered families are irreducible at generic maps by §3, hence all receiver minors, full pivots and row ranks hold simultaneously on an open. The limits have actual separated supports as in §2. Undo them as in PS §6; the nonzero full minor has integer coefficients and degree at most $2abc$, giving the integer witness by interpolation. This proves the finite criterion.

## 5. Quantitative verification, including the exact integer

Write
$$
 l=a-q-1\ge2,\quad \beta=(q+1)K-b-q+1,\quad
 \mu=b-K=\rho K=qK-q+1-\beta,\quad \rho=R/E,\quad
 \kappa_i=K_i-K,\quad \Delta_i^{(t)}=\sum_{u=i}^{i+t-1}\kappa_u .
$$
The floor choices give $|\Delta_i^{(t)}|<1$ for all intervals. In (0) we have
$$
 0\le\beta
 \le\frac{bq(a-2)}{(q+1)b+a-2}-q+1
 <\frac{q(l-1)+1}{q+1}\le l-1.
$$
Thus the integers
$$
 \delta_i=K_g-1-d_i=\beta+\Delta_i^{(q+1)},\qquad
 u_i=\ell_g-M_i=c-qb+q-1+\delta_i
$$
satisfy $0\le\delta_i\le l-1$, $u_i\ge q-1+\delta_i$. Also $d_i\le K_s$, $K-a<h_i\le K_+$, $M_i>qK-a$, and $m_i>K-a$. For $q\ge3$ we have $m_i\ge K_+$.

Let $Y_i^0=M_i d_i-X_g$ be the unadjusted transfer increment. Choose $\sigma_g$ by subtracting the nonnegative total $\sigma$ only from the positive increments, never making them negative; the sum of the increments is $\sigma$, so this is possible integrally. The adjusted increment $Y_i=Y_i^0-\sigma_g$ then satisfies $Y_i\ge\min(0,Y_i^0)$. Start the cyclic partial sums at minimum zero.

To bound the maximum put $\widehat D=K-\beta-1$, $\widehat\ell=\rho(K-\beta+l)-\sigma/E$, so $d_i=\widehat D-\Delta_i^{(q)}$, $\ell_g=\widehat\ell+\Delta_{i+1}^{(q)}$. Expanding gives
$$
 Y_i=-\mu\Delta_i^{(q)}-\kappa_i\widehat D+\kappa_i\Delta_i^{(q)}
 -\kappa_g\widehat\ell-(K-1)\Delta_{i+1}^{(q)}
 -\kappa_g\Delta_{i+1}^{(q)}-(\sigma_g-\sigma/a).
$$
Every interval sum has magnitude at most
$$
 q\mu+\widehat D+\widehat\ell+q(K-1)+2a+\sigma
                   \le 2(q+1)^2 K+3a^2
$$
by $\sigma<L+c\le(1+\rho)L$ and the floor discrepancy bounds. After any common shift $\lambda\in[0,\min h_i-1]$, we therefore have
$$
 r_i\le\frac{2(q+1)^2 K+3a^2+K+1}{K-a}+1
      \le2.3(q+1)^2,\qquad r_i\le20\quad(q=2)
$$
(the second bound uses integrality). Thus $n_i\ge K_+$.

For $q\ge3$ choose $\lambda$ so that $1\le p_i\le h_i-5(q+1)^2$ for every source. For each $i$ at most $5(q+1)^2$ shifts are forbidden, since the shift interval has at most $h_i$ integers. The union is shorter than $\min h_i$ by (0). We obtain (2a); also $n_i\ge2K_++1$ so the strong mixed gate holds. For $q=2$ choose instead
$$
                        24\le p_i\le h_i-24a .
$$
Now at most $24a+23$ shifts are forbidden per source, and $K\ge40a^2$ suffices. We have $n_i-K_s-d_i+p_i=K_{i+1}-K_s-r_i+p_i\ge0$. Moreover $R_g^*\le20a$ and $K_g-p_j-1\ge24a$, proving (2b) since $m_u>K-a$ and $l_i\le19$.

It remains to show the independent-slot inequality $l_i-l_j\ge1-u_i$. We have exactly
$$
 Y_i^0=l\mu+\Delta_i^{(q+1)}-\delta_i M_i-K_g u_i .
$$
Also $u_i=\rho(l-\beta)-\sigma/E+\Delta_i^{(q+1)}
 \le(2q+1)(l-\delta_i)$ since $\rho\le q$ and $l-\delta_i\ge1$. Therefore
$$
 \begin{aligned}
 Y_i^0+(u_i-1)h_i
 &\ge(l-\delta_i)\mu-1-\delta_i-u_i(2+\delta_i)-K_+\\
 &\ge(l-\delta_i)\big[qK-a-(2q+1)(a+2)\big]-a-K_+
 >K/2 .
 \end{aligned}
$$
Here $K_g-h_i\le2+\delta_i$ and the last bound uses $K\ge40a^2$. If $u_i\ge2$ the same lower bound $K/2$ holds after charging $\sigma_g$ since $h_i>K-a$. Now $|h_i-h_j|\le2$ as the $d_i$ differ by at most one and the $K_s$ by at most one. Consequently
$$
 y_g-(l_j+1-u_i)h_i
 =Y_i+(u_i-1)h_i+l_j(h_j-h_i)+p_j>0
$$
by $2l_j<K/2$. This gives the desired inequality after flooring.

The only case where $u_i=1$ can occur is $q=2,\ c=2b,\ \delta_i=0$. For $a\ge6$ this is impossible, since
$$
 \beta>\frac{2(a-2)}3-1-\frac3a-\frac{2(a-2)^2}{9b}>1 .
$$
For $a=5,\ q=2,\ c=2b$ one has $0<\beta<1$ and $\delta_i\in\{0,1\}$. A zero $\delta_i$ gives $Y_i^0>0$ and a unit $\delta_i$ gives $Y_i^0>-6$ by the exact formula above. The sum of negative magnitudes is below 30, so the minimum-zero adjusted solution has maximum below 30. Take the specific shift $\lambda=\lfloor K/2\rfloor$ in this case. It meets the same mixed bounds and all $l_i=0$, as $K\ge1000$; the slot inequality follows for every $u_i\ge1$.

Finally at $c=qb$ the critical floor gives
$$
 \beta>\frac{q(l-1)+1}{q+1}
          -\frac{q(a-2)^2}{(q+1)^2 b}-\frac{q+1}{a}>0.
$$
Indeed the first term is at least one, the subtraction from the denominator is at most $1/(40(q+1))$, and $(q+1)/a\le(q+1)/(q+3)$. This proves all of (0).

**O.** Smaller widths and arbitrary $\beta<0$ are not asserted here, nor does (0) cover every ratio or give a formal-verifier result.
