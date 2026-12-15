# The ten-row upper flank by joint records at two quotient dimensions

**M from the frozen geometric inputs, including the fixed POLES certificate.** In strict H3, take
$$
 a=10,\quad b\ge65,\quad L=b+8,\quad c\ge2L-5,\quad E=10b-R>3b,\quad
 R=\lceil10bc/(L+c)\rceil .
$$
Then the actual generic critical tangent sum has full dimension $abc$. Together with the short/diagonal theorem, THIRD, the lower nine-/ten-row and nine-through-twenty-four results, both seam extensions and the narrow-width certificates, this closes $a=10$ for all widths and all strict $c$. The inclusive endpoint is separate.

Use the same frozen RECT-H3/2026-12-16 inputs as the nine-row flank: five-rows-and-third-width/{HIGHER,POLES}.md, first-gap-and-widthfree-third/THIRD.md §2, half-billion-and-middle-strips/FOLDED_CROSSES.md §3, exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md §3, with their stated dependencies. This proof explicitly gives the projection and incidence argument, rather than requiring independence of actual pair tangents as Grassmannian planes.

## 1. A projected inequality retaining all crosses

Use the genuine contact notation from HIGHER §1 in the original quotient $V$ by $R$ generic pair products. If a generic defect exists, $T_i$ are the actual projected pair tangents, $S=\sum_i J_i$, $J_i\subset T_i$, $H=\dim S$, $p_Z=E-H$, $g=p_Z-w>0$, $B=\dim(S\cap T_i)=m+j=L-w$, $0<w<L$. With the pair marks fixed the family of these $S$ has dimension at least
$$
                          \max(0,1+Rw-cp_Z)                    \tag{1}
$$
by HIGHER §1 at either support ($c-w>1$). Work at the simultaneous generic point, with all indicated dimensions fixed.

Suppose $E_0\le E$, $H+w\le E_0$, $B\le b-k$ and **joint full-domain record dominance** holds at $E_0$ for $k$ of the original marks, in the sense of HIGHER §§1,3. Then
$$
       k B(E_0-H-w)+\max(0,1+Rw-cp_Z)\le H(E_0-H).          \tag{2}
$$
To prove it, append $E-E_0$ fresh generic pair products and project by them to $V_0$ via $\pi:V\to V_0$. For each original $i$, $\pi$ is injective on $S+T_i$, of dimension $H+w$: at each step the forbidden proper span can be avoided because products span the current quotient. The finitely many opens intersect, and after fixing generic original and fresh pair marks this remains true on a dense open of the moving contact family. Consequently
$$
 \pi(S)\cap\pi(T_i)=\pi(S\cap T_i),\qquad
 S=\sum_i(S\cap T_i).
$$
The second identity follows from the generators $J_i$. Thus the $H$-plane $\pi(S)$ uniquely determines $S$ on this open by inversion inside each fixed $T_i$ and summation over **all** original marks. The dimension (1) is not diminished. No contact hypothesis at the smaller dimension is invoked.

For the $k$ selected original marks the $B$-planes in their pair tangent domains mapping into $S$ are independent **in the joint domain** by FOLDED_CROSSES §3 because $B\le b-k$. Briefly, at a fixed original mark the other second marks span modulo its own mark and the second projection of this $B$-plane. Hence some $k-1$ are independent there, and by generic permutation symmetry any prescribed $k-1$ are. In a relation project modulo the selected second marks and use independence of the first marks. This kills each projective second velocity and then each projective first velocity. These preimage planes are unchanged when $T_i,S$ are projected to $V_0$, by the injectivity just proved.

For general records in dimension $E_0$, choose an $H$-plane in $V_0$ and independent $B$-planes in the $k$ domains. They cost at most $H(E_0-H)+kB(L-B)$ parameters. Requiring their sum to map into the chosen plane imposes $kB(E_0-H)$ independent linear conditions on the **one** joint record. Thus the dimension in the generic record fibre is at most $H(E_0-H)-kB(E_0-H-w)$, or the incidence is absent. This bound is invariant under simultaneous quotient basis change and the allowed joint-domain automorphisms preserving every domain and fixing the crosses. Dominance transfers it to the actual generic extended list. The lower bound (1) therefore gives (2).

## 2. Original five records

Put $v=1/L\le1/73$, $Q=E/L$, $u=Q-1$, $\gamma=c/L$, $U=1/(\gamma-1)$. The floor and the two flank hypotheses give
$$
 3-24v<Q\le\frac{10(1-8v)}{3-5v}\le q:=10/3-21v,\qquad
 \gamma\ge2-5v,\quad U\le(1-5v)^{-1}\le73/68 .              \tag{3}
$$
In particular $5/3<u<7/3$, $q>3$, $E-L>10$, $L<(E-L)^2-2(E-L)$ and $\lceil E/(b-1)\rceil\le4$. At $k=5$ take reserve $10$; $3(b-5)<E-10\le4(b-5)$ by (3), so $h=4,\ p_0=7$, $T=\lfloor(b-5)/4\rfloor\ge15$. Thus $p_0<a$, $(p_0-1)k=30\ge10$, $T\ge5$, $(a-p_0)T\ge45\ge35=(a-1)k-10$ and $10\le a+k-2$. This proves HIGHER (5).

For $x=w/L\le1/4$, note that
$$
 u/U-1\ \ge\ (68/73)u-1\ >\ (u^2-1)/4.                  \tag{4}
$$
The difference is concave and positive at $5/3,7/3$. By the derivative in HIGHER §2 its necessary bound is then $5\eta<C_1(Q)=Q^2/(Q-1)$ for either contact size: for $g/w<u$ the function in HIGHER (4) is increasing up to $u$; for $g/w\ge u$ the direct argument there applies. But $5\eta\ge5(b-8)/(b-4)>5-24v$. Also $C_1$ increases above $2$ and has derivative at least $3/4$ from $3$ upwards, so
$$
 C_1(Q)\le C_1(q)\le100/21-(63/4)v<5-24v .
$$
This contradiction eliminates the entire $x\le1/4$ range, in particular all $B>b-5$ since then $x\le12/L$.

For the rest put $z=1-x$, $y=g/w$ and $\delta=(u-y)/z$. Since $B\le b-5$ the small-contact estimate of EXACT_CONTACT_FLAG §3 used in HIGHER (2) gives $\delta\le U$. For $1/4\le x\le3/5$ the case $y\ge u$ is impossible by the same $C_1$ bound. For $y<u$ the strict necessary inequality in HIGHER (4) reads
$$
 5< Q+1+x\delta+(1-\delta/U)/y
       \le Q+1+\max\{xU,1/y\}.                              \tag{5}
$$
Indeed the last two terms form a convex combination with weight $\delta/U$. But $xU\le(3/5)(73/68)<2/3\le3-u$, and $y\ge u-(3/4)(73/68)$ gives $1/y<3-u$. For the latter, $(u-(3/4)(73/68))(3-u)>1$ at both endpoints $5/3,7/3$ and the product is concave. Thus the right side of (5) is below $Q+1+3-u=5$, a contradiction.

## 3. Six records after fresh radial projection

It remains that $x\ge3/5$, $0<z\le2/5$. Set
$$
             E_0=3b-6,\qquad Q_0=E_0/L=3-30v.
$$
At $k=6$ take reserve $12$, so $E_0-12=3(b-6)$. By the seven-row six-plane POLES core and the lifting test of THIRD §2, $p_0=\max(7,12-6+1)=7<a$, $(p_0-1)k=36\ge12$, $12\le a+k-2$, $T=\lfloor(b-6)/3\rfloor\ge19\ge6$, and $(a-p_0)T\ge57\ge42=(a-1)k-12$. These are the hypotheses for joint full-domain dominance at $E_0$, with no independence assumption on the actual planes. Further $B=zL\le b-6$ and
$$
 g/L=xy\ge(3/5)(5/3-(2/5)(73/68))
       >1/3+9/73\ge Q-Q_0,
$$
so $H+w=E-g\le E_0$. All hypotheses of (2) hold.

Put $A=Q+x\delta$, so $H/L=zA$. Since $R\ge cQ$, the charge in (2) is at least $\gamma L^2xz\max(0,\delta)$. Upon division by $L^2z$ the projected inequality forces
$$
 0\le N:=(Q_0-zA)(A-6)+6x-\gamma x\max(0,\delta).
$$
Here the quadratic part increases in $A\le q+73/68$ because $Q_0+z(6-2A)>0$ by $Q_0\ge3-30/73$ and $z\le2/5$. For an upper bound replace any negative $\delta$ by zero and then $Q$ by $q$. Writing $d=\max(0,\delta)$ gives
$$
 N\le Q_0(q-6)+6+z(6q-q^2-6)
       +xd[Q_0-\gamma+(6-2q)z]-x^2zd^2 .
$$
Since $q>3$, $6q-q^2-6\le3$, $Q_0-\gamma\le1-25v$ and $d\le(1-5v)^{-1}$, the $xd$ term is at most $x(1-25v)/(1-5v)\le x(1-20v)$. Therefore
$$
 N\le -1+2z+(20z-3)v+630v^2
   \le -1/5+5/73+630/73^2<0 .
$$
This final contradiction rules out the putative generic defect. As in the nine-row flank, interpolate a nonzero actual minor of degree at most $2abc$ on the integer grid and use the rank-one dimension lower bound for equality of the generic rank.
