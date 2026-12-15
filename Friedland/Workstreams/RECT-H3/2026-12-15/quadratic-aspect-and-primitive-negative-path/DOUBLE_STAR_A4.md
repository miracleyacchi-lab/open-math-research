# Double-edge stars for the strict four-row branch

Work over characteristic zero with $a=4$, $4\le b<c<3(b-1)$ and $r=\lceil4bc/(b+c+2)\rceil$. Put $p=3b-r$, $h=r-c$. Thus $2b\le r\le3b-2$ by the two endpoints $c=b+1,3b-4$, $h>0$, and $2\le p\le b$.

**Theorem.** H3 holds if there are nonnegative integers $n_1,n_2$ with
$$
 n_1+2n_2=p,\qquad
 n_1\left\lceil \frac{c+1}{h+3}\right\rceil+
 n_2\left\lceil \frac{2c+4}{h+6}\right\rceil\le b.
$$
The case $n_2=0$ is the previous path theorem (Friedland/Research/2026-12-09/path-forest-rectangular/PROOF.md, blob 8e413f12ded49de6d8305cae40a5139de4ef723e). The new second summand has no intrinsic dimension loss: for $2n_2=p$ the sum of all its component slack numbers is $r(b+c+2)-4bc$, the exact H3 slack. In particular the gate holds when $p$ is even and $p\mid2b$. The ceiling gate is sufficient only, not an equivalence with H3.

Choose $n_1$ ordinary paths and $n_2$ double stars, with positive sizes $t$ summing to $b$, at least the respective ceilings. Double stars need $t\ge2$, automatic since $h\le b$ (indeed $r\le b+c$ by $4bc\le(b+c)^2$) and $c>b$. Ordinary paths on disjoint coordinate vertices of $B$ have $3t-1$ slots as in the cited paper. A double star has one mark at each vertex, $y=e_v$, and two marks on each edge from the centre $0$ to leaf $v$, with $y=e_0+\gamma e_v$, $\gamma=1,2$. This gives $3t-2$ slots, hence $r$ in total. Choose $c$ singleton slots with $z=e_j$ and make the remaining $h$ mixed with arbitrary $z$. In double stars keep every vertex singleton; choose mixed slots in complete pairs on their own leaf, with at most one further mixed edge slot globally and only if $h$ is odd. This is possible: fill as many complete pairs as possible, put remaining mixed labels on the ordinary paths if double slots run out, and otherwise use one odd leftover slot when needed. Total edge capacity in all double stars plus all ordinary slots is at least $r-b>h$. All first factors $x$ are freely variable.

For a conormal $F$ put $U_j(v)=F(-,e_v,e_j)$. The radial equations at all slots and the B-arm of singleton $j$ give on a double star
$$
 U_j(v)\in\mathrm{ann}(x_v,x_j),\qquad
 (U_j(0)+\gamma U_j(v))(x_{v,\gamma})=0 .
$$
If $j$ lies outside the star, the root has two free coordinates and each pair of radial equations solves uniquely for the two leaf coordinates on a nonempty open. If $j$ is an internal vertex, its A-arm sets its covector to zero; the edge pair propagates zero from that vertex to the root and then every leaf by generic invertibility. If $j$ is an internal edge, its A-arm sets $U_j(0)+\gamma U_j(v)=0$. The leaf covector now annihilates $x_v,x_0,x_j$ and, since slopes differ, the other edge first vector. Thus both covectors vanish and zero propagates. These are genuine generic statements on the same unrestricted first factors.

On a fixed star of size $t$, a mixed channel $m$ contributes
$$
 \sum_j z_{mj} U_j(v)(x_m)=0\quad(0\le v<t).
$$
If internal on $(v,\gamma)$, it also contributes $\sum_j z_{mj}(U_j(0)+\gamma U_j(v))=0$. Write $\delta=1$ for an internal mixed label and $0$ otherwise. We prove the following capacities for detecting disjoint sets of surviving singleton columns (two unknowns per column):
* One channel can detect $\lfloor(t+2\delta)/2\rfloor$ columns.
* When $t$ is odd, two external channels, or the two internal labels at a common leaf, can together detect $t+2\delta$ columns.

For a single channel start with two vertices (centre and one leaf, the marked one for an internal channel). For two channels start with three vertices including the marked leaf when internal. The code double_seed.py checks four fixed base minors by exact Gaussian elimination modulo 1009. Entries are evaluations of the original integer equations just displayed, including all the radial and singleton B-arm equations (no propagation denominators). The vertices are numbered in order, followed by consecutive pairs of edge slots, the outside columns, and finally the external mixed channels if used. The first vector in slot $i$ has component $k$ equal to the residue of $11^{(4i+k+6)^5+23(4i+k)^2}$ modulo 1009, zero-based. One channel uses $1+\delta$ outside columns with unit coefficients. For the pair, use $1+\delta$ distinct private columns for each channel and a last shared column, also with unit coefficients. Other coefficients vanish. Full rank in this finite calculation makes each respective characteristic-zero determinant polynomial nonzero. It suffices to work on the intersection with the ordinary invertibility opens for leaf propagation.

Grow by two fresh leaves at a time, adding one new private outside column for each channel. Keep the old coefficients, with unit weights on its own new column only. Denote the new columns' first factors by $A,B$ (use an extra arbitrary auxiliary vector $B$ for a single channel). On a fresh leaf with generic vertex vector $u$ set
$$
 x_{v,1}=A+B,\qquad x_{v,2}=A+2B+u+\epsilon w.
$$
The two new leaves use independent $u,w$. For column $A$, write $P=U_A(0)$ and $Q=U_A(v)$, so $Q(A)=Q(u)=P(A)=0$. Its equations yield $Q(B)=-P(B)$ and
$$\epsilon Q(w)=P(B)-P(u)/2-\epsilon P(w)/2.$$
For column $B$ the corresponding identity is $\epsilon Q(w)=(P(A)-P(u))/2-\epsilon P(w)/2$, now with $P=U_B(0)$ and $Q=U_B(v)$. Thus after multiplying the new scalar rows by $\epsilon$, their limit on the respective private columns is the displayed functional times a nonzero scalar: the pole direction annihilates $A,B,u$ and evaluates nontrivially on the channel vector generically. For any earlier outside column the leaf determinant is generically nonzero already at $\epsilon=0$ because $A,B,u$ and its first vector are independent. Each channel ignores the other private column. The two fresh leaves give two independent functionals on each new root plane: vary $u$ freely, noting the nonzero coefficient of $P(u)$. The two independence conditions intersect by polynomial openness. Old rows have no poles. The limiting block triangular minor is nonzero, hence a finite generic choice works. This proves the claimed capacities by induction; for an unpaired channel with odd $t$ ignore one unmarked leaf. Any smaller number of selected columns follows by taking a subset, allowing dummy outside columns for the full determinant argument. No actual auxiliary labels are required.

If $h_i$ mixed slots are inside a star, exactly $c-(3t-2-h_i)$ outside columns survive. At odd $t$, pair internal channels at the same leaf and pair external channels arbitrarily, leaving at most one unpaired channel by the slot choice; when $h_i$ is odd then $h$ is odd too. The proved total capacity is $\lfloor ht/2\rfloor+h_i$, enough precisely under $(h+6)t\ge 2c+4$. Partition these outside columns among channels or pairs, setting their $z$ supports disjoint across parts. Their determinant opens intersect in the same free factors. On each ordinary path the cited one-dimensional detector applies unchanged: there are $3t-1$ own labels, so the condition is $(h+3)t\ge c+1$. Its outside labels need only generic first factors, not any particular $B$ slots.

Finally the different components need not use the same specialization of the mixed $z$ vectors in these determinant tests. Each test proves a nonzero polynomial on the *same* unrestricted $x,z$ space with fixed $y$. Their product is nonzero, so one simultaneous choice forces every conormal to vanish, yielding full tangent rank. The usual maximal-minor and finite-grid bridge to H3 applies. This is a general proof with four constant-size finite seeds, not a numerical sweep over formats. It does not remove the remaining ceiling restrictions.
