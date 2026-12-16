# Braided completion through t=b

**M+C.** In strict long-third H3 set $L=a+b-2$, $t=c-L$, $R=\lceil abc/(L+c)\rceil$. For
$$
          25\le a\le47,\qquad 4a\le b<400a,\qquad 5\le t\le b
$$
the actual tangent span has dimension $abc$, with bounded integer witness and generic rank $R$.

Use HALL_WINDOW for $3t\le b$ or $t^2+(a+3)t\le2(a-7)L$. Use the mixed test of SIX_GATES §§1–2 and the companion braid theorem. The following strengthens the latter test; it does not assume unrestricted coverage by that construction.

## 1. Sharing and parking

Retain the braid notation. Write $K=K_g$, $i=g-2$, $j=g-3$. Place the two parity labels in the **same** extra coordinate slot if present, reserving one slot even if absent. Their combined load is at most $d_i+2\le K$ because a group has size at least two and $K_--D\ge3$. The proof of simultaneous independence is unchanged: the two labels belong to different donors. Thus use
$$
            \ell_g^\circ=\ell_g-q_j-2-v_g .
$$
In the expansion of the second condition of (1) the right hand side is now
$$
 N_g-M_i+q_i+1+s_i+u_i(d_i+1)-q_j(K-d_j)+r_j-K(2+v_g).
$$
Hence it suffices that
$$
             (a-3)m_0+W+2\ge T(K_+-d)+K_+(2+V).                  \tag{3}
$$

**Parking alternative.** When $p_j\ge K_++3$, one may set $v_g=0$ if
$$
       (W+1)(K_--D-1)\ge M_++T-W+D+1.                            \tag{4}
$$
Indeed the $q_j+1$ satellite slots have at least $(q_j+1)(K-d_j-1)$ spare places before the primary group overlay. This overlay costs at most $W+D+1$, the ordinary columns plus $s_i+u_i$ derivatives. Slotwise nonnegativity holds by the original group-size cap. Thus (4) leaves room for all $\nu=q_i+1-W+p_j\le M_++T-2W$ unused active ordinary labels. More precisely, allot at each slot up to $K-d_j-1$ places **minus its primary overlay**, distributing the $\nu$ labels among these capacities. The extra primary labels from $i$ are outside that donor's active groups, so they are new coordinates. For donor $j$ at most $K-d_j-1$ additional core coordinates are used per slot. Delete these coordinates when testing the satellite combinations: at least $p_j-(K-d_j-1)\ge d_j$ core coordinates remain. Their restriction is injective on the whole coefficient plane, so combinations at that satellite stay independent modulo the added coordinates. The separate satellite coordinates and the ordinary satellite row still have disjoint support from this list. Thus both lists satisfy exactly the reverse-conditioning argument in the braid proof. No unknown ordinary extension has been counted twice.

**Smaller core.** Without parking, the condition $p_i\ge K_++3$ can be replaced by either of the following alternatives for a receiver:
* $p_i\ge d_i+1$ and $\ell_g^\circ\ge p_i$: use independent third coordinates, since the per-label coefficient rank $d_i+1$ is attained by linear velocity on a general coefficient plane, including the ordinary row;
* $p_i\ge d_i+4$ and $(p_i-3)\ell_g^\circ\ge p_i(d_i+1)$: use CUBEROOT at middle width $\min(K,p_i-3)$ and embed the witness. This yields at least the required rank by (1).

The smaller-core cases still require $\min M_i\ge K_+$ and all the other hypotheses on the dimensions, hence projection freedom is unchanged. Injectivity on the core in the satellite proof only needs $p_i\ge d_i$.

## 2. Analytic high-width lower strip

Take $a\ge25,\ b\ge150a,\ b/3<t\le12b/25$. Use HALL_WINDOW §§2,4 notation, in particular $D_0=2m_0-b$ (called $D$ there), $r=\min d_i$ and the centered integer shift there. Since
$$
 \frac{25b}{176}<\frac{bt}{2L+t}\le\frac{6b}{31},\qquad b\ge3750,
$$
we have $r>.141b,\ .57b\le m_0\le .597b,\ D_0+3\le.326m_0$. The last inequality follows from $D_0<6b/31+2/a$ and $m_0=(b+D_0)/2$. Thus all triple and double intersection tests in SIX_GATES §2 hold, $K_g\ge.674m_0$ and $d_i+1\le.326m_0$.

Here $P$ denotes either regular size in the **mixed** construction, not a braid core. The oscillation bound $2b+a+t$ and the midpoint choice within one give
$$
 |P-m_0/2|\le ((2b+a+t)/2+m_0/4+1)/r+1 < 11,
$$
so $.4945m_0\le P\le.5055m_0$. Also
$$
 \ell_g-(t/b)m_0
 \le a+\frac{t(a-2)}{2L+t}+\frac tb\le1.2a
$$
by substituting $D_0>bt/(2L+t)-2$ into $\ell_g\le a-2+t-D_0$. Therefore $\ell_g\le(.48+1.2/(.57\cdot150))m_0<.4945m_0$. All regular clusters are long, with $P\le K_g$, $P-d_i\ge.16m_0$. Moreover $\ell_g-2-(d_i+1)\ge a-9+t-2D_0\ge16$.

For clarity, the remaining mixed tests are those in HALL_WINDOW §4, long case. Each regular cluster passes the private-width test after at most two slot deletions because $P-\lceil P(d_i+1)/l\rceil\ge l-(d_i+1)\ge16$ for the retained length $l$. Thus the joint regular rank is the lesser of its intended size and the projected ambient dimension. For the whole-slot tests the two exceptional loads are individually at most $.326m_0$ and their total at most $.652m_0<K_g$. The whole foreground fits because at most $1.011m_0+2$ active labels contribute ordinary rows, $N_g\ge(a-2)m_0$ and $\sigma_g\le(2L+t)/a+1\le.18m_0$. For any $\nu$ ordinary regular blocks, supplement dimension $v\ge.16m_0\nu$ gives $v\ell_g\ge.652m_0+.5055m_0\nu$; this covers both exceptional loads and every requested ordinary row exactly as in the long case of HALL_WINDOW. Hence SIX_GATES proves this strip.

## 3. Exact complement on intervals of t

**C, integer hypotheses only.** Run python3 braid_window.py with assertions enabled, standard library, and compare braid_window.log. For every pair $(a,b)$ in the theorem, start immediately after the larger of the quadratic endpoint and the appropriate rational endpoint ($b/3$, increased to $12b/25$ when $b\ge150a$). The quadratic endpoint is computed by integer square root and both adjacent inequalities are checked. End at $b$. Consecutivity is checked with a cursor.

On any tested interval $[x,y]$ the critical rank increases weakly. The program uses
$$
 m=\lfloor R(x)/a\rfloor,\quad M=\lceil R(y)/a\rceil,\qquad
 d_0=\lfloor2R(x)/a\rfloor-b,\quad D_0'=\lceil2R(y)/a\rceil-b.
$$
Thus throughout the interval $m\le M_i\le M$, $K=b-M\le K_i\le k=b-m$, $d_0\le d_i\le D_0'$. The last pair uses consecutive floor increments, including cyclic wrap. Local program variables d,D are the interval bounds $d_0,D_0'$, not the owner count $2m-b$ in §2.

Put $U=\min(d_0+1,K-D_0'-1)$. Divide $D_0'+1$ by $U(U-1)$, taking one group of size $U$ per quotient unit, plus, if necessary, one last group of size at most $U$ whose product with its predecessor covers the remainder. Both the size and its total capacity are checked. Let $W$ be their total size. The discrepancy shift of the braid theorem uses the **actual** $D=\max_i d_i$ for each format, so $D-\min_i d_i\le1$ still holds regardless of the interval width. A common upper bound on $q_i$ is therefore
$$
    T=W+\lfloor(W+2b+a+y)/d_0\rfloor.
$$
Use $V=\lceil(M+T-2W)/K\rceil$, or zero after checking (4) and $p=m-T-2\ge k+3$. Equation (3) is then tested conservatively with $m,d_0,k$ in place of $m_0,d,K_+$. If $p\ge k+3$ the full-core argument applies, and positivity of $\ell_g^\circ$ follows as in the original gate. Otherwise set
$$
          H=a-2+x-D_0'-T-2-V\ \le\ \ell_g^\circ .
$$
The separate-slot alternative uses $p\ge D_0'+1$ and $H\ge M-W-1\ge p_i$. The embedded alternative uses $p\ge D_0'+4$ and $(p-3)H\ge p(D_0'+1)$; this is conservative since $p/(p-3)$ decreases.

Failed bounds bisect the integer interval; a failed singleton aborts. The replay checks 327,888 pairs, 993,694 accepted intervals, and 1,332,694,830 integer shifts in these intervals. Of the intervals, 655,759 use parking, 337,161 use the full core without parking and 774 use embedding without parking; none requires the separate-slot alternative. The SHA256 hashes each accepted ASCII record (a,b,lo,hi,method,park,cap,copies,last,T,v) in increasing order with comma delimiters and LF. The proof of the integer gates, not a sampled-rank extrapolation, gives the conclusion throughout each interval.

**O.** This manuscript alone has no claim for $t>b$ or for the remaining first-axis and width ranges. In particular the switch of the number of full destinations near $t=L$ requires its own argument.

The frozen HALL_WINDOW, NARROW_WINDOW and CENTERED inputs are at `58927f725f961e631b70391e5c009c50cb93fe14` in fortyeight-and-hall-windows; use BRAID.md of this packet for the common genuine quotient rows.
