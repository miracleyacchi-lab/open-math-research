# Small-width diagonal for five and six owners

**M.** Let $a\in\{5,6\}$, $a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $t=c-L$, $R=\lceil abc/(L+c)\rceil$. Then the true critical tangent rank is $abc$, with the H3 integer-grid witness, if
$$ b\ge2600,\qquad 1\le t\le b/5 . \tag{1} $$
This lowers the fifth-width threshold from $40000a$ on these axes. Combined with the first-interior mixed and repeated-eigenslot results it proves the entire interval $1\le t\le b-15a-240$ at $b\ge200a+1600$, i.e. $2600$ for five and $2800$ for six. We give a small sharpening of the overlap at the end.

Use the notation and actual construction of the first-interior mixed proof. Besides that manuscript the inputs are the archived four-consecutive-owners theorem for $R=\lceil a(2b+t)/4\rceil,\ b\ge3t+8$ (in particular for $2b>(at-1)(2a-4+t)$), G49B for the divisible case, and the original normalized cubic-root theorem, at 3036d9ffe739d6f428cc646b8c8020516dc39e04.

## 1. Centered integer allocation

Here $b\ge3t+8$, and $t\le25$ is covered by the four-owner inequality, since $(6\cdot25-1)(8+25)=4917<5200$. Assume $t\ge26$ and that the ceiling identity fails. Write $R=am+h$, $0\le h<a$, $D=2m-b$, $r=t/b$, $y=t-2D$. Use the divisible theorem if $h=0$. Otherwise failure implies
$$ ay-4h=a(2b+t)-4R>0 $$
because $abc/(L+c)\le a(2b+t)/4$. Take the balanced $M_i=m+u_i$ of the mixed proof. Thus each adjacent offset sum $u_i+u_{i+1}$ is a floor or ceiling of $2h/a$. For any active donor and target write $n_i=d_i+1$, $d_i=D+u_i+u_{i+1}$, $\ell_g=t-D+a-2-u_g-u_{g-1}$. We have
$$
 \ell_g-n_i\ \ge\ a-3+\lceil(4h+1)/a\rceil-2\lceil2h/a\rceil \ \ge\
 \begin{cases}1&a=5,\\2&a=6.\end{cases} \tag{2}
$$
Indeed the right-hand expression for $h=1,\ldots,a-1$ is respectively $(1,2,1,2)$ or $(2,3,4,2,3)$. Critical rounding gives
$$
 11\le D,\quad D\le t/2,\quad D/m\le.168,\quad
 m\ge1300,\quad K_g\ge.831m,\quad \ell_g\le.207m .
 \tag{3}
$$
For these bounds use $bt/(2L+t)-2<D<bt/(2L+t)+2/a$, with lower value at $b=2600,t=26$ greater than 10. The upper bound $D\le t/2$ uses integrality. The ratio bound uses $D<b/11+.4$ and $m=(b+D)/2$. Substitution in $\ell_g-rm=t-(1+r/2)D-rb/2+a-2-u_g-u_{g-1}$ gives $\ell_g\le rm+1.2a+1$.

Take $S_i,X_g$ and cyclic partial sums $C_i-C_{i-1}=S_i-X_{i+2}$ from the mixed proof §1. The range of the $C_i$ is now at most
$$
 (\delta+\tau+2\mu+2\kappa)\frac{a-1}{a}+5a
 \le (4.4m+a)\frac56+30<3.70m,
$$
where $\mu=R/a,\delta=2\mu-b,\tau=c-2\mu,\kappa=b-\mu$. This is the same interval calculation using the exact mechanical discrepancy $(a-1)/a$. Put $j=\lfloor 2h/a\rfloor$ and
$$
 y_i=C_i+\left\lfloor (D+j+1/2)m/2-(\max C+\min C)/2\right\rfloor+\lambda,
 \qquad 0\le\lambda\le a .
$$
Choose $\lambda$ so no $y_i$ is zero modulo $d_i$, possible since $D>a$. As before $y_i$ derivatives go to $B=i+3$, $S_i-y_i$ to $A=i+2$. Take one mixed label and $p_{i,B}=\lfloor y_i/d_i\rfloor$, $p_{i,A}=M_i-1-p_{i,B}$ regular labels. For both counts $p$ we have
$$
 |p-m/2|\le2.11m/D+1,\qquad .30m\le p\le .70m,
 \tag{4}
$$
since $|y_i-d_i m/2|\le1.85m+.25m+7$. All mixed ranks lie between 1 and $d_i-1$. The demands are met exactly.

Write $k_g=\lceil N_g/\ell_g\rceil$, $N_g=R-M_g-M_{g-1}$. For $D\le20$, use $\ell_g\ge t/2+a-4\ge14$ ($15$ if $a=6$) and $N_g\le(a-2)(m+1)$, so $k_g\le.268m$, while $d_i\le22$. For $D\ge21$, (2) gives $\ell_g\ge23$, $k_g\le.175m$, while $p\ge.398m$ by (4) and $d_i\le.170m$. In either case
$$ p\ge d_i+k_g,\quad p\le K_g,\quad 3(D+2)\le m,\quad 2(D+2)+k_g\le K_g . \tag{5} $$
In (5) the third and fourth bounds are for all targets and the counts $p$ may belong to either group of the source. We do **not** require $D\ge k_g$.

## 2. Genuine incidence and the reserve

Use the two regular clusters and the one mixed label per owner exactly as in §§2–3 of the first-interior mixed proof. Its triangle-plus-leaf dominance applies by (5). At an active donor its other regular group can still be given a projected span containing a general middle $k_g$-plane $V_0$: only $p\ge d_i+k_g$, $p\le K_g$, $K_g\ge 2(D+2)+k_g$ and the balanced rank counts were needed. The only role of $D\ge k_g$ in that proof was to arrange *both* projected group spans of an ordinary-only donor to contain the very same reserve. This is unnecessary.

Specifically, fix the target. Let $H$ denote the span of all active regular tests and the incoming mixed tests, including their ordinary rows. We will prove that projection away from a general $V_0$ makes $H$ span the resulting smaller ambient space. For any one ordinary-only group it therefore suffices to arrange its projected span to contain $V_0$. This is an open rank test $H+(\text{group span})\otimes\mathbf C^{\ell_g}=V_g\otimes\mathbf C^{\ell_g}$, for which different groups may have separate witnesses. For a given ordinary-only group lift a basis of $V_0$ into $U_u$ once, independently modulo the two prescribed physical images $A_W,B_W$ of that source: their sum projects into dimension at most $2d_u$, so (5) suffices. Include these lifts with its own marked image and extend the two groups disjointly as before. No second list of lifts is needed. Since all these rank opens concern group **spans** and do not depend on the ordered bases of ordinary-only groups, they can be imposed simultaneously. In each such group the individual ordinary columns have freely varying ordered basis vectors; each can add one dimension until full since its group span times the third space fills modulo $H$. Concretely specialize each successive column in the group span, using a free third vector, and then impose the basis opens. The same argument applies to the unassigned regular group of an active donor, whose basis variations preserve $H$ by the mixed proof §3. Ordinary-only exceptional labels are free.

## 3. The tight local gate after deleting slots

Fix $g$, abbreviate $K=K_g,\ell=\ell_g,k=k_g$, and call the two incoming regular clusters $i=1,2$ with data $p_i,n_i$. Set $T=p_1 n_1+p_2 n_2$. By the allocation, the active regular and mixed tests together number
$$ T+\sum_{i=1}^2(r_{i,g}+1)=K\ell+\sigma_g-N_g+p_1+p_2+2\le K\ell . $$
Indeed $\sigma_g\le.88m+3$, $N_g\ge3m$, and $p_i\le.70m$. Also $T\ge(K-k)\ell$ since $N_g\le k\ell$ and $p_i\ge r_{i,g}$. We first show the regular ranks are $T$ in middle size $K$ and $(K-k)\ell$ in size $K-k$.

If $\ell-n_i\le4$ then $y\le6$ by $a\ge5$ and the binary offsets. Since $y>t^2/(2L+t)-4/a$, this implies $r<.077$ and $\ell\le.084m$ by (3)'s estimate with $r$ retained. Thus $p_i\ge3\ell$ in this case. In all cases $p_i\ge\ell$ and
$$ p_i-\left\lceil p_i n_i/\ell\right\rceil\ge3 $$
by (2), or by $\ell-n_i\ge5$ otherwise. Hence the cubic-root normalized test and the private-column pooling of the mixed proof §4 give the two claimed ranks. The latter is enough for the reserve in §2.

For the two mixed slots, consider either nonempty subset, of size $j'=1$ or $2$, and put $\ell'=\ell-j'$. The increment from adding all $K$ middle dimensions at each of those slots to the regular span equals $j'K$ plus the projected regular rank minus $T$. If both $\ell-n_i\ge3$, the same pooling works at $\ell'$: the gap is still at least three or $p_i\ge3\ell$, by the preceding paragraph. Thus the increment is $\min(j'K,K\ell-T)$, sufficient for the prescribed mixed groups.

Otherwise some $\ell-n_i\le2$, so $y\le4$ and $r<.065$, $D/m\le.066$, $K\ge.933m$, $\ell\le.072m$. Here for each cluster use
$$ s_i=\min(p_i-3,\lfloor p_i n_i/\ell'\rfloor) $$
private middle directions, capping if the total reaches $K$. The regular tests fill these directions times the entire $\ell'$-space by the cubic-root theorem: $s_i\ge n_i$ by (4) and $p_i\ge\ell'$, while smaller capped sizes follow by projection. Consequently the increment is at least
$$
 \min\{K\ell-T,\ j'K-\textstyle\sum_{i=1}^2(p_i\max(n_i-\ell',0)+3\ell')\}.
$$
Indeed the expression in the sum bounds $p_i n_i-s_i\ell'$ whether the floor or $p_i-3$ binds. For $j'=1$ the sum costs at most $6\ell$ by (2), leaving more than either mixed demand. For $j'=2$ it costs at most $p_1+p_2+6\ell$. If $D\ge20$, (4) gives $p_i\le.607m$, so $2K-p_1-p_2-6\ell\ge.220m>2(D+2)$. If $D<20$, $\ell\le D+5\le24$ because some $\ell-n_i\le2$; then $2K-1.40m-144>2(D+2)$ by $m\ge1300$. Thus each subset passes the independent-representatives test for the genuine mixed planes, of sizes $r_{i,g}+1\le d_i$. This proves the full indicated rank of $H$. Completing by §2, intersecting the target opens, reversing the actual limits and applying minor interpolation give the claimed theorem.

## 4. A six-owner endpoint

For $a=6$, $2600\le b<2800$ the old mixed upper bound $b/2-10a-80$ is within ten of $.45b$. The first-interior mixed proof in fact works up to $b/2-10a-65$ throughout $a\ge5,\ b\ge200a$: only the estimates $m-3D\ge8a+63$ and $(1/2-r)m\ge5a+40$ change, to $8a+51$ and $5a+32.5$. The first still implies its (4); the second still yields $\ell_g\le m/2-35$ since $5a+32.5-(1.2a+1)\ge35$. No other gate tightens. Thus for both five and six owners the combined interval reaches $b-15a-240$ as soon as $b\ge2600$.

**Scope.** The lower interval and the cited overlap are proved by open rank witnesses, not inferred from a finite sweep. Smaller widths and the remaining middle ratios are not closed by this argument.
