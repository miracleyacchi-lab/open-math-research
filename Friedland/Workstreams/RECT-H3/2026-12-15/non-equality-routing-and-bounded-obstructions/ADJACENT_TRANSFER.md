# All adjacent non-equality transfers for lower size at least two

Use the preceding single-, multi- and unbounded-negative proofs and [the constant/varying-ratio refinement](VARIABLE_RATIOS.md). There is no further size or slope condition in the following **local** result.

**Theorem.** In every strict H3 format let $f(s)<E<f(s+1)$, $s\ge2$, $t=s+1\le a$. Take any positive target of size $s$ and any $m\ge1$ disjoint negative donors of size $t$ among the actual labels. Then the combined one-way first-order transfer has exact rank
\[
 \boxed{\min(\kappa_s,\ m(tL-E))}.
\]
Thus all negative slack can be used simultaneously with ordinary crosses up to the target dimension. This statement does not give an arbitrary global placement of the groups.

**Arithmetic reduction.** Write $\delta=f(t)-E\ge1$. Then
$\kappa_s=a+b-2t-\delta$ and $tL-E=t(t-1)+\delta$.
Let $m_0=\lceil\kappa_s/(tL-E)\rceil$; it suffices to prove the result for $m\le m_0$ since the first $m_0$ donors already fill the target. The single-donor case has been proved since $2t\le a+1$. For $2\le m\le m_0$ we have
\[
 a+b-2t\ \ge\ (m-1)t(t-1)+m\delta+1 . \tag{7}
\]
If $2t=a+1$, then $\delta>b/2+(t-2)/2$ as shown in the uniform refinement, impossible in (7). Consequently $d=a-2t\ge0$. Also $b\ge (m+1)t-1=s+mt$: in fact twice $b-t$ is at least the right hand side of (7), which exceeds or equals $2mt-2$ unless $t=3,m=2,\delta=1$; in that exception it is only one smaller and $2(b-t)$ is even. This proves all needed rectangle independence.

**Two donors.** For $m=2$ apply the minimum-rank proof with
$r-2(a+b-2)=(a-t-2)(b-t-2)-3t+\delta$.
For $t\ge4$ the product on the right is at least
$(t-2)(t^2-2t-1+2\delta)$, since both factors are at least $t-2$ and their sum is at least $t^2-t-3+2\delta$ by (7). This suffices. For $t=3$ it is enough that $(a-5)(b-5)+\delta\ge9$. This holds for $a\ge8$. For $a=7$ use $b\ge8$; only $(a,b,\delta)=(7,8,1)$ can fail, but then $r=24$ and the ceiling requires $299/33<c\le312/32$, impossible for integral $c$. For $a=6$ we have $\delta>a/4$, hence $\delta\ge2$, and (7) gives $b\ge7+2\delta$. Only $b=11,\delta=2$ could fail, but the bound on $f(a/2)-E$ gives $\delta\ge63/27>2$. There is no smaller $a$ because $2t\le a$.

**Three or more donors.** Set $N=r-s-mt=(a-t)(b-t)+1+\delta-mt$. We have $N\ge4a-6$: equivalently one needs
$(a-t)(b-t-4)\ge mt+4t-7-\delta$.
The left side is at least $t(mt-5)$ by $a\ge2t$, $b\ge(m+1)t-1$. This suffices since $mt(t-1)-9t+8\ge0$ for $t\ge3,m\ge3$ except $t=m=3$. In that exception the bound misses by only one, and equality in both lower estimates would require $(a,b)=(6,11)$, which violates (7). The actual product is therefore larger by at least one.

Apply the constant/varying-ratio proof of the uniform refinement, including the single-negative shortcut for $\delta>N$. For the varying-ratio case improve its estimate by keeping the exact
$f(s)-s=L-1+(t-2)(L-t)$.
Hence, since $a=2t+d$ and $b\ge mt+1$, its final bound becomes
\[
 \Delta\ge d((m-1)(t-2)-2)
 +(m-2)(t^2-4t+2)+(t-2)((m+1)t-3)-2t+1 .
\]
For $t=3$ the right side equals $d(m-3)+2m-3>0$. For $t\ge4$ the first term is nonnegative, the second positive, and the remaining terms positive. This excludes the dependent stratum and finishes the proof.

The result has no residual finite checks or undetermined rank in its stated range. It controls multiple donors **into one receiver**. It does not allow reuse of the same source relations at independently chosen targets. In particular the original global H3 theorem does not follow from local maximality alone.
