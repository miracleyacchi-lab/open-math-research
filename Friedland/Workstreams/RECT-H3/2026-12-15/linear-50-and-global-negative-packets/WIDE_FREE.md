# More exceptions per cluster: a nearly full cubic guaranteed width

Use the multicast proof and its free-exception-count extension, with the same notation and the actual divided-column provenance. This extends their exception cap; it remains a sufficient theorem, not universal H3.

**Theorem.** Assume the strict negative interval $sL<E<(s+1)(L-s)$, $s\ge60$, and put $W=s(s-1)$ and $Y=E-sL$. For $Y\ge W$, the original H3 follows if there exists
\[
 1\le m_0\le s-20,\qquad
 m_0L\bmod Y\le(\lfloor m_0L/Y\rfloor-1)W.
\]
Consequently, using the established $Y<W$ constructions, the whole negative interval for $s\ge60$ is covered under the single inequality
\[
 Y^2+2WY\le (s-20)LW .
\]
In particular this includes **every** strict negative format with $L\le(s-22)W$. No gcd, parity, floor ratio or perfect-budget restriction is added.

## Construction and fixed spaces

Use the free-count allocation: partition the available exception count into full groups of size $m_0$ and at most one remainder. Give that remainder its upper cluster size first if necessary. Everything from the packing, clean matching and actual normalized columns remains the same. Replace the numerical cluster bound by
\[
 M=s-20,\qquad K=ML/Y+1 .
\]
The number of clusters is at least $v/M>Y/(2M)>10$. The forbidden-degree sum is at most $8K+2Y/W+9<L/2$ by $K\le L/(s-1)+1$ and $s\ge60$. For each owner its ordinary label count is $v_i\le s(4+Y/W)$, and as in the free-count proof $2v_i\le P_i$ (zero if no ordinary demand). The fixed-label and second-axis bounds become
\[
 r-N\le (2K+Y/W+4)s+m+3<2L,\qquad
 s+m+v_i+5\le6s+L/(s-1)+5<b/4 .
\]
For the former divide by $L$, use $Y\ge W$, $L>s(s+1)$, and bound by $(2s-39)/(s-1)+7/(s+1)<2$. For the latter use $b\ge L/2$ and the same bound on $L$. The same full rank on the fixed-label scalar spaces follows. The homogeneous space after fixing all exception rows and columns, active ordinary columns and special columns has dimension at least
\[
 (a-s-m)(b-s-m-v_i-5)>21\cdot(3b/4)>r-N
\]
with a weak inequality allowed on the factor 21. Thus subspace (2) of the multicast proof still exists, including when there is one normalized shared-unit specialization. Its image dimension is $m(L-2s-v_i-m+1)$.

## Rank on larger supports

Put $c_*=a-s-m\ge s+1-m$ and $\ell=\max(3,\lceil (a-m)/c_*\rceil)$. On a support of at least $\ell$ owners, the common annihilator on the first axis modulo the exceptional span is zero: the intersection of $\ell$ generic $s$-subspaces in dimension $a-m$ has dimension $\max(0,a-m-\ell c_*)=0$. On the second axis any three supporting owners suffice, exactly as in the multicast proof, since no ordinary source feeds three owners and the relevant vectors including exceptions have independent union by the $b/4$ bound. The remaining off-diagonal coefficients vanish by the same two-by-two nonzero minors. Thus the actual joint exception map on that support has rank $mL$.

For $m=1$ use the existing single-exception argument. For $m=2,3$, $\ell=3$ and the free-count proof already handles support of size two by the single-owner lower bound $2\kappa-P_i$. For $m\ge4$, $\ell-1\le m/2$ because
\[
 (m-1)(s+1-m)\ge2s\qquad(4\le m\le s-20)
\]
by concavity and its endpoints. The individual image dimension $m(L-2s-v_i-m+1)>mL/2$ by the second-axis bound. Hence every support of size $2,\dots,\ell-1$ has enough rank even from one owner's image, since $\kappa=Y+W<L$. Singleton support remains impossible. This proves the exact needed rank for every support before the remaining exterior labels.

## Exterior estimates without discarding the larger budget

It remains to check $N>mL+2aK+b$, $N\ge4a-6$, and $f(2s)-E>mL+K+2$ required by the same constant-ratio and varying-ratio counts. Since $r=ab-E>ab-(s+1)L$ and $r-N<2L$, it suffices for the first to have
\[
 ab/L-a\bigl(2M/Y+2/L\bigr)>s+m+4 .
\]
Here $b>W$: indeed $L=Y+J>W+s(s+1)=2s^2$ and $b\ge L/2$. Write $\gamma=2M/Y+2/L<0.036$. If $a\le W$, bound $ab/L\ge aW/(a+W)$; this minus $\gamma a$ increases on $[2s+1,W]$ because $W^2/(a+W)^2\ge1/4$. At $a=2s+1$ the first term exceeds $2s-4$, and $\gamma(2s+1)<7$ from the exact bound $2s/W+2/L$. Hence the desired lower bound exceeds $2s-11$, while $s+m+4\le2s-16$. If $a>W$, use $ab/L\ge a/2$, giving the same result directly. Now $2aK>4a$, so $N>4a$. Finally $f(2s)-E=sL-4s^2+2s-Y>(s-5)L>mL+K+2$ since $L>s(s+1)$, $K\le L/(s-1)+1$. The exterior dependence arguments, joint injectivity, actual tangent columns and integer interpolation all follow without change.

For the residue-free consequence choose $m_0=M$: if $Y^2+2WY\le MLW$, then $m_0L/Y\ge Y/W+2$, hence $(\lfloor m_0L/Y\rfloor-1)W\ge Y$ and the displayed residue inequality is automatic. For $Y<W$ invoke the original multicast and small-$Y$ manuscripts. If $L\le(s-22)W$, the residue-free inequality follows from $Y<L$.

**Remaining limitation.** This enlargement does not cover arbitrary rational ratios outside these windows. The perfect residual family in the separate note with $s=100,Q=211,p=130$ remains outside it by the same coprimality argument for all $m_0\le80$; no universal claim is made.
