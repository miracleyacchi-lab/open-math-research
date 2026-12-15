# G51 shared-label Cauchy chains, without M≥2d

**M.** With the actual G49A normalization \(M>K>d+1\) and a genuine fraction \(M(d+1)=K\lambda+r,\ 0<r<K,\ \ell=\lambda+1\), let \(h=M-\ell\ge0\). Choose \(K-d\) positive chain lengths \(m_\nu\) summing to \(K\). If each satisfies \(m_\nu(h+2)\le M\), the genuine original/private ranks are \(M(d+1)\) and \(K\lambda\), and the diagnostic augmented rank is \(\min(M(d+1)+d,K\ell)\). In particular G50F holds. See the exact piecewise improvement below. This result is stronger in depth than the disjoint-pair quadratic-chain criterion and does not demand \(M\ge2d\).

## 1. Actual normalization with shared labels

Use \(K\) distinct source labels, corresponding to the coordinate basis \(Y_j=e_j\) of the target quotient. The \(d\)-plane \(W\) is spanned by the true differences \(e_u-e_v\) along the \(d=\sum_\nu(m_\nu-1)\) edges of disjoint paths on these \(K\) labels. Successive edges may share one actual label; no second independent copy is introduced. The differences are independent and kill the ones functional. Take \(v(T)=T^2\) so the exact completed \(\mathrm{DD}_{ij}=t_i+t_j\). Choose all slopes distinct nonzero with all pair sums (including self sums) nonzero.

At third length \(p\) select a generic \(p\)-plane evaluation image \(Z=\ker P\subset\mathbb C^M\), where \(P\) has \(h_p=M-p\) rows. For dual unknown \(X\), let \(p_j=(z_i^\mathsf T X e_j)_i\in Z\). The derivative along edge \(u\to v\) imposes, literally, \((t_i+t_u)\,p_u(i)=(t_i+t_v)\,p_v(i)\) at every evaluation \(i\). Thus on each chain, with the same sequence \(x\in\mathbb C^M\) for all its vertices,
\[
             p_j=\operatorname{diag}\bigl(1/(t_i+t_j)\bigr)x
                 =D_j x .
\]
The unrestricted derivative kernel is exactly the sequences satisfying \(P D_j x=0\) for all chain vertices. Middle normalization remains the published G49A assignment: any \(W\subset\ker\mathbf1\) of dimension \(d\), any projected \(Y\), and any such \(t_i,v_i,z_i\) are allowed before rank open intersection.

For the diagnostic \(D=Y(W)\), its path basis is the independent set of differences \(e_u-e_v\). A generic single third vector \(z_*\) is represented by a shared row \(\Psi\) on \(Z\). Its diagnostic tests on a chain are exactly \(\Psi(D_u-D_v)x=0\) over the \(m-1\) edges. Ordinary rows at the chain's \(m\) original coordinate labels impose distinct coordinate zeros of \(x\), up to nonzero multiples. The \(M-K\) remaining ordinary rows can each be assigned to any chain by choosing that \(Y_i\) to be any one coordinate vector of that chain; they enforce its own fresh coordinate zero. These unpaired labels do not affect \(YW\), \(YTW\), or \(D\), since their columns vanish in \(W\).

## 2. Exact simultaneous support ranks

A matrix of \(s\) rows \(1/(t_i+\tau_j)\) on any \(s\) distinct indexed columns is Cauchy and invertible for distinct \(\tau_j\) and \(t_i\) and nonzero denominators. This also follows by common denominator and the degree-\((s-1)\) numerator interpolation. Consequently each row of \(P\), supported on at most \(m\) chosen coordinates, can contribute their full rank under the \(m\) chain scalings \(D_j\).

For the other family, the \(m-1\) functions \(1/(T+t_u)-1/(T+t_v)\) along a path span all polynomials of degree at most \(m-2\) divided by the common denominator \(\prod_{j\ {\rm on\ chain}}(T+t_j)\). Indeed the simple fractions give a basis of numerators of degree \(\le m-1\) (evaluate at their poles), and the span of path differences is the codimension-one space with zero sum of simple coefficients, exactly cancellation of the leading degree. Thus the one additional row \(\Psi\), supported on at most \(m-1\) selected coordinates, contributes full rank there. For any fixed coordinate subset \(I\), allocate disjoint supports inside \(I\) among the \(h_p\) rows of \(P\) of capacity \(m\) and, if used, the common \(\Psi\) row of capacity \(m-1\). Taking rank minors produces
\[
 \min(|I|, m h_p)\qquad\text{or}\qquad
 \min(|I|, m h_p+m-1)
\]
for the exact restricted stacks with no diagnostics or with diagnostics. The finite support/chain conditions and the full-rank \(P\), nonzero \(\Psi|_Z\) opens intersect. This proves exact kernel dimensions also after committing all chosen coordinate zeros, not genericity of arbitrary conormal subspaces.

## 3. Exact general core gate and aggregate ordinary allocation

For the three rank problems define the post-derivative-and-own-coordinate remaining chain dimensions (the positive part denotes the actual dimension):
\[
 \begin{array}{c|c}
 \text{rank target}&\text{chain residual after its }m\text{ basis ordinary tests}\\
 \hline
 \text{original at length }\ell&[M-m(h+1)]_+\\
 \text{private at length }\lambda&[M-m(h+2)]_+\\
 \text{augmented at length }\ell&[M+1-m(h+2)]_+ .
 \end{array}
\]
Assign the \(M-K\) other actual ordinary tests separately for each rank witness, then meet the nonempty opens on the common raw data. Each assignment kills one residual dimension until its chain has none. Thus a saturated rank target is attained if the sum in its row is at most \(M-K\), with no requirement on simple dimension clipping. For an underfull rank target, exact row independence is attained whenever no bracketed term is negative and the sum is at least \(M-K\).

Under \(m(h+2)\le M\) all three rows are unclipped. The original sum is \(M-K+(K-r)\) (strict underfull at \(\ell\)). Private is \(M-K-r\), automatically at most \(M-K\). Augmented is \(M-K+(K-r-d)\), so either needed rank follows by the sign of \(K-r-d\). This proves all three rank assertions under the stated simple gate. The piecewise version can be strictly stronger. Diagnostic rows are not counted as genuine rows in the original or private ranks. The fixed-quotient flag transfer remains G50B's assertion.

## 4. Explicit family far below the prior width

For any integers \(j\ge2,s\ge1,d\ge j(s+3j-2)\), put \(K=d+j\), \(M=K+d-s\). Then \(d>s\), and as before
\[
 \lambda=2d+2-j-s,\qquad r=(j-1)(j+s),\qquad h=2j-3,
\]
with \(r\) a genuine remainder because \(0<r<K\) under the given bound. Choose \(j\) balanced lengths; they satisfy
\[
 (h+2)\lceil K/j\rceil
 \le(2j-1)(d/j+2)\le2d+j-s=M.
\]
The new theorem therefore covers **arbitrary \(s\)** under the displayed linear \(d\) gate for fixed \(j\). At \(j=2\), it includes \(s\) up to \((d-8)/2\), so ones with \(M\) about \(1.5d\), far below the preceding \(M\ge2d\) chain regime and \(M\ge K+d-1\) bin regime. All are local genuine fractions; no claim of full graph existence or unrestricted H3.


## 5. All widths in a congruence class and near-all widths at fixed chain count

Write \(j=K-d\ge2\), \(\tau=M-K>0\), and \(g=h+1=\lceil (j-1)M/K\rceil\), by dividing \(M(d+1)=M(K-j+1)\). In the already covered region \(M\ge K+d-1\) there is nothing to prove, so one can assume \(K<M<2K\) and \(j\le g\le2j-2\).

* If \(j\mid K\), take all lengths equal to \(m=K/j\). Because \(M/K>1\), \(g<(j-1)M/K+1<jM/K\), so \(mg<M\). Thus no original clipping occurs and its underfull rank is exact. For each of private and augmented all brackets before clipping are equal: if nonnegative the unclipped expected sum gives exact rank; if negative all clip to zero, on the saturated side. Hence all three ranks hold for **every** genuine \(M>K\), with no width gate.
* For \(j=2\) and odd \(K=2k+1\), below the already covered range one has \(k\ge2\), \(g=2\); lengths \(k,k+1\) satisfy \(2(k+1)\le M\) automatically. If the private or augmented brackets have mixed signs, their total positive part is at most \(M+1-3k\le M-K\) since \(3k\ge K+1\). If both do not clip, the expected exact sum applies, and if both clip the rank is saturated. Thus when \(j=2\) all \(M>K\) are solved, also without the divisibility assumption.
* For any \(j\ge2\) and \(K\ge3j^3\), all three ranks hold for **every** \(M>K\) except possibly \(1\le \tau<j-(K\bmod j)\) when \(K\) is not divisible by \(j\). To check this use the balanced sizes \(m_0=\lfloor K/j\rfloor\), \(m_1=m_0+1\), and \(s_0=K\bmod j>0\). If \(g=j\), the longest original constraint is \(m_1g=K+j-s_0\le M\) except in exactly the stated short interval. If \(g\ge j+1\), then
\[
 m_1 g-\frac{(g-1)K}{j-1}
 = m_0\frac{j-g}{j-1}+g-\frac{(g-1)s_0}{j-1}
 \le -\frac{m_0}{j-1}+2j-2\le0 ,
\]
so \(m_1g<M\) by the defining ceiling. For private/augmented, a mixed-sign bracket family has positives bounded in sum by \(j(g+1)\le j(2j-1)\), because the two bracket values differ by \(g+1\). If \(\tau\) exceeds this, there are sufficient spare rows to saturate. If \(\tau\le j(2j-1)\), even \(m_0(g+1)\ge(K/j-1)(j+1)>K+\tau+1=M+1\) under \(K\ge3j^3\), so every private/augmented bracket clips to zero. Nonnegative brackets always give the expected exact rank side. This proves the claimed near-all-width statement.
