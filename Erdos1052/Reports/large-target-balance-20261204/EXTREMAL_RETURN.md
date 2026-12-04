# Equality in the one-vertex return bound

Let \(N\) be an exact unitary perfect number, with odd repeated \(b^t\parallel N\). In the singleton forest owned by \(b\), let \(p\) supply \(w=v_b(p+1)>0\). The [single-vertex bound](SELF_DISPERSION.md) gives \(2w\le t\). If equality holds, necessarily
\[
 w=1,\qquad t=2,\qquad b=2^h-1\ \text{prime},\quad h\ge2,\qquad p=2b-1.
\]
Moreover the **whole** forest owned by \(b\) consists of the single path with bottom \(p\), with \(h-2\) successive rootward steps \(z\mapsto2z-1\) up to the prime \((b^2+1)/2\). The source is exactly twice that top, and the bottom row is \(p+1=2b\). The second copy of \(b\) required by \(N\) must come from another primary source forest. In particular \(2w\le t-1\) for every \(t>2\) satisfying the hypotheses.

**Proof.** Assume \(t=2w\) and put \(B=b^w\ge3\). Write \(p+1=2kB\) with integer \(k\ge1\). Follow the path from \(p\) up to its \(b\)-source root, absorbing ordinary siblings and repeated side factors into each upward integer multiplier \(m_i\ge2\). The resulting affine map is \(z\mapsto\alpha z-\beta\), \(\alpha\ge1\), \(0\le\beta<\alpha\). Let \(C\) contain the source factors other than this root, including the dyadic factor. Since \(b\) is odd, \(C\) is positive and even. Then
\[
 B^2+1=C\big(\alpha(2kB-1)-\beta\big).
\]
Hence \(C(\alpha+\beta)+1=mB\) for a positive integer \(m\), and \(B=2kC\alpha-m\). Since \(C(\alpha+\beta)+1\le2C\alpha\), we obtain \(m(kB-1)\le B\). At \(B\ge3\) this forces \(m=k=1\). Consequently \(C(\alpha+\beta)=B-1\), \(2C\alpha=B+1\), and \(C(\alpha-\beta)=2\). Thus \(C=2\) and \(\alpha-\beta=1\). The difference starts at 1 for the empty path and updates by \(\delta\mapsto m_i\delta-1\). On positive integers with \(m_i\ge2\) it cannot decrease; final value 1 forces \(m_i=2\) at each step. If the path has \(L\) steps, then \(\alpha=2^L\) and \(B+1=4\alpha=2^{L+2}\).

If \(w\) were positive even, then \(b^w+1\equiv2\bmod8\), incompatible with this power of 2 divisible by 4. For odd \(w>1\), the quotient \((b^w+1)/(b+1)\) is an odd integer greater than one, also impossible. Hence \(w=1\), \(b=2^{L+2}-1\), and \(p=2b-1\). With \(C=2\) there is no other root; with all \(m_i=2\) there is no side factor, and \(p+1=2b\) leaves no singleton child. The claim about external supply follows from the exact column \(t_b=2\).

**Known examples.** At \(N=90\), \(3^2+1=2\cdot5\) and \(5+1=2\cdot3\). Here \(b=3,\ h=2,\ L=0,\ w=1\), and \(2^1+1=3\) provides the external copy. For Wall's number \(b=5,t=4\) the self forest contains \(313,157,79\) and the only positive return has \(w=1\) at 79, strictly below \(t/2\). The remaining three known examples have no odd repeated base. The classification gives necessary conditions on a Mersenne base, not sufficiency for a new exact solution.

## A cyclotomic improvement for every exponent

In the same setting, uniformly over odd bases, exponents, forests and depths,
\[
                 \boxed{\ 4v_b(p+1)\le t+\varphi(2t).\ }                    \tag{1}
\]
For example if \(3\mid t\), the right side is at most \(5t/3\), and the single-site return is at most \(5t/12\). On a sequence with \(\varphi(2t)/t\to0\), the maximal single-site fraction is at most \(1/4+o(1)\).

Put \(g=t-2w\ge0, A=b^g, B=b^w\), retaining \(C,\alpha,\beta,k\) as above. Then
\[
 AB^2+1=C(\alpha(2kB-1)-\beta),\quad
 mB=C(\alpha+\beta)+1,\quad AB=2kC\alpha-m .
\]
In particular \(m(kB-1)\le AB\), and eliminating \(B\) yields the exact cofactor restriction
\[
 C\big((2km-A)\alpha-A\beta\big)=m^2+A.                                  \tag{2}
\]
Thus \(mk\le A B/(B-1)\) and \(C\mid m^2+b^g\). For \(w=1\) inequality (1) is immediate since \(t\ge2\), and the case \(g=0\) was settled above. Otherwise \(B\ge9,\ A\ge3\), so \(C\le(81/64+1/3)A^2\).

The one ordinary prime root outside \(C\) divides some \(\Phi_{2d}(b)\) with \(d\mid t\) and \(t/d\) odd. For \(b\ge3\), Möbius inversion bounds every \(\Phi_n(b)\) from above by \((9/5)b^{\varphi(n)}\). Indeed deleting numerator factors in the normalized Möbius product only enlarges it. The product of all possible denominator factors is at least
\[
 (1-1/b)\big(1-\textstyle\sum_{j\ge2}b^{-j}\big)=1-1/b-1/b^2\ge5/9 .
\]
Since \(2d\mid 2t\), \(\varphi(2d)\le\varphi(2t)\). Consequently \(b^t+1\le (81/64+1/3)(9/5)b^{2g+\varphi(2t)}< b^{2g+\varphi(2t)+1}\). Comparing integer exponents proves (1). This incorporates all cyclotomic factors of the actual source via the complementary cofactor; it does not put all of their mass below a fixed prime threshold. [Exact replay of (1) and (2)](verify_self_dispersion.py).
