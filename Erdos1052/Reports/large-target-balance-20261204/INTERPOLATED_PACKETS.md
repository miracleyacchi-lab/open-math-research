# Interpolation on overlapping packets of independent words

Fix \(k\ge1\), distinct sampling integers \(s_0=0,s_1,\ldots,s_{k-1}\), fixed nonzero integers \(d_i\), and odd integer tags \(T_i=M_i b_i-U_i\) at fixed ordinary tips. The words and multipliers \(M_i=2^{H_i}5^{W_i}\) can vary independently, with \(H_i\ge1\) (remove fixed empty words first). Suppose that the **whole packet products**
\[
 B_j=\prod_{i=1}^k(T_i+s_j d_i M_i)
\]
are positive odd integers with the sparse quotient property of [the multi-root packet theorem](PRODUCT_TAGS.md). Each packet can consist of \(k\) variable binary prime roots, for \(k^2\) roots in total. This incidence pattern has no packet containing only one type when \(k>1\). No individual root is assumed sparse.

Let \(Y_i=d_i M_i/T_i\), \(A=B_0\). Suppose the five-side root product is \(F(A,Y_1,\ldots,Y_k)\), with \(F\) a fixed polynomial with rational coefficients integral at 2. Exactness requires \(C F=1+5^e\) for fixed even \(C\). (For an ordinary root product \(C=2\).) Then \(e\) is bounded. In particular this includes asymmetric tip evaluations
\[
 \prod_i(T_i+\lambda_i d_i M_i)=A\prod_i(1+\lambda_i Y_i)
\]
for any fixed, separately chosen 2-integral rational \(\lambda_i\) yielding actual integer tips. It also allows nested applications of groups of \(k\) independent words: if the new group multiplies the outputs at child values \(z_i\), it gives \(A\prod_i(1+(z_i-b_i)Y_i/d_i)\). When all \(d_i\) are odd, arbitrary already constructed child polynomials can occur. All fixed ordinary fork operations preserve the polynomial class. Realizations using all types on that source have bounded words as usual.

**Proof.** Set \(m=\prod_i d_i M_i\) and let \(P(x)=\prod_i(1+xY_i)\). Its value at \(s_j\) is \(B_j/A\); its leading coefficient is \(m/A\). Interpolation at the \(k\) fixed points expresses every coefficient as a fixed rational linear combination of \(B_j/A\) and \(m/A\). Write \(P(x)=\sum_{h=0}^k u_h x^h\). The norm
\[
 {\cal N}=\prod_{\pi\in S_k}\big[C F(A,Y_{\pi(1)},\ldots,Y_{\pi(k)})-1-Z\big]
\]
is symmetric in all \(Y_i\), hence a fixed polynomial in \(A,u_1,\ldots,u_k,Z\) over the rationals. Exactness gives \({\cal N}=0\) at \(Z=5^e\). Substitute interpolation, clear powers of \(A\) and the packet representation denominators, and expand into a bounded number of units of a fixed finite-rank group. All explicit powers of \(m\) are nonnegative. In a sequence with \(e\to\infty\), take \(v_5(m)\) bounded or tending to infinity. The minimal vanishing-block argument in [PRODUCT_TAGS.md](PRODUCT_TAGS.md) now forces the same norm to vanish with \(Z=0\) and \(m'=m\) or 0, respectively. The actual packet inputs \(B_j\) are retained. The clearing denominators remain nonzero.

The specialized interpolation polynomial \(P'\) has the original values at all sample points. If \(m'=m\) it remains \(P\); otherwise it equals
\[
                  P(x)-\frac{m}{A}\prod_{j=0}^{k-1}(x-s_j).
\]
Its constant term is 1 since \(s_0=0\). Write \(v_2(0)=+\infty\). Initially \(v_2(u_h)\ge h\) because all \(Y_i\) are even 2-adic integers, and \(v_2(m/A)\ge k\). The same divisibilities hold after the displayed subtraction: the vanishing polynomial of the integer sampling points has integer coefficients. Therefore \(P'(x)=\prod_i(1+xY_i')\) with all \(Y_i'\) 2-adically integral and even, allowing zeros. Indeed the monic polynomial with these signed elementary coefficients, after substitution \(z=2w\) and division by \(2^k\), is still monic and integral over \(\mathbb Z_{(2)}\). Every value \(F(A,Y'_{\pi(1)},\ldots,Y'_{\pi(k)})\) is 2-integral. Its product with \(C\) cannot equal 1. This contradicts the vanishing norm, even when some \(Y_i'\) coincide or equal zero.

Only \(k\) grouped samples are required for \(k^2\) evaluated words because the common missing coefficient is one smooth monomial. The independent tips may vary between types through their own displacements. This does not imply existence of a common sample pattern in a general H2 forest. [Exact interpolation tests](verify_interpolated_packets.py).

