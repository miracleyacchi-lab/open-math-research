# Fractional pure-arm interpolation and growing aspect ratios

This addendum uses the notation and the two tests (1)–(3) of CONTACT_PLANES.md. Put \(A_0=a-1,\ B_0=b-1\). Write \(X=b/a\) (not an auxiliary minimum matrix rank).

**Paper theorem.** For strict rectangular H3 the same full tangent and integer conclusion holds whenever
\[
              a\ge1000 X^2,\qquad c\ge100 X^2 a .                 \tag{B}
\]
This allows unbounded \(b/a\). There are no restrictions on the Gale ranks, or any lower bound on \(E/L\) beyond the original strict range. Together with (A) in CONTACT_PLANES.md, these are sufficient conditions, not unrestricted H3. We may assume \(X\ge1.1\), since otherwise (A) suffices.

## Fractional pure-arm interpolation

Let \(1\le e\le t\le a\), \(t\le r\), \(t B_0\le e E\). In \(W^*\otimes\mathbb C^e\), the pure second-factor arms at \(t\) selected labels, tensored respectively with general auxiliary vectors \(z'_i\in\mathbb C^e\), are in direct sum and each has dimension \(B_0\). The auxiliary vectors are only used in this lemma; they need not agree with the original third factors. Thus if \(M_y\) is the dimension of the pure second-factor part of \(J_i\), then
\[
                            e H\ge t M_y.                           \tag{4}
\]
Indeed all these smaller arms lie in \(S\otimes\mathbb C^e\). The direct-sum assertion is open on the configuration of pairs and auxiliary vectors, hence applies to generic pairs with suitable auxiliary vectors, independently of the contact data.

Here is an explicit specialization proving directness before taking the radial quotient. Assign \(x_i\) the first \(t\) coordinate vectors, all selected \(y_i=f_b\), and choose full-spark \(z'_i\), the first \(e\) a basis. The selected radial arms \(R_i\otimes\mathbb C^e\) fill their cells in column \(b\); the selected pure second-factor arms in the other columns occupy one line \(\langle z'_i\rangle\) per cell in row \(i\). These are independent. We will add up to
\[
                N-t-\lceil t B_0/e\rceil
\]
exterior radial arms in direct sum with them. This is enough since \(r-t\) does not exceed this bound; using fewer just means keeping a subset.

First use all \((a-t)b\) cells outside the first \(t\) rows. Put \(k_0=\lceil t/e\rceil,\ u=k_0e-t\), so \(0\le u<e\). In each of the \(B_0\) active columns separately, map the row space \(\mathbb C^t\) onto \(k_0\) coordinate lines by assigning rows to groups: \(k_0-1\) groups of size \(e\) and a final group of size \(e-u\). Quotient by the kernel by using \(t-k_0\) exterior pairs per column, namely a basis of this kernel times the column vector. The existing selected lines remain independent after quotient because each group has independent auxiliary labels. In each column the sole remaining quotient is the final group's \(\mathbb C^e\) modulo the span of its \(e-u\) labels.

Choose that final group from the first \(e\) rows. Its missing \(u\) basis coordinates may be arbitrary, independently in every column. List these missing sets by taking \(u\) successive entries in the cyclic list \(1,\ldots,e,1,\ldots\), continuing across columns. Each coordinate is thus missing in at least \(D_0=\lfloor B_0 u/e\rfloor\) columns. Add \(D_0\) exterior pairs with a common first vector whose first \(t\) entries are all one, and second vectors in the \(B_0\) columns forming a matrix of size \(B_0\times D_0\) with every \(D_0\) rows independent (for instance a Vandermonde matrix). On each missing auxiliary coordinate the resulting map from the \(D_0\) coefficients is this matrix restricted to the columns where that coordinate is missing, times the nonzero scalar \(e-u\). Hence the new radial arms are independent in the quotient. The count is
\[
     (a-t)b+(t-k_0)B_0+\lfloor B_0u/e\rfloor=N-t-\lceil tB_0/e\rceil .
\]
This includes the case \(u=0\), where the last step is empty. No general-position assumption on abstract quotient subspaces has been used.

## A lower bound on the nonvertical movement

Let \(v=E/B_0\), so \(1\le v<a\) by \(c>L,\ E\ge L\). Set \(e=\lfloor a/v\rfloor,\ t=\lfloor ev\rfloor\). Then \(e\le t\le a\) and \(t/e\ge(1-2/a)v\), since \(\lfloor a/v\rfloor\ge a/(2v)\). By (4),
\[
                   H\ge (1-2/a) E M_y/B_0.                       \tag{5}
\]
As before \(d=0\) is immediate; suppose there is a defect with \(d\ge1\). Throughout (B),
\[
 \begin{aligned}
  &N=Xa^2,\qquad 1.998a\le L\le2Xa,\qquad r>.979N,\\
  &H\le(1+.022/X)Em/L,\qquad
    \Delta\le a m/(100X).
 \end{aligned}
\]
Indeed \(L/c\le.02/X,\ \sigma/c<1.021,\ E\ge1.998a\), so
\((1+\sigma/(cE))/(1-L/c)\le1+.022/X\) by \(a\ge1000X^2\). Moreover
\((1+.022/X)/(1-2/a)\le1+.025/X\). Since \(A_0/L\ge.4995/X\), (5) implies
\(M_y\le(1-.474/X)m\).
The full Hessian kernel inside \(B_i\) has dimension \(m-\delta\), lies in \(J_i\), and has first projection of dimension at most
\[
            a-1-k\le\Delta/(b-a)\le m/(100X(X-1))\le .1m/X.
\]
Consequently
\[
                         \delta\ge .37m/X.                         \tag{6}
\]

## Exclusion

The auxiliary submersion numerical test for \(t\le a,\ e\le .75a\) remains valid verbatim from CONTACT_PLANES.md because \(N\ge a^2,\ r>.979N,\ a\ge1000\).

If \(E\ge2L\), first \(m<.12a\). Indeed otherwise \(\delta>.04a/X\); since \(a\ge1000X^2\),
\(\delta^7/5040>N\) (the ratio is at least \(.04^7\,1000^5 X^2/5040>1\)). Taking \(z=7\) in (2) yields
\[
      .37rm/(8X)\le LH\le Lrm/(c-L)\le 2rm/(98X),
\]
impossible. Hence \(H<.062E\). In (3) take the full \(J_i\), \(t=\lceil(H+.5a)/m\rceil\). We have \(r/(c-L)\le a/(98X)\), so \(t<.512a<a-m\), and \(.5a\le e<.62a\). Then
\[
        .5a(.438E)\le e(E-H-L+m)\le HL<1.022E(.12a),
\]
again impossible.

If \(E<2L\), then \(p<c,\ H=E-p,\ H<2.044m,\ \Delta<1.002m\). If \(\delta\ge5\), use \(z=\lceil(120n)^{1/5}\rceil\) in (2); then \(z+1\le2.75X^{1/5}a^{2/5}\) since \(n\le Xa^2\) and \(a\ge1000\). Thus
\[
 \delta\le \frac{(z+1)LH}{n}
 <\frac{2.75\cdot2\cdot2.044}{.979}\,X^{1/5}a^{-3/5}m
 <.19m/X,
\]
contrary to (6). Hence \(\delta\le4,\ m\le4X/.37<11X,\ H<23X\).

For \(m\ge7\), \(m-\delta-\sqrt{1.002m}>0\), so there is a pure second-factor line per mark. Take \(t=H+\lceil.6a\rceil<a\), \(M=1,\ v=b-1\) in (3); here \(v\) denotes the ambient dimension of that test. Since \(H<23X\le.023a\),
\[
          .6a(.977a)<e(E-H-b+2)\le H(b-2)<23X^2 a\le .023a^2 ,
\]
a contradiction. Thus \(m\le6,\ H\le12\).
As in CONTACT_PLANES.md take the true left rank \(1\le q\le H\) and \(t=\lfloor .7a\rfloor\) in the dual line test. Then \(d\le12(1+2X/.687)<48X\), so \(h/r<50X/E,\ c-w>.96r\) and
\[
                 0\le H-m< hm/(c-w)<300X/(.96E)<1 .
\]
For the last estimates use \(E\ge L\ge (1+X-.002)a,\ a\ge1000X^2,\ L/r<2/(.979a)\); in particular \(50X/E\le .05/[X(1+X-.002)]<.026\).
The same common-tangent contradiction and integer interpolation as in CONTACT_PLANES.md finish the proof. All arithmetic checks here are uniform over (B); no finite-sample-to-general inference is involved.
