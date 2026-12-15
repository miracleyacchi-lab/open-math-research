# Sharper tail using a prior full critical span, and an exact plateau-onset criterion

Retain the notation of SHORT_THIRD_TAIL.md, and now use the archived theorem \(b_0\le3a\) to know full literal critical rank at the initial dimensions. Write \(S_0=a+b_0+c_0-2\), \(R_0=\lceil ab_0c_0/S_0\rceil\), \(D_0=ab_0c_0-q_0S_0\), and \(\sigma_0=R_0S_0-ab_0c_0\in[0,S_0-1]\). The no-seed theorem is independent of this optional improvement.

## Concavity from actual tangent spans

Let \(f(i)\) be the generic dimension of the sum of \(i\) genuine tangents in the initial format. One generic \(R_0\)-tuple simultaneously attains \(f(i)\) for every subset of every cardinality, by finite intersection of nonempty open conditions. For two subsets of size \(i\) whose intersection has size \(i-1\), submodularity of dimension gives \(2f(i)\ge f(i-1)+f(i+1)\). Thus
\[
 \tau_i=S_0-(f(i)-f(i-1))
\]
are nonnegative nondecreasing integers. They sum through \(R_0\) to \(\sigma_0\). Consequently \(q_0\le R_0\) gives
\[
\nu_0=ab_0c_0-f(q_0)
\le D_0+\lfloor q_0\sigma_0/R_0\rfloor\le D_0+\sigma_0 .
\]
If \(R_0-q_0\ge\sigma_0\), then in fact all \(\tau_i=0\) for \(i\le q_0\), since any positive \(\tau_i\) there would force \(\sigma_0\ge R_0-q_0+1\). A sufficient explicit inequality for this independence is \(aD\delta\ge4S_0^2\): indeed \(R_0-q_0=\lceil(aD\delta-JS_0)/(4S_0)\rceil\ge S_0-1\) when \(J\le4\).

Use any of the upper bounds on \(\nu_0\) in place of \(U\) in SHORT_THIRD_TAIL.md. In particular
\[
b\ge\left\lceil \frac{a(a-2)^2}{2}+7a+1\right\rceil
\]
is another uniform short-third bound, using the archived small-width theorem, because \(D_0\le a(a-2)^2/4-JS_0/4\), \(S_0\le4a\), \(\sigma_0\le S_0-1\), and hence \(D_0+\sigma_0\le a(a-2)^2/4+3a-1\). The displayed cutoff also implies the critical plateau inequality \(J(2b+D)\ge aD\delta\). The literal induction and the bounded grid argument are unchanged.

If \(J\in\{1,2\}\) and the independent initial condition above holds, then the whole final critical plateau is covered starting at its first width. The signed expected deficit decreases by \(J\) under the width lift, so a start with \(\nu_0=D_0\) and literal decay \(\min(J,\nu)\) yields equality with the positive part of the expected deficit at each step. At the first critical width that deficit is nonpositive. For unrestricted \(J\ge3\) the descent does not establish such equality.


## Finding a suitable independent start for every gap when \(a\ge20000\)

Together with MULTI_SHARED.md, this establishes the *whole final plateau* for \(J=1,2,3,4\) and every short gap and width parity at \(a\ge20000\), not just for gaps where \(b_0\) meets the earlier sufficient criterion. The archived \(b\le3a\) critical theorem is used.

For \(\delta\ge33\) the earlier criterion already holds at \(b_0\). Indeed \(D=2a-\delta-4\) and \(S_0\le4a-\delta-2\); the quadratic \(a\delta(2a-\delta-4)-4(4a-\delta-2)^2\) is concave in \(\delta\) and nonnegative at \(\delta=33,a-3\) for \(a\ge81\).

For \(1\le\delta\le32\), put \(P=aD\delta\), take \(n=\lceil11/\delta\rceil\), and let \(q\) vary over integers in the interval
\[
 n-\frac{15}{64}\le \frac{P}{(4q+J)^2}\le n-\frac18,\qquad 4q+J>0.
\]
Its real length is at least \(7\sqrt P/(512n^{3/2})>10\), by the mean-value theorem applied to \(x^{-1/2}\), \(n\le11\), and \(\sqrt P>1.4a\). Thus it contains at least ten consecutive integers. Let \(X(q)=P/(4q+J)\). For an integer \(S_{\rm rep}\) representing \(2b+D\bmod4\) in the desired width parity, set \(F(q)=(X(q)-S_{\rm rep})/4+nq\). On this interval \(1/8\le F'(q)\le15/64\). The consecutive samples traverse more than one unit, so one sample is equal to an integer or precedes an integer in the next step. Choose it and let \(S\) be the least integer congruent to \(S_{\rm rep}\bmod4\) with \(S\ge X(q)\); then \(0\le(S-X(q))/4\le15/64\).

The numerical estimates needed here follow directly from \(D/a\ge1.9982\) and \(539/64\le\delta(n-15/64)\le\delta(n-1/8)\le28\); they give \(4.1a<X(q)<7.5a\). The resulting width \(b_s=(S-D)/2\) is in \([a,3a]\), \(q\ge15\), and \(q\le P/(4X)<4a<S\). The budget \(r_0(b_s)+q\) has surplus
\[
 \sigma_s=\frac{(4q+J)(S-X(q))}{4}\le\frac{15(4q+J)}{64}\le q<S.
\]
Thus it is exactly the critical ceiling there, not an over-budget construction, and removing \(q\) labels leaves independent tangents by the preceding integer-concavity argument. This start precedes the final plateau since \(q>0\). With the multi-shared lift, all these \(J\le a-3\) give matching expected and actual corank up to truncation. In particular every width of the last plateau is full, including its first.


**Finite arithmetic extension of the start search, not a tangent-rank calculation.** The included certify_plateau_seed.cpp searches only \(B\in[a,3a]\) (each parity) for the inequality \(R_B-r_0(B)\ge\sigma_B\) at the least positive residue \(J\in\{1,2,3,4\}\). It omits \(\delta\ge33,\ a\ge81\), already proved analytically above, and records every unsuccessful case in the finite interval \(14\le a<20000\). The largest \(a\) among all 128 unsuccessful cases is 286. Therefore for every \(a\ge287\), all gaps and both parities, the **whole final critical plateau** follows from its first width using the archived \(b\le3a\) rank theorem and MULTI_SHARED.md. The arithmetic search does not classify smaller dimensions' ranks or show that any listed miss is a defect.
