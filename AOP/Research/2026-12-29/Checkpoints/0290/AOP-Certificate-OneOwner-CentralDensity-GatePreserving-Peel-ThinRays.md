# One-owner central-density perfect mixed states: gate-preserving peel to finite thin affine families

This is an exact reduction, not a proof of the remaining thin-family owner rank. It strengthens the earlier finite reduction by preserving the necessary own tangent gates instead of allowing a known-defective residual seed.

Let W be a physical core of ambient dimension M, C=w−1≥1. Use one genuine own point, inclusive B/A derivative counts P,Q, and exact perfect state
   M n m=P m+Q n+C.
Assume the central density gates
   2≤P/n≤M−2,  2≤Q/m≤M−2,
and the necessary owner gates H_B=(M−1)n−P≥C, H_A=(M−1)m−Q≥C. If this range is empty there is no such state. The earlier zero-owner peel and actual projected directional-only full ranks apply (the lesser density of a removed block lies in [1,M/2], in fact in the central range when these inequalities hold).

## 1. Small width reduction without losing gates

If n=m, exact congruence gives n|C, so both bounded. Suppose n>m and m≤3C. Put q=m/gcd(Q,m)≤m, n1=n−q, u=M−Q/m. If n1≥C, make the exact zero-owner A peel of width q. Since original P/n=u−C/(mn)≥2, we have u>2; the integer numerator of u−2 over m is positive, so u−2≥1/m. Hence
   P'=u n1−C/m≥2 n1
when n1≥C. The upper central density P'/n1≤M−2 holds since u≤M−2. The other density is unchanged. Moreover
   H_B'=(Q/m−1)n1+C/m≥n1≥C,
and H_A unchanged. All genuine owner, density, and positive-count gates are preserved. If n1<C, stop: n<C+q≤C+m≤4C, and m≤3C. Thus every small-width branch reduces to both dimensions at most 4C, or to a previously proved axis-one/width-two terminal if applicable. Symmetric for m>n.

## 2. Large width reduction and exact residual thin families

Suppose n>m>3C. For the same q and n1, the density preservation is even automatic: P'≥u n1−C/m>2n1−1, hence integer P'≥2n1. H_B'=(Q/m−1)n1+C/m>n1, so if n1≥C−1 then H_B'≥C. Thus that peel is valid in this case. The exact perfect congruence gives gcd(Q,m)|C. If gcd(Q,m)≥2, then q≤m/2, so n1>m/2≥C−1, and the peel is valid.

A failed first peel therefore requires gcd(Q,m)=1 and n1=δ=n−m≤C−2. If gcd(P,n)≥2, use the symmetric B peel instead, of width n/gcd(P,n)≤n/2<m. The resulting m1≥(m−δ)/2≥C−1. Since P/n≥2, the identical symmetric formulas preserve both central densities and the H_A gate, with H_B unchanged. Thus this alternate peel is valid.

The only unhandled large case has both gcd(Q,m)=gcd(P,n)=1, positive integer δ=n−m≤C−2, with the attempted residual H_B'<C. In this case the exact integer h=(Q δ+C)/m exists from the original perfect congruence, and
   Q=(h m−C)/δ,
   P=((Mδ−h)n+C)/δ.
Also H_B'=h−δ. The central lower density Q/m≥2 and C>0 force h≥2δ+1, while H_B'<C forces h≤C+δ−1. The opposite density bound P/n≥2 gives h≤(M−2)δ+C/n, so for n>C the integer h≤(M−2)δ. Hence the remaining possible affine families have a finite list of exact integer parameters
   1≤δ≤C−2,
   2δ+1≤h≤min(C+δ−1,(M−2)δ).
They also retain all the original density, owner, integrality, and gcd constraints. The transpose is symmetric. This is only a necessary description of the residual, not an assertion every listed family occurs.

## 3. Consequence and precise unresolved diagonal bridge

Apply the valid genuine zero-owner peels repeatedly. They decrease n+m while preserving every stated central density and own tangent gate. The process stops either at bounded dimensions n,m≤4C, or in one of the displayed finite thin affine families. In particular no large thin state with failed H gate is silently replaced by a defective finite arithmetic seed. The earlier common-open proof applies to every valid split.

Within a thin family one can formally decrease both A and B dimensions by δ, P by Mδ−h and Q by h, preserving the affine perfect arithmetic. If the smaller own state were full, the larger grid extension has a perfect new δ×δ corner of directional-only fibers, and two off-diagonal directional-only strips: old-A×new-B has excess C, new-A×old-B has deficit C (from P'δ+ h n' = Mδ n'+C and (Mδ−h)m'+Q'δ = Mδ m'−C). Each pure directional-only rank is provided by the projected theorem in its exact density gate. This does not prove the whole parent: the strips have opposing signs and differ in both physical axes. A true simultaneous second-order transfer of the constant C-dimensional kernel to the C-dimensional coker through the already full corner and own block would be needed. The two possible Schur-complement paths could cancel; no nonzero repair is asserted. This arithmetic is recorded only as an exact remaining target.

The theorem does not establish the bounded finite owner seed ranks in general, nor the thin-family repair, nor the existence of a gate-qualified divisor choice for every pure perfect global format. Noncentral densities and nonperfect ranks are separate. No Lean verification or priority claim.
