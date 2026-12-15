# Uniform radial subspace design and pure long-lift gate

**M; direct geometry, no tangent construction.** Joint ledgers at 464a8ea, later observed 725b58d. Companion [G57 Graph](https://github.com/miracleyacchi-lab/open-math-research/blob/8aba1fedbbf73b6722492ae9943f1b2cb102e655/Friedland/Workstreams/RECT-H3/2026-12-15/uniform-direct-bands-and-gale-kernel-graphs/FULL_RANK_GRAPH.md); the present radial bound itself is independent of it. Use ordinary genericity in characteristic zero. Application to pure selected directions uses the equivariant regular common-plane selection and rank-open setup of published OMITTED_IDENTITY.md.

## 1. Radial design at any generic r≤(a−1)b

Let \(A,B\) have dimensions \(a,b\), and \(\mathcal R=\langle x_i\otimes y_i\rangle_{i=1}^r\) for independent generic marked radials. Fix \(q\ge1\), \(e=q+1\), and \(C_0=\lfloor(ae)^2/4\rfloor\), the maximum dimension of any Grassmannian in \(A\otimes\mathbb C^e\). If \(r\le(a-1)b\) and
\[
                      b>C_0(1+e)+q+e(a-1)q,                     \tag{RS}
\]
then **every** \(q\)-plane \(Q\subset B\) satisfies \(\dim(\mathcal R\cap(A\otimes Q))\le q\).

Suppose an e-plane in that intersection is expressed in the independent radial basis, with rank-e coefficient rows, and columns \(u_i\in U=\mathbb C^e\). Set \(P_0=\langle x_i\otimes u_i\rangle\subset A\otimes U\), \(p=\dim P_0\). For generic x, define the linear fiber \(U_x=\{u:x\otimes u\in P_0\}\) of dimension \(m\). Its dimension is higher only on a proper algebraic subset (rank drop of a linear evaluation matrix defining the quotient by \(P_0\)). Since all \(P_0\)'s vary in ≤\(C_0\) parameters, for generic \(r\)-tuple of first vectors at most \(C_0\) labels can be exceptional for any chosen \(P_0\): the incidence of \(C_0+1\) specified first labels in the proper rank-drop subset has too small a dimension. Stratify by the finite possibilities \(p,m\) before this count. Thus fixing the generic first tuple, the parameter cost of \(P_0\) and all its coefficient choices is at most \(C_0(1+e)+mr\).

Let \(U_0\) be the span of all generic fibers (same span after restricting x to any dense open of the minimal-fiber locus, because the family there is an integral vector bundle), and let \(P_{\rm gen}\) be the span of the corresponding rank-one tensors; write \(e_0=\dim U_0\). Choose a basis \(x^1,\ldots,x^a\) of generic first vectors. Their fiber blocks \(x^j\otimes U_{x^j}\subset P_{\rm gen}\) are in direct sum. In each coordinate projection \(A\otimes U\to U\) of this basis, the image of \(P_{\rm gen}\) contains all fibers over the dense open where that coordinate of x is nonzero, hence contains \(U_0\). The kernel of that same projection on \(P_{\rm gen}\) contains the other a−1 basis blocks. Thus \(\dim P_{\rm gen}\ge(a-1)m+e_0\). Further, the actual u_i span all U, so those modulo \(U_0\) span dimension e−e0. Pick independent projected u_i from them: their products with nonzero x_i are independent in \(A\otimes(U/U_0)\). Hence
\[
                           p\ge(a-1)m+e.                         \tag{1}
\]
This does not assume nonzero u_i at all labels.

Let \(\mathcal T\subset\mathbb C^r\) be the row space of the matrix with columns \(x_i\otimes u_i\), dimension p. The second-label matrix \(Y:\mathbb C^r\to B\), with columns \(y_i\), maps \(\mathcal T\) into the same \(Q\): this states exactly that all e chosen coefficient rows yield matrices supported in \(A\otimes Q\). For fixed first factors and coefficients, this imposes rank ≤q on a free \(b\times p\) matrix (the restriction to \(\mathcal T\)), of codimension \((b-q)(p-q)\), with no parameter charge for Q. Thus generic second factors require
\[
0\le C_0(1+e)+mr-(b-q)(p-q)
 \le C_0(1+e)+q-b+m[r-(a-1)(b-q)],
\]
using e=q+1 and (1). Since \(m\le e\), (RS) makes the right side negative. This proves the design. Homogeneous rescalings of raw generic first/second vectors only rescale the radial-basis coefficients, so affine matrix count proves the projective generic statement too.

## 2. Extra vector under (RS) for E-b large (optional)

At \(e=q\) the same calculation gives
\[
 0\le C_0(1+q) + m\big(r-(a-1)(b-q)\big).
\]
If \(E-b=(a-1)b-r>(a-1)q+C_0(1+q)\), then any q independent radial vectors supported in Q have generic coefficient-fiber dimension m=0. In an equivariant irreducible family where some labels are designated selected (size t), at most C0 outside labels can have a nonzero coefficient if m=0 (any such x is exceptional). If \(r-t>C_0\), generic outside equivariance then forces *none*, since a nonzero coefficient at any outside label would hold at all. This optional equality refinement can strengthen the pure-lift boundary below; the two explicit rays use the strict version only.

## 3. Pure-second long lifts in a small common cut

In the actual OMITTED_IDENTITY setting, assume \(S_i=S\cap U_i\) consists of pure second directions, and choose a generic common cut \(V\subset S\) with \(M\)-dimensional intersections at every label, e.g. \(\dim V=H_S-M_0+M\) as in that proof. Choose t labels; at each i let \(L_i\) be the joint ambient span of its radial and the \(M\) lifts of \(V\cap S_i\) at i. Then \(L_i\subset x_i\otimes B\), \(\dim L_i=M+1\), and its quotient in \(W^*\) lies in the **common V**. Suppose \(b\) satisfies (RS) for each \(q\le t(M+1)\), and \(r-t>\max(t(M+1),\lfloor(a\,t(M+1))^2/4\rfloor)\). If
\[
                             \dim V<a-1,                          \tag{PL}
\]
then all selected lifts are independent modulo selected radials.

Indeed, otherwise the generic t-subset sum \(L=\sum_{i\in I}L_i\) has dimension \(<t(M+1)\). By subset symmetry and submodularity, the generic dimension increment for any further outside \(L_j\) is then <\(M+1\). Thus it meets \(L\) nontrivially and in a pure product vector with first line \(x_j\). No outside radial belongs to \(L\): if one did, equivariance fixing the selected labels would put all \(r-t\) independent outside radials in this small span. Let \(Q\) be the second support of \(L\); its dimension \(q\le t(M+1)\). The first projection of the projective rank-one locus of \(L\subset A\otimes Q\) must be dominant. If not, identify \(Q\) with \(\mathbb C^q\) by any basis; possible spaces \(L\) in this fixed ambient have parameter dimension ≤\(\lfloor(aq)^2/4\rfloor\), and the nondominant image in first space depends only on this transported subspace, not the embedding of Q into B. It cannot contain \(r-t\) generic outside first labels by the proper-image incidence bound. This is why no \(bq\)-sized parameter charge arises here.

At generic x let \(M_1=\dim\{y:x\otimes y\in L\}\ge1\). Let \(Q_1\) be the span of generic fibers, and \(L_{\rm gen}\) the span of their rank-one products. The same independent-first-basis argument as in (1) shows \(\dim L_{\rm gen}\ge(a-1)M_1+\dim Q_1\). The whole L is generated by rank-one vectors, so its projection to \(A\otimes(Q/Q_1)\) has dimension at least \(q-\dim Q_1\): choose a rank-one basis of that projected span, and count its second support. Consequently \(\dim L\ge q+(a-1)M_1\). By (RS), radial overlap in L is at most q. Its quotient in \(W^*\) is contained in the **common cut V**, so \(\dim V\ge(a-1)M_1\ge a-1\), contradicting (PL). Selecting t planes was arbitrary in the irreducible symmetric family, so the relation-lifting application is generic as required.

Optional equality case: if \(\dim V=a-1\), failure forces \(M_1=1\) and \(\dim(L\cap\mathcal R)=q\). If also \(E-b>(a-1)q+C_0(1+q)\) using the e=q constant in §2, then all these q overlap vectors use only selected radials since \(r-t>C_0\), so \(q\le t\). But selected \(y_i\) are t independent, hence \(q=t\) would force every nonradial lifted second direction at i into the span of the selected y's; by equivariance for all t-subsets containing i, its direction would belong to the intersection of their y-spans, the own line for \(t<b\). Contradiction. Not needed below.

## 4. Full thin-contact exclusion on the two graph-cutoff rays

Retain every dimension and arithmetic comparison in §2 of [G57 Graph](https://github.com/miracleyacchi-lab/open-math-research/blob/8aba1fedbbf73b6722492ae9943f1b2cb102e655/Friedland/Workstreams/RECT-H3/2026-12-15/uniform-direct-bands-and-gale-kernel-graphs/FULL_RANK_GRAPH.md). If the first projection of \(B_i\) is nonzero, use its original long-lift criterion. If it is zero, then all \(B_i\) are pure second (and \(j=0\)). For the selected common plane in that application \(M=1,\ \dim V=H-\dim B_i+1\le u+1\). On the five-axis ray this is ≤3<a−1; on the six-axis ray it is ≤4<a−1. Apply (PL) to remove the pure branch too. At a5,t=11 the worst q≤22 gives e≤23 and the RHS of (RS) <82,000. At a6,t=16 worst q≤32,e≤33, RHS <339,000. The outside count assumption is also immediate at b≥10^6. Thus at the original thresholds b≥10^6, the first projection hypothesis can be removed completely: on a5,c=13b/5 no noncontained p<c candidate with m≤4; on a6,c=69b/20 none with m≤8. This is still a thin-contact result on two exact unbounded rays, not full H3 there. Independent agent g_codes has an alternate pure-lift proof via virtual row rank and partial graph auxiliary cutoff.
