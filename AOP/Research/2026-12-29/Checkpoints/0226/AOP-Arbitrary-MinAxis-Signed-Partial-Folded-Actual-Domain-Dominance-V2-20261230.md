# Partial FOLDED tangent domains: decouple actual pivot rows from the tested full tangents

New mathematical geometry theorem for independent audit. It extends, rather than silently weakens, the physical dominance proof of FOLDED_CROSSES §§1–4 (Git blob ddf7dd0bc0b206ca2cd3a5d507b225d5e8c0bcba at bc1d81d8fc7d682cf829aa767a37f898dbeffad2) and its already accepted signed-floor adaptation. All stored radials and every recorded cross are literal Segre products. No Lean and no claim of unrestricted AOP.

Let \(a\le b<c\) be vector dimensions in strict balance, \(L=a+b-2,\ c>L,\ r=\lfloor abc/(L+c)\rfloor\), \(E=ab-r,\ Q=E/L>1,\ h=\lceil E/b\rceil\). Assume the original genuine support prerequisites \(r>E,\ r-1\ge c,\ r-1\le(a-1)(b-1)\). Choose an integer \(q\ge1\), the number of selected true **full tangent domains**. Put
\[
 p=\max(q,h+1),\qquad n=(p-1)b-E .
\]
Suppose \(p\le a,\ b\ge q(h+1)\), and
\[
       (a-p)\left\lfloor\frac{b-q(h+1)}{h}\right\rfloor\ge n . \tag{P}
\]
Set \(D=c-L,\ U=L/D,\ W_* = a+\max(q,h)-3\). Define as in the prior signed scalar proof
\[
 C_0=Q+\frac{Q(1+U)}{Q-1},\qquad
 C_1=Q(1+U)+\frac{Q}{Q-1},\qquad
 C_s=\begin{cases}
 C_0& Q\le2\text{ or }Q\ge2+U,\\
 \max(C_0,C_1)&2<Q<2+U .
 \end{cases}
\]
If \(b>2q-2,\ c>W_*\) and
\[
 q>C_s,\qquad
 q> \frac{b-q+1}{b-2q+2}
             \left(C_0+\frac{(Q-1)W_*}{c-W_*}\right)=:C_* , \tag{S}
\]
then the genuine \(r\)-tangent rank is \(r(L+c)\). When \(q\ge h+1\), this is the original signed physical criterion. When \(q<h+1\), the private row budget in (P) is \(q(h+1)\), rather than the old \((h+1)^2\).

## 1. The actual physical recorded map
Normalize the first p selected pair products to \(e_i\otimes y_i\) with both lists independent, possible generically. The first q labeled tangent domains form the recorded domain \(\mathcal D_q\) after quotienting its q diagonals. Its coordinate cells are those in the first q rows or first q columns; it does not contain any unrecorded diagonal \(e_i\otimes y_i\) for \(i>q\). Each selected domain has dimension \(L\) and each cross \((i,j)\) among these q indices is still shared exactly as in the old proof. The remaining \(p-q\) marks used for folding are **actual additional marked radials among the same \(r\) marks**, not additional tangents or substitute normal directions.

Run the original FOLDED_CROSSES §2 **row construction** with p pivot rows, but request private cells \(C_{jl}\) only for \(j>p,\ l\le q\). Precisely let \(F=(F_1,\ldots,F_p)\) be row maps \(F_i:Y\to V\) into an \(E\)-space, with \(F_i y_i=0\). The original normalization killing the diagonal copy \((\sum_{i=1}^p e_i)\otimes Y_0\), for a complement of the p-dimensional selected second space, works word for word: the kernel modulo the p diagonals has dimension \(pb-p-E=b-p+n\), so a general \((b-p)\)-plane therein projects isomorphically to the \(Y_0\) quotient on each row. The reparametrizations fix **all p** selected second vectors. In the recorded \(\mathcal D_q\) they preserve the q tangent domains and every shared cross cell. On rows \(q<i\le p\), the only recorded cells are the values at \(y_l,\ l\le q\), which the reparametrizations leave unchanged. Thus normalizing unrecorded pivot rows does not lose any of the permitted q-domain tests.

The complement \(W\) to this normalized b-plane is the sum-zero subspace of \(Y^p\). Its map to \(V\) has first \(h-1\) difference blocks jointly injective (since \(E>(h-1)b\)); its remaining folded kernel is spanned by the same rank-one block products in quotient dimension \(d=E-(h-1)b\in[1,b]\), by the literal original §1 kernel lemma. Choose its n basis vectors \(v\) with \(h\) independent domain-slot parameters \(w_1,\ldots,w_{h-1},u\) and remaining coefficient slots folded into \(\lambda_j u\) exactly as there. Put their \(h\) slots per relation on the \(a-p\) private rows, at most \(\lfloor (b-q(h+1))/h\rfloor\) relations per row. The prescribed private row values on those slots and the resulting \(w_p\)-slot relation produce exactly the original h private radial products plus one extra product, whose elimination makes the folded relation \(v\) on the first p rows.

For a prescribed cross \(C_{jl}\), \(j>p,l\le q\), write \(y_l=u_{l0}+\sum_{i=1}^h u_{li}\). Choose private row map \(G_j\) to coincide with \(F_i\) on \(u_{li}\), \(i=1,\ldots,h\), and with \(F_p\) on \(u_{l0}\). Thus
\[
         G_jy_l=F_py_l+\sum_{i=1}^h(F_i-F_p)u_{li}=C_{jl}.
\]
The difference blocks jointly surject onto \(V\), so this actual prescription is dominant, and it uses \(q(h+1)\) slots, not \(p(h+1)\). For all columns \(l>q\) of a private row the map is **not prescribed**; these cells are not in \(\mathcal D_q\). For rows \(q<j\le p\), their recorded \(l\le q\) cells are already \(F_jy_l\).

The open-independence proof from original §2.3 is valid for these reduced lists. Parameterize the n folded relation vectors freely as \(w_i,u,\lambda_j\) subject to the stated sum and independent span, attach the isomorphism of \(W\) modulo that span onto \(V\), and extend by zero on the normalized b-plane. On its free parameter base, each row's folded slots are independent jointly with the selected p second vectors on a nonempty open (there is room even for p since \(q(h+1)\ge p\)). Now drop the unrecorded \(p-q\) selected \(y_l\)'s from the private-row **independence list** (not from the physical selected radials). Append \(q h\) freely chosen \(u_{li}\)'s on each private row to the retained list of folded slots and the \(q\) recorded \(y_l\)'s. Their total is at most \(b\) by (P); replacing its q selected \(y_l\)'s by \(u_{l0}\)'s is invertible elementary column manipulation in the slot test. The dominance in \(C\) and F before these open restrictions persists on their nonempty intersection, since the combined frame bundle is irreducible. Complete each slot list to a basis by row-zero values, exactly as before. The b normalized radial products, \(b(a-p)\) private slot products and n extra folded products are independent, by projecting to private rows and then comparing the independent folded residual basis. There are precisely \(b+b(a-p)+n=ab-E=r\) such genuine radials.

Finally before normalization a general F killing the p selected diagonals, together with the prescribed \(C_{jl}\) for \(j>p,l\le q\), restricts to a **general linear map on \(\mathcal D_q\)**: for \(q<j\le p\) the recorded \(F_j y_l,l\le q\) are unrelated to its one killed \(F_j y_j\), and the diagonal restrictions of the first q rows are exactly the q recorded removals. The above row reparametrizations preserving all recorded \(\mathcal D_i\)'s give the same dominance after normalization. The quotient charts on genuine independent radials are regular exactly as in the old proof, and the additional p−q selected marks may be fixed as part of a generic original tuple, since all p first/second lists are independent there. Thus invariant necessary incidence conditions on the q genuine domain records must hold for a general linear map on \(\mathcal D_q\). It is not valid to assume the p−q unrecorded full tangent domains are also general, and we make no such claim.

## 2. The true signed scalar consequence
Use the already verified original signed contact notation \(S,H,Z,p_Z,g,m,u=m+j=L-w,\nu,\sigma=-\Delta\) on the genuine conormal incidence. In particular \(\nu+\sigma\ge1\), and
\[
 (c-w)H\le(r-w)m-\nu-\sigma,\qquad (c-w)g\ge(Q-1)Dw .
\]
These are the old actual contact estimates, with signed term \(\nu+\sigma(1-m/L)\ge1\) in the first simplification. The actual linear maps on the q recorded domains preserve their mandatory crosses, so the original incidence count §3 with q in place of the tested domain count yields
\[
 \begin{cases}
 q u g\le Hp_Z,&u\le b-q,\\
 q(u-q+1)g\le Hp_Z,&u>b-q.
 \end{cases}
\]
In the first line genuine domain independence is proved as before using second velocities modulo their own marks and the other \(q-1\) independent second marks in the quotient by \(\pi_2B_i\); symmetry on the actual selected marks gives it. In the second line exactly \(q(q-1)\) genuine cross cells were counted once instead of twice. These counts are applied only after the actual dominance proof just given.

Keep the original convex contact bound for \(X=c-w\):
\[
 \frac{Hp_Z}{mg}\le B(X)=(1+(Q-1)c/X)(1+X/((Q-1)D)),\qquad
 B(X)-C_0=w\left((Q-1)/X-1/((Q-1)D)\right).
\]
If \(u>b-q\), then \(w\le a+q-3\le W_*\); using \(m\le u\) and \(u\ge b-q+1\), the second incidence estimate gives \(q\le C_*\).

For \(u\le b-q\) the first incidence gives \(q\le B(X)\). At \(Q\le2\), or \(2<Q<2+U\), the original convex endpoint argument already gives \(q\le C_s\). At \(Q\ge2+U\), the old **exact** short-set contact flag is invoked only if its actual \(m\)-bound holds: \(m\le B_2-K+2\) where \(B_2=b-1,\ K=\lceil E/B_2\rceil\). Then the same signed zero-loss exact contact telescope yields
\[
 H/m\le Q+w/D,\qquad p_Z/w\ge Q-U+w/D .
\]
The original convex bound using this actual pair of estimates yields \(q\le C_0\). This does not require \(K\le q\). If this m-bound fails, \(K\le h+1\) because \(E\le hb\), \(h\le b-1\) (indeed \(b\ge q(h+1)\)). Hence \(m\ge b-K+2\) and \(w\le L-m\le a+K-4\le a+h-3\le W_*\). Again \(q\le B(X)\le C_0+(Q-1)W_* /(c-W_*)\le C_*\). This exhausts the genuine normal cases and contradicts (S). The true floor follows, preserving every original row. There is no use of an assumed ceiling theorem at the different rank or of independent generic replacement tangent planes.
