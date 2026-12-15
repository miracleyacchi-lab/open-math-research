# Affine plain-receiver gate; all but a bounded box above the first Fourier center

**M.** Under strict rectangular H3 write \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ d=E-L,\ \sigma=rL-cE\). Let
\[
 d=b-1+\delta,\qquad 1\le\delta\le a-4,\qquad
 \alpha=a-1-\delta=2L-E,\quad v=\lfloor L/\alpha\rfloor,\quad s=L-\alpha v .
\]
The actual critical tangent span is full if
\[
                         v\ge\alpha,\qquad 2v+1\le b.                       \tag{1}
\]
The second condition is automatic for \(\alpha\ge4\), since \(L\le2b-2\). Thus the full upper interval \(b\le d\le L-3\) is covered under \(L\ge\alpha^2\) for \(\alpha\ge4\), and for \(\alpha=3\) when (1) holds.

Together with the two-class all-width theorem and archived LINEAR_50, this covers **all \(b\le d\le L-3\) for every \(a\ge1000\), and every \(b,c\)**. More precisely outside this union in that interval it is necessary that either
* \(\alpha=3,\ a<1000\), and either \(v<3\) or \(2v+1>b\); or
* \(4\le\alpha<120,\ a<720,\ L<\alpha^2\).
These are bounded sets of \((a,b,c)\). They are not claimed open against other repository routes. No claim is made about arbitrary lower intervals, unrestricted H3, or official acceptance.

## 1. Layout and two graph sources

Use the actual graph and layout in the above-quadratic plain-receiver proof, with the sole change that ordinary graph rows are split into two classes of sizes \(m=\lfloor g/2\rfloor,\ g-m\), using respectively
\[
 P_1=R+Q_2,\qquad P_2=R+2Q_2 .
\]
The mixed row uses \(P_1\); \(g=a-5,\ f=a+1-\alpha=\delta+2\). The eigenpairs and mixed fixing pair realizing this actual graph are given in §2 of the two-class all-width proof. The plain-receiver argument of §3 of the above-quadratic proof is unchanged, since at \(Q=0\) both sources equal \(R\). In particular, both \(K_p,K_q\) project onto all permitted vertical lines, are disjoint, and the quotient \(W/(K_p+K_q)\) has dimension \(\alpha\), with pure ordinary image of dimension \(H=\alpha-2\) for \(f\ge4\) and \(H=\alpha-3\) for \(f=3\).

Take \(T=2c-r\) lower blocks of \(n=2v-1\) labels, \(h=v-1\) rows, and \(J=c-vT\) plain two-label receivers. Then \(\alpha J=sT+\sigma\) as before, with \(T,J\ge0\). For any lower block and plain receiver, (1) guarantees room for disjoint coordinate marks. Distribute the \(n\) lower labels among \(f\) indicator groups so \(\min(n,f)\) are occupied and each holds at most \(v\). For \(f=3\) use the counts \(v-1,v-1,1\). Put receiver labels \(p,q\) in distinct groups 1,2 respectively. If \(f>n\), care is needed to ensure every group is nonempty: put \(p,q\) in two of the unoccupied groups if possible, or one of them in the unique unoccupied group if there is only one, relabeling groups as needed. The \(b-n-2\) remaining marks can fill the rest since \(b\ge f\). These choices do not change the receiver calculation. The powers \(w_i=t_i^v\) at lower labels use the \(n\)-th roots, hence are distinct. All other powers are freely chosen and distinct.

## 2. Lower candidates

As in the plain-receiver proof, the \(f\) polynomials \(R_j\) have degree \(<v\) and vanish at their own group nodes. The free \(S_j\)'s are scalars on the \(b-n\) outside columns, with \(S_j=0\) on each lower owned column. We have
\[
 P_{\ell,j}(z)=R_{G(j)}(z)+\ell z^{v-1}S_j,\qquad
 N_0=fv-n+b-n,\quad N_1=n+gh,\quad N_0-N_1=s .
\]
Here \(N_0\) is the candidate dimension and \(N_1\) counts the mixed pointwise tests and ordinary quotient tests.

An identically zero list forces every occupied group polynomial and corresponding scalars to vanish; on each unoccupied group it leaves at most one free coefficient. Its candidate space has dimension at most \((f-n)_+\). If both lists vanish the candidate is zero. If only one vanishes identically the other gives at least \(mh\) independent ordinary conditions by the dual code distance, because its common zero set has at most \(v-1\) labels. This excludes nonzero candidates generically: if \(f>n\), then \(f-n\le a-7\) since \(f\le a-2,n\ge5\), whereas \(mh\ge a-6\).

If neither list vanishes identically, the ordinary tests cost \(gh\) independent conditions and the mixed ones lose at most \(v-1\) from \(n\). A single common zero of either list at a node fixes all \(b-n\) free \(S_j\)'s once the group polynomials are given. It also forces the group polynomial of every occupied group to vanish there. The latter costs at least \(\min(n,f)-1\) independent conditions if every occupied group has strictly fewer than \(v\) owned nodes, as we may and do arrange: for \(f\ge3,\ v\ge3\), \(f(v-1)\ge2v-1\), and the specified \(f=3\) counts also satisfy this. The group containing that node is the only one whose vanishing there was predetermined. Therefore the net cost above \(N_1\) is at least
\[
 b-n+\min(n,f)-v\ \ge\ s+1 .
\]
Indeed if \(n\le f\), this is \(b-v\ge v+1>s\); otherwise it is \((\alpha-3)v+s+4-\alpha\ge s+1\). No nonzero candidate with a common zero survives generically. The remaining candidate incidence has projective overhead \(s-1\); the actual lower kernel has dimension exactly \(s\), and its ordinary scalar lists are independently free in the full \(v\)-dimensional code conditional on a fixed surviving candidate.

## 3. Rank strata without losing the entire span of \(R\)

The transfer to one receiver is the span of the \(n\) lower entries in the actual quotient \(W/(K_p+K_q)\). Modulo the pure ordinary image, the two missing vertical coordinates give the polynomials
\[
 S_p(-1+w_q z^{v-1}),\qquad S_q(-1+w_p z^{v-1}).
\]
They have rank \(2-u\), where \(u\) counts the zero scalars among \(S_p,S_q\); imposing those zeros costs \(u\) on the lower candidates. For \(f=3\), one additional quotient coordinate is \(R_3\) up to a linear combination of the two powers \(1,z^{v-1}\). If \(R_3\in\langle1,z^{v-1}\rangle\), put \(\epsilon=1\); otherwise put \(\epsilon=0\), also using zero for \(f\ge4\). The exceptional condition costs \(v-2\ge1\) independently of \(S_p,S_q\): \(R_3\) vanishes at one fixed node and the intersection of this hyperplane with the two powers is one-dimensional. The projected transfer rank \(r_0\) modulo the pure ordinary image is therefore at least \(\alpha-H-u-\epsilon\) and at most \(\alpha-H\).

Choose a splitting of the receiver quotient over the pure ordinary image and condition on the candidate and receiver graph data. All nonordinary contributions in that splitting are now fixed, while the ordinary contributions are an independently arbitrary \(H\)-tuple of codewords, since the \(g\) ordinary axes map onto the \(H\)-dimensional pure image. All projected and fixed contributions are codewords too: each is a linear combination of the lower tuple's free \(W\)-coordinates, which lie in the code. Quotient the code by the span of just the \(r_0\) projected rows. In this quotient the remaining \(H\) rows are thus an affine translate of a completely free \(H\times(v-r_0)\) matrix. Their rank \(H-l\) costs
\[
                   l(v-r_0-H+l)\ge l,
\]
since \(v\ge\alpha\ge H+r_0\). This is valid for \(H=0\) as well. In particular there is no need to kill the whole span of the \(f\) group polynomials before making the rank estimate.

The actual transfer rank is at least \(\alpha-u-\epsilon-l\), on strata of projective overhead at most \(s-u-\epsilon-l-1\). The generic cone of lower solutions giving rank at most \(j\) thus has dimension at most \(\max(0,s-\alpha+j)\le sj/\alpha\). The proof of the above-quadratic theorem (§§4–5, simultaneous opens and global cross-coefficient incidence) now applies verbatim, giving an injective actual normal array, the full tangent rank and integer-grid conclusion under (1).

## 4. Bounded remainder above center

The two-class all-width theorem already treats \(\alpha\ge120\), and \(8\le\alpha<120\) whenever \(a\ge720\). For \(4\le\alpha\le7,\ a\ge720\) we have \(L\ge\alpha^2\). If \(\alpha=3,\ a\ge1000\) and (1) fails then \(v\ge3\), \(b<2v+1\), hence \(b<2a\) by \(L=3v+s\). Strict criticality gives
\[
 c>\frac{(r-1)L}{E+1}
   =\frac{(ab-2L+2)L}{2L-2}>\frac{ab}{2}-L,\qquad
 \frac{ac}{b^2}>\frac{a^2}{2b}-\frac{aL}{b^2}\ge a/4-2>50.
\]
Apply LINEAR_50 (Friedland/Workstreams/RECT-H3/2026-12-15/linear-50-and-global-negative-packets/LINEAR_50.md at 2ec6d5e2a581df811abdd78549645d220c55aa46). All remaining assertions follow.
