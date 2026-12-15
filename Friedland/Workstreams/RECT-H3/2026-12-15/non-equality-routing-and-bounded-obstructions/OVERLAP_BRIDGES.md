# O1. Shared stars of any weight, without a cleanliness assumption

Use strict H3 with \(t\ge4,\ a\ge3t,\ f(t)<E<f(t+1),\ E<tL\), \(f(s)=s(L-s+1)\). Work with owner sizes at most \(t\) and the B1 ordered-star degeneration. As in the wide even proof, each source \(S\) of size \(s\) has \(A=a-s,\ B=b-s,\ N=R-s,\ D_s=E-f(s)>0\). The B1 fractional rectangle cost for rank \(\rho\) yields loss at most \(e\delta_t(\rho)/(t(t-1))\) for \(e\) ordinary directed tests in total, where \(\delta_t=\lfloor(2t-\rho)_+^2/4\rfloor\). In particular \(e\le D_s\) gives exact residual dimension \(D_s-e\) by the wide scalar estimate, and \(e\ge D_s\) kills the source. For rank one, \(R\ge ab/3\ge L+1\) excludes it even after dropping one radial.

Suppose two distinct sources \(P,Q\) have ordinary directed counts at least \(D_P-d,D_Q-d\), respectively. Exact equality is not needed. Assign them one **shared** star of weight \(d\ge1\): this is one centre \(i\) with \(d\) later labels, belonging to a donor group different from either source. Use coefficient vector \(e_P+e_Q\) at the centre. Assume each ordinary star is external to its own target. No other disjointness is needed. In particular other stars of this donor may already have been sent to \(P\) or \(Q\), and stars of either source may have gone to its partner.

Choose owner labels \(\alpha\in P,\ \beta\in Q\). As in G2, specialize
\(x_i=x_\alpha+\tau u,\ y_i=y_\beta+\tau v\)
with \(u,v\) freely variable. In the quotient for \(P\), divide by \(\tau\) **every ordinary row involving \(x_i\)**, including the radial at \(i\). Thus at zero the ordinary system simply replaces \(x_i\) by \(u\) and \(y_i\) by \(y_\beta\). For \(Q\) transpose this operation. The \(2d\) shared directed rows are not divided: for each leaf \(k\) they become separately
\[
 F_P(x_k,y_\beta)=0,\qquad F_Q(x_\alpha,y_k)=0.
\]
These added directed edges were not already selected since that centre's star was reserved. We show the resulting separated scalar tests kill their respective residuals. For \(P\), the only difference from independent factor data is a shared second vector between the donor group and \(Q\)'s group. The \(Q\) argument is transposed.

**Cost of the two overlapping groups.** Pad each to size \(t\) by free, unevaluated pairs. For a fixed rank-\(\rho\) form take effective coordinates, and temporarily impose both complete rectangles. If the common second vector is nonzero, the codimension is at least \(2(t^2-\delta_t)\), since the fibers over that nonzero vector have constant dimension by the pairing-preserving general linear action and the remaining variables are disjoint. If it is zero, its cost is \(\rho\) and each remaining rectangle has size \(t\) by \(t-1\), giving cost at least
\[
 \rho+2\left[t(t-1)-\left\lfloor(2t-1-\rho)_+^2/4\right\rfloor\right].
\]
The rectangular bound follows by stratifying the first \(t\) vectors by rank \(j\) and minimizing \((t-j)(\rho-j)+(t-1)j\) over possible \(j\). Relative to \(2t^2\) the maximal loss over the two strata is zero for \(\rho\ge2t\) and at most \(2\delta_t+1\) otherwise (check even and odd \(2t-\rho\)). The same loss bound holds for **any subset** of the two rectangles: add each missing equation at codimension cost at most one, since every component contains zero by homogeneity, just as in G1. Padding variables were free for the original graph. All other groups use the fractional bound.

**Rank gate.** Write \(h=t-s,\ z=A+B-4t-2h\ge0\), \(x=2t-\rho\). Then \(A,B\ge2t+h\) and \(D_s\le(h+1)(4t+h-2+z)-1\). With \(M\ge D_s\) total directed tests after adding the separated rows, the cost beyond the radials is at least \(\lambda(t,\rho)M-(2\delta_t+1)\ge\lambda(t,\rho)D_s-(2\delta_t+1)\). Consequently the loss relative to the required \(D_s\) for \(2\le\rho<2t\) is at most
\[
 2\delta_t+1+\frac{D_s\delta_t}{t(t-1)}
 \ \le\ (x+h)^2+(x+h)z\le(A-\rho)(B-\rho).
\]
To verify the middle bound, \(x=1\) is immediate. For \(2\le x\le2t-2\), use \(\delta_t\le x^2/4,\ 1\le x^2/4\); the coefficient of \(z\) is at most \(x^2(h+1)/(4t(t-1))\le x+h\). At \(z=0\) it suffices to compare
\[
 (1+h/(2t-2))^2\ \ge\
 3/4+\frac{(h+1)(4t+h-2)-1}{4t(t-1)} .
\]
After clearing the denominator the excess is \(t^2-5t+3+h+h^2/(t-1)\), nonnegative except possibly \(t=4,h=0\). For \(h=0\) use instead \(D_t<t(t-1)\) directly. For \(\rho\ge2t\) no loss occurs.

Thus the augmented scalar systems have sufficient incidence cost at every rank, reaching the required \(N+D_s=AB\) after the rank-stratum correction. Their injectivity is all that is needed, even if some ordinary rows are redundant. A nonzero minor persists for some \(\tau\ne0\). This gives a nonempty open on the original factor data; all pairwise opens coexist, since no source participates in two bridges. This is an actual ordered-star perturbation, not an independence assumption for duplicated factors.
