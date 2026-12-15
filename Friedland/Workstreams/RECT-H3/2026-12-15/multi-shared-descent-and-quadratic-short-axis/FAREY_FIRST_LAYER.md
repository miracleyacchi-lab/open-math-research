# Superquadratic first layer from long pure arms and actual aggregate frames

**M, mathematical proof.** Fix \(0<\varepsilon<1\). For all sufficiently large \(a\) depending only on \(\varepsilon\), the strict rectangular H3 rank is full if
\[
 \tfrac12 a^2\le b\le a^{3-\varepsilon},\qquad 0<d=E-L\le .3a^2.
\]
The upper bound on \(d\) can be replaced by \(.4a^2\) if \(b\ge a^2\). These are full critical tangent-rank statements, with no restrictions on the hypothetical Gale ranks or on slack. In particular the proof detects genuinely superquadratic aspect in the low-relative-defect regime. It does not cover all \(E<2L\).

Write \(N=ab\), \(A=a-1\), \(B=b-1\), \(Y=d/L\), \(Q=E/L=1+Y\). We may assume \(d\ge a/2\): for smaller \(d\), the pinned all-\(d\) axis-sum theorem or the whole \(d\le9\) layer results apply, since \(a+b\ge .5a^2>d^2-2d+2\).

## 1. Long pure-arm input makes the actual first projection large

Assume generic defect. Use the notation \(p,w,s,j,H,m,n=\dim\pi_1 J_i\), \(S=\sum J_i\), and \(u=H-m\) of HIGHER_FRAMES. Since \(Q\le1.6\) and \(E=\lfloor NL/(L+c)\rfloor\), rounding gives \(c/L>N/(E+1)-1>E/L\) for large \(a\), so \(p<c\). Thus \(H=E-p\), \(w>0\), \(m>0\); the exact non-full-support movement bounds are
\[
 u<C_*Ym,\quad s=d-u+j,\quad s>Yw/C_*,\quad C_*=\frac{c}{c-L}.
\]
The floor estimate gives \(C_*-1<\xi/(1-2\xi)\) with \(\xi=(E+1)/N\). Uniformly over the first stated range \(a(C_*-1)<1.61\), and in the strengthened second range \(a(C_*-1)<1.41\), for all sufficiently large \(a\). In both ranges \(C_*<1.01\) and \(H<1.62m\).

Use the genuine long pure-arm interpolation lemma in [LONG_PURE_ARM.md](https://github.com/miracleyacchi-lab/open-math-research/blob/1c6ab03b347ad8dcd8556169a70df77d871b1388/Friedland/Workstreams/RECT-H3/2026-12-15/short-axis-breakpoints-and-first-layer-lanes/LONG_PURE_ARM.md), with \(s'=a-2\), \(Z=A+d\), \(e=\lceil s' B/Z\rceil\), \(t=e+s'\). Its gates hold: \(B\ge Z\) for large \(a\), \(t\le (a-2)B/(a-1+a/2)+1+a-2<b\), \(b<r\), and \(s'B\le eZ\) is the budget inequality \(tB\le eE\). Since the pure second projection kernel has dimension \(m-n\), we have \(t(m-n)\le eH\). Therefore
\[
 \frac nm\ge F(e/s'),\qquad F(z)=\frac{1-C_*Yz}{1+z}.
\]
At \(z=B/Z\), switching first to \(C_*=1\) gives the exact value \(A/L\), since \(Z+B=L+d\). The loss upon restoring \(C_*\) is at most \((C_*-1)Y\), and the loss from rounding \(z\) upwards by at most \(1/s'\) is at most
\[
 \frac{1+C_*Y}{s'(1+B/Z)^2}
 \le \frac{(1+C_*Y)Z^2}{s'b^2}.
\]
For all sufficiently large \(a\), \(A/L>.997a/b\), \(s'>.999a\). In the first range \(Z<.301a^2\), \(1+C_*Y<1.61\); after taking out \(a/b\), the two losses are at most \(1.61(.3)=.483\) and \(1.61(.301)^2(2)/.999<.293\). In the second range \(Z<.401a^2\), \(1+C_*Y<1.41\), and the normalized losses are at most \(1.41(.4)=.564\) and \(1.41(.401)^2/.999<.227\). Both give
\[
                             n>.2(a/b)m .                       \tag{1}
\]

## 2. Large contacts: actual small-frame incidence and arbitrary-degree shadows

Suppose \(m\ge .1\sqrt N\). By (1), \(n>.02a^{\varepsilon/2}\). Set \(s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)\) and take a general \(s_0\)-plane \(U\subset P_i\). Here \(b\ge .5a^2\), \(d\le .4a^2\), hence \(R=r-1=AB-d>.99AB\) for large \(a\), and \((A-.99A)(B-.99A)>d\). All the actual small-frame evaluation and frame rank incidence conditions of HIGHER_FRAMES apply: they use these inequalities and the truncations defining \(s_0\), not the earlier upper bound \(b\le .8a^2/Q\). In detail, each nonzero form in \(K_i\) has rank \(>.99 A\). If at one old first mark some member of \(U\) were killed generically, it would happen at all old marks by permutation symmetry; the incidence through first marks then costs \(>.99 AR\), but the \(s_0 AB\) frame parameters and the \((s_0-1)R\) witness parameters contribute less than that. Once first evaluation is injective, the old second mark costs \(s_0\) conditions. For \(h_0=\dim\langle G^tv:G\in U,\ v\in \pi_1J_i\rangle\), the rank cost on that frame is \((s_0n-h_0)(B-h_0)\), giving
\[
 (s_0n-h_0)(B-h_0)\le s_0(d-s_0)+n(A-n).
\]
Since \(s_0n\le B/2\) and \(n\to\infty\), \(2d/(nB)+2A/(s_0B)<.05\), so \(h_0>.95s_0n\).

Choose an integer \(z>8/\varepsilon\). In each of the normalized frame components with at least \(n/2\) independent first leading variables, the binomial requirement of the aggregate-shadow proof holds at degree \(z\): \((.01a^{\varepsilon/2})^z/z!>a^4\ge N\) for large \(a\). Apply that exact proof with \(z\) in place of \(40\): the chosen components carry more than \(.45s_0n\) variables altogether, and the lex-shadow growth is at least the chosen variable count divided by \(z+1\), times the radial-germ dimension. The genuine radial lower dimension \(r+H\) and non-full-support upper bound \(rs+pH\) therefore yield
\[
 \frac{.45}{z+1}s_0 n r\le wH .
\]
But \(s>Yw/C_*\ge (a/2)w/(1.01L)\), and the other two quantities in the minimum defining \(s_0\) exceed \(.2a\) for large \(a\). Thus \(s_0\ge .2 a\, w/L\), since \(w\le L\). Cancel \(wm\) and use (1) to get
\[
 1.62>\frac{.018}{z+1}\,\frac{a^2r}{bL}
       >\frac{.017}{z+1}\,\frac{a^3}{b}
       \ge\frac{.017}{z+1}\,a^\varepsilon .
\]
The middle inequality uses \(r>.99N\), \(L<1.01b\). This contradicts sufficiently large \(a\).

## 3. Small contacts: genuine long selection and sequential incidence

Now \(m<.1\sqrt N\). If \(u=0\), the nonzero common projected tangent is excluded by COMMON_TANGENT (here \(r>5L+11\)). Otherwise \(u+1\le2u\), \(m/L=O(a^{-1/2})\) uniformly, and \(s\ge d-u>.99d\) for large \(a\). Hence
\[
 t_*=\left\lfloor \frac{(u+1)p}{s}\right\rfloor+1
 < 2(1.01)(1.6)m/.99+1<.33\sqrt N.
\]
In particular \(2t_*<b\), \(r-t_*>b\); by (1), \(n>0\). The genuine long selection with the exact radial correction in LONG_RADIAL therefore gives a nonzero symmetric outside coefficient tuple of span dimension \(e_*\le t_*\), for \(R_0=r-t_*\) generic old pairs. In its sequential estimate take \(q=f+z_{\rm inc}\le e_*+a<.34\sqrt N\). Since \(N-R_0=E+t_*=O(b)\) uniformly, the rank-stratum argument gives \(k'>.99a\) for all sufficiently large \(a\); in fact \((a-.99a)(b-.99a)>E+t_*\). Then \(M=\sum_{i=1}^a\min(i-1,k')>.49a^2\), \(b-2q>.98b\), and \(E+t_*+a<1.62b\). The left side of the sequential inequality exceeds \(.48a^2b\) (for large \(a\), \(b-2q>.99b\) as needed for that product), whereas the right side is at most
\[
 (1.62b)(.34\sqrt N)+a(.33\sqrt N)^2/4
 <a^2b\Big(.551\sqrt{b/a^3}+.028\Big)
 \le a^2b(.551a^{-\varepsilon/2}+.028).
\]
Again a contradiction. A nonzero original full tangent minor has degree at most \(2abc\); interpolation in the coordinatewise integer grid \(0,\ldots,2abc\) gives the required integer witness.

## Dependencies and remaining scope

Pinned main 3f1cefdbae8fcaaf8eb7d636e56b7bb58f1d4fd7, under Friedland/Workstreams/RECT-H3/2026-12-15/: high-aspect-coefficient-one-and-zero-cut/HIGHER_FRAMES.md (blob 65ecd4b57f45eb6265a9413b8635ee4629fdb099); full-first-layer-and-aggregate-frame-shadow/AGGREGATE_SHADOW.md (4354f641914304dc23f201efa66dfaad152490fd); linear-50-and-global-negative-packets/LONG_RADIAL.md; bounded-gale-closure-and-extended-negative-routing/EXACT_RADIAL_KERNEL.md; diagonal-threshold-and-larger-defect-free-band/COMMON_TANGENT.md; normal-eight-nine-and-coupled-cauchy-modules/AXIS_SUM.md. The long pure interpolation is [LONG_PURE_ARM.md](https://github.com/miracleyacchi-lab/open-math-research/blob/1c6ab03b347ad8dcd8556169a70df77d871b1388/Friedland/Workstreams/RECT-H3/2026-12-15/short-axis-breakpoints-and-first-layer-lanes/LONG_PURE_ARM.md). No finite experiment or Lean check is used. Later sections extend the first-layer strip; unrestricted H3 is not claimed.


## 4. Optimized first projection and the uppermost wedge

The numerical constants above can be replaced by the following statement. Fix \(\eta,\varepsilon>0\), \(\varepsilon<1\), and suppose \(a\) is sufficiently large depending on them and on an arbitrary fixed \(\beta_0>0\). Write \(\beta=b/a^2\ge\beta_0\), \(\tau=d/a^2\); retain \(b\le a^{3-\varepsilon}\) and \(0<d<L\). If \(\Delta=E-2B\le0\), assume
\[
 \tau\left(2-\frac1{1+\tau/\beta}\right)\le1-\eta .
\]
In this case \(B\ge Z\), and the prior choice \(t=e+s'\) still works for \(d\ge a/2\); smaller \(d\) is handled by AXIS_SUM. In the exact normalized first projection estimate, the movement loss retains the factor \(B/E\):
\[
 \frac ba (C_*-1)\frac dL\frac BE\le \tau+O(a^{-1}).
\]
Indeed \(a(C_*-1)\le Q+O(a^{-1})\) uniformly, \(E=QL\), \(bB/L^2\le1\), \(\tau\le1\). The normalized ceiling loss is at most
\[
 (1+C_*Y)\frac{Z^2 b}{E^2 a(a-2)}
 \le \frac{\tau^2}{\beta(1+\tau/\beta)}+O(a^{-1}).
\]
This uses \(Z/a^2=\tau+O(a^{-1})\), \(Q=1+\tau/\beta+O(a^{-1})\), and \(L/b=1+O(a^{-1})\), uniformly since \(\beta\ge\beta_0\). It follows that \(n\ge(\eta/2)(a/b)m\). In particular, for \(\beta\ge1\), \(d\le(2/3)a^2\) yields a margin of at least \(1/15\).

When \(\Delta>0\), assume only \(\tau\le1-\eta\), and use the following further actual pure-arm interpolation. For \(a\ge5\), arbitrary \(e\ge1\), \(t=2e+1\le\min(b,r)\), the conclusion of h3-long-fractional-pure-arm-interpolation holds whenever \(t(b-1)\le eE\). Importantly there is no bound \(e\le a\). To construct it, take independent 2-planes \(D_1,D_2\subset A\) and a vector \(w\) independent of their sum. Use first factors on \(e+1\) distinct lines in \(D_1\) and \(e\) distinct lines in \(D_2\). The auxiliary codes are full spark, the first \(e\) of \(D_1\) forming the distinguished basis. Retain distinct coordinate second factors at all selected points.

- At a nonselected column take a quotient of \(A\) to three coordinates. Map \(w\) to the first, map \(D_1\) into the first two with second coordinate killing precisely the one assigned missing basis label and first coordinate nonzero on that label, and map \(D_2\) to the third with nonzero values on all its labels. The two sets of \(e\) nonmissing labels are independent in the last two coordinates, while the missing label contributes its one basis direction in the first. The projected \(t\) pure lines are thus independent, and the remaining quotient is exactly \(w\otimes U\) modulo that missing basis direction. Each coordinate old radial is a genuine product defined by any basis of the quotient kernel.
- At a selected \(D_1\) column take an \(A\)-quotient to four coordinates, one reserved for its own radial, another for \(w\), and the remaining two for \(D_1\) and \(D_2\) after the radial removal. The \(e\) remaining \(D_1\) labels are nonzero in their coordinate by distinct slopes, and the \(e\) \(D_2\) labels are nonzero in theirs. Hence all \(2e\) pure lines are independent, and \(w\otimes U\) maps isomorphically onto the remainder.
- At a selected \(D_2\) column take the same size quotient, with its own radial reserved, \(w\) separate and the surviving quotient of \(D_2\) in the third coordinate. Map \(D_1\) into the second and third coordinates by two independent functionals \(f,g\), with \(f(x_i)\ne0\) on \(D_1\). The \(e+1\) projected \(D_1\) labels have one \(f\)-relation, with every coefficient nonzero by full spark. Normalize every such first factor so \(f(x_i)=1\); assign distinct slopes \(g(x_i)\). The resulting third-coordinate image of the relation ranges over all of \(U\) as the slopes vary, since their coefficients are nonzero and the codes span \(U\). It can avoid the hyperplane supplied by the \(e-1\) other \(D_2\) labels in this column. These conditions are nonempty opens for every selected \(D_2\) column, so the same \(D_1\) slopes meet all of them. Nonselected and \(D_1\)-selected quotient constructions required only their distinctness. Thus again all \(2e\) pure lines are independent and the remaining quotient is \(w\otimes U\).

Only the \(b-t\) nonselected columns have a missing basis direction; spread these circularly over the \(e\) basis labels so every coordinate is missing at most \(H_0=\lceil(b-t)/e\rceil\) times. Append \(b-H_0\) genuine common-\(w\) radial pairs, with each \(b-H_0\) second-coordinate rows independent, exactly as in the long-arm proof. Counting radial labels gives
\[
 t+(a-4)t+(a-3)(b-t)+(b-H_0)=ab-2b-H_0
   =ab-\lceil t(b-1)/e\rceil .
\]
Taking a subset of old labels gives the desired \(r\), and the actual pure-arm minor gives genericity. No joint choice of fictitious quotient planes is used.

If \(\Delta\ge3\), apply this with \(e=\lceil B/\Delta\rceil\), \(t=2e+1\). Here \(t\le b<r\) for large \(a\), the budget is \(B\le e\Delta\), and \(0\le E/B-t/e\le(\Delta/B)^2\). Since \(\Delta<2A=O(a)\), the resulting normalized rounding loss \((b/a)O((\Delta/B)^2)\) is \(O(a^{-1})\). If \(\Delta=1,2\), use \(t=2e,s'=e\le a-2\) in the two-coordinate long arm proof, with loss \(E/B-2=\Delta/B\) likewise \(O(a^{-1})\) after normalization. Therefore throughout \(\Delta>0\), the first projection obeys \(n/m\ge(a/b)[1-\tau-O(a^{-1})]\), in particular \(n\ge(\eta/2)(a/b)m\).

Once this quantitative first projection is available, §§2–3 apply uniformly with adjusted constants. In the frame step \(s_0\ge\min(.2,\beta_0/3)\,a w/L\) for large \(a\); the prefactor changes by a positive factor depending only on \(\eta,\beta_0\), and \(n>.05\eta\,a^{\varepsilon/2}\) in the large-contact case so the same degree \(z>8/\varepsilon\) suffices. The small-contact case now uses \(Q<2\) rather than \(Q\le1.6\): \(t_*<.42\sqrt N\), \(q<.43\sqrt N\), \(E+t_*+a<2.02b\), so the normalized right side is below \(.869a^{-\varepsilon/2}+.045\) and the left still exceeds \(.48\). This proves both stated optimized gates. In particular for any fixed \(\eta_1>0\) the **entire first layer** holds for \(\beta_0a^2\le b\le(2/3-\eta_1)a^2\) and large \(a\): for \(\Delta\le0\) use \(\tau\le\beta\) and the upper bound \(1.5\beta<1\) with uniform margin, and for \(\Delta>0\) use \(\tau\le\beta+O(a^{-1})<1\). The proof covers the uppermost wedge independently of the lower gate and makes no claim for the residual narrow lower part beyond this cutoff.


## 5. A different exact pencil for the wedge just below \(E=2B\)

Set \(\delta=2B-E\ge0\), \(D=2b-E=\delta+2\), \(e=\lfloor b/D\rfloor\), \(t=2e-1\). Assume \(e\ge2\), \(r\ge t\). Then \(t\le b\). There is an actual subset of \(t\) selected marks for which \(t\) pure second arms, with appropriate \(e\)-dimensional auxiliary code factors, are jointly independent modulo \(r\) genuine radial pairs. Here the exact original \(r=ab-E\) is used. No condition \(t\le a\) or \(e\le a\) is needed, and the pencil construction is independent of §4.

Let \(\theta_i\), \(1\le i\le2e-1\), be all distinct \((2e-1)\)-st roots of unity. In a fixed first-factor 3-plane use \(x_i=(1,\theta_i^e,\theta_i^{e-1})\), \(w=(0,0,1)\); the auxiliary code \(z_i'=(1,\theta_i,\ldots,\theta_i^{e-1})\). Choose the \(t\) selected second marks to be distinct coordinate vectors. For each nonselected column take the quotient of the first factor to two coordinates, given on its 3-plane by \((x_0,x_1-s x_2)\), where \(s\ne0\) will vary freely across those columns. Its kernel is spanned by \(a-2\) genuine first-factor radial partners of the given second coordinate. The annihilator of the projected pure lines consists of pairs of polynomials \(u,v\) of degree \(<e\) with
\[
 u(x)+(x^e-sx^{e-1})v(x)=C(x^{2e-1}-1).
\]
Coefficient comparison at degrees \(e,\ldots,2e-2\) gives \(v_j=s v_{j+1}\), while the leading coefficient supplies \(C\) and the lower coefficients determine \(u\). Thus the annihilator is one-dimensional and its evaluation on \(w\otimes U\) is a nonzero multiple of \(h(s)= (s^{e-1},s^{e-2},\ldots,1)\). The projected \(t\) pure lines are independent.

At a selected column \(j\), first quotient by \(a-3\) true old radials outside the 3-plane, and then by its own radial \(x_j\otimes U\). Write \(q=\theta_j\). The images of the two latter standard basis axes are the quotient basis, and the annihilator equation for the \(t-1\) other labels is
\[
 (x^e-q^e)u(x)+(x^{e-1}-q^{e-1})v(x)=C(x^{2e-1}-1).
\]
It holds at the full list of roots since it vanishes automatically at \(q\). Modulo \(x^e-q^e\), the right side reduces to \(Cq^e(x^{e-1}-q^{e-1})\), because \(q^{2e-1}=1\). The gcd of the two binomials on the left is \(x-q\). Hence
\[
 v(x)=Cq^e+K\,\frac{x^e-q^e}{x-q},
\]
where \(C,K\) are arbitrary scalars and the identity determines the unique \(u\) of degree \(<e\). This annihilator is exactly two-dimensional, so the other pure labels are independent, and taking \(C=0,K=1\) again gives the evaluation \(h(q)\) on \(w\otimes U\).

The genuine baseline radial labels, including the selected own radials, number \((a-2)b\). Across all \(b\) columns the indicated vectors \(h(s)\) or \(h(q)\) are full spark if the nonselected \(s\)'s are all distinct and avoid the selected \(q\)'s. Choose \(D\) disjoint sets of \(e\) columns (possible by \(eD\le b\)). Add one genuine radial per set, with first factor \(w\) and second factor the sum of its coordinate vectors. The coefficients in \(U\) of this extra radial are tested by the \(e\) independent conormal evaluations from its set; each additional radial is therefore independent modulo the preceding entire system, since the sets are disjoint. This gives exactly \((a-2)b+D=r\) genuine labels; any unused selected-column second conormal directions cause no problem. The specialization proves the generic nonzero minor, hence \(t(m-n)\le eH\) in the same way as the long pure-arm theorem.

For a first-layer application on \(\beta\ge\beta_0>0,\ b\le a^{3-\varepsilon}\), take fixed \(\eta>0\) and suppose
\[
                    \tau+\frac{(\delta+2)^2}{2ab}\le1-\eta .
\]
Then \(D=O(\sqrt{ab})=o(b)\), \(d=L-2A-\delta\) is asymptotic to \(b\), and \(e\to\infty\). Put \(v=E/B=2-\delta/B\), \(v'=t/e=2-1/e\). Their difference is nonnegative (since \(B/e\ge(b-1)D/b\ge\delta\)), and
\[
 0\le v-v'=\frac1e-\frac{\delta}{B}
 \le \frac2b+\frac{D^2}{b(b-D)}.
\]
The loss in \(n/m\) from replacing \(v\) with \(v'\) is exactly \((H/m)(v-v')/(vv')\) in the pure-arm estimate. Since \(H/m<2+o(1)\) and \(v,v'=2-o(1)\), the loss multiplied by \(b/a\) is at most \(D^2/(2ab)+o(1)\) uniformly. The movement contribution is still at most \(\tau+O(a^{-1})\), as in §4, so \(n\ge(\eta/2)(a/b)m\) for large \(a\). The same §§2–3 apply. In particular this covers \(\delta=o(\sqrt{ab})\) if \(\tau\le1-\eta\), with an explicit wider margin whenever the two losses sum to less than one. This is an actual polynomial construction, not a degree extrapolation. The middle deficit interval outside the combined projection gates remains open.


## 6. Entire first layer through the square, with a fixed relative margin

**M.** For every fixed \(0<\eta<1\), there exists an \(a_0(\eta)\) such that for all strict admissible formats with \(a\ge a_0(\eta)\), \(a\le b\le(1-\eta)a^2\), and \(0<E-L<L\), H3 holds with an original integer-grid witness. There is no deficit or aspect restriction inside this interval. The margin from \(a^2\) and the sufficiently-large-\(a\) hypothesis are essential to the scope claimed here. The improvement uses **lower Farey approximants**, not nearest rounding.

Write \(\beta=b/a^2\), \(\tau=d/a^2\). The floor formula gives \(c>.49ab\) for large \(a\) with \(Q<2\). Thus for \(\beta\le1/500\), \(ac/b^2>.49/\beta\ge245\), and the pinned LONG_RADIAL criterion applies. Hence assume \(\beta>1/500\). If \(d\le a/24\), use the earlier whole \(d\le9\) layers or AXIS_SUM, since \(b>a^2/500>a^2/576\). For \(a/24<d<a/2\), the original \(s'=a-2\) method and normalized exact arithmetic in §4 give \(n/m\ge (a/b)[1-o(1)]\), because \(\tau<1/(2a)\) and \(\beta>1/500\); the dimensions and \(t\le b\) gates hold as \(d>a/24\), so \(Z>1.04a\) for all sufficiently large \(a\). The aggregate proof now uses \(s_0\ge .0009 a\,w/L\) rather than \(.2a\,w/L\), since \(s>(a/24)w/(1.01L)\) and \(\lfloor B/(2A)\rfloor>.0009a\) for large \(a\). Everything else in §§2–3 applies. It suffices to treat \(d\ge a/2\), \(\beta>1/500\), where the normalized comparison of baseline \(A/L\) with \(a/b\) loses only \(O(a^{-1})\).

For \(\Delta=E-2B>0\) use §4: here \(\tau=d/a^2\le L/a^2=\beta+O(a^{-1})\le1-\eta+O(a^{-1})\). It remains \(\Delta\le0\). Put \(u=Z/B=E/B-1\in(0,1]\). With \(M=a-2\) let \(p_0/q_0\) be the greatest Farey fraction of order \(M\) not exceeding \(u\). Since \(d\ge a/2\) and \(b\le a^2\), \(u>1/M\) for large \(a\). Thus \(p_0\ge1\); taking \(e=q_0,\ s'=p_0,\ t=q_0+p_0\) satisfies all long pure-arm gates: \(s'\le e\le a-2\), \(t\le2a<b\), and \(tB\le eE\). If \(u=p_0/q_0\) there is no rounding loss; \(\tau\le\beta+O(a^{-1})\) suffices. Otherwise let \(P_0/Q_0\) be the next Farey fraction. If it equals \(1\), then \(\delta=2B-E=B(1-u)<B/(a-2)=O(a)\), so §5 applies: \((\delta+2)^2/(2ab)=O(a^{-1})\) and \(\tau\le1-\eta+O(a^{-1})\).

For the remaining pairs of neighbors write \(v=1+u,\ v'=1+p_0/q_0\). Farey adjacency gives
\[
 0<v-v'<\frac1{q_0Q_0},\qquad q_0+Q_0>M .
\]
The contact estimate \(H/m\le v+O(a^{-1})\) implies that the loss from using \(t/e=v'\) rather than \(v\), multiplied by \(b/a\), is at most
\[
 \frac{\beta a}{q_0Q_0(1+p_0/q_0)}(1+O(a^{-1})).
\]
The normalized movement loss before this additional rounding is at most \(\tau+O(a^{-1})=\beta u+O(a^{-1})\). We bound their sum uniformly by \(1-\eta/2\) for large \(a\). If both denominators are at least \(K=\lceil16/\eta\rceil\), the extra loss is at most \(2\beta/K+O(a^{-1})\) since one denominator exceeds \(M/2\); use \(u\le1\), \(\beta\le1-\eta\). Otherwise one endpoint is a bounded-denominator proper fraction \(g/h\) with \(h\le K\); the other denominator is \(>M-h\). Both \(u\) and \(p_0/q_0\) differ from \(g/h\) by \(O(K/a)\), and \(a/(q_0Q_0)\le1/h+O(K/a)\). Thus their summed normalized loss is at most
\[
        \beta\left(\frac gh+\frac1{h+g}\right)+O_\eta(a^{-1})
        \le \beta+O_\eta(a^{-1})\le1-\eta+O_\eta(a^{-1}).
\]
The elementary middle inequality holds for \(0\le g<h\), since \(h(h-g-1)+g(h-g)\ge0\). This proves a uniform \(n/m\ge(\eta/4)a/b\) after allowing the baseline \(O(a^{-1})\) loss. Apply §§2–3 with the same positive fixed margin as in §4 (for \(b\le a^2\) any fixed \(\varepsilon<1\) is sufficient); H3 follows.

This argument gives the entire first layer with any fixed relative margin below the square, not general \(b\) above the square or bounded \(a\). It uses the genuine lower and upper near-\(E=2B\) constructions separately. All named pinned dependencies appear above.


## 7. Uniform bridge through the square and shrinking margin

**M.** Let \(0<\kappa<1/2\) be fixed, and define \(\beta=b/a^2\), \(\tau=d/a^2\). For sufficiently large \(a\) depending only on \(\kappa\), strict first-layer H3 holds if
\[
 \boxed{\quad
 1-\frac{\beta^2+\tau^2}{\beta+\tau}\ \ge\ a^{-1/2+\kappa} .
 \quad}                                                        \tag{F}
\]
In particular this covers **every first-layer deficit whenever**
\[
 b\le a^2-2a^{3/2+\kappa}.
\]
It also bridges above the square in a precise non-near-two interval. With fixed positive margin it includes, for example, \(\beta=1.1,\tau=.8\), because \((1.1^2+.8^2)/(1.1+.8)=1.85/1.9<1\). More generally, \(b/a^2\) in a suitable fixed neighborhood of \(1\) is covered for each fixed \(0<\tau<1\), with the other projection gates available for very small \(\tau\). This section does not assert the zero-margin boundary.

For the proof, use the same \(\beta\le1/500\) reduction to LONG_RADIAL and \(d\le a/24\) reduction to AXIS_SUM as in §6. In the all-deficit below-square assertion, even if \(\tau>\beta\), one has \(\tau\le\beta+O(a^{-1})\), and hence \((\beta^2+\tau^2)/(\beta+\tau)\le\max(\beta,\tau)\le\beta+O(a^{-1})\); the factor \(2\) in the displayed margin absorbs this error. Under (F) one always has \(\beta^2-\beta<\tau-\tau^2\le1/4\), so \(\beta<(1+\sqrt2)/2\), and all constants below can be uniform on \(1/500<\beta\le1.21\). If \(a/24<d<a/2\), the same long-arm argument as in §6 already gives \(n/m\ge (a/b)(1-o(1))\). In all other cases below \(d\ge a/2\); thus \(u=Z/B>1/(a-2)\) by \(\beta\le1.21\), so the lower Farey fraction is nonzero.

For \(\Delta>0\), the proof of §4 gives \(n/m\ge(a/b)[1-\tau-O(a^{-1})]\). For \(\Delta\le0\), use the same lower Farey pair as in §6. If \(u\) is itself a Farey fraction, the normalized loss is at most \(\tau+O(a^{-1})\), and here \(\tau\le\beta+O(a^{-1})\) implies \(\tau\le(\beta^2+\tau^2)/(\beta+\tau)+O(a^{-1})\). If the upper Farey endpoint is \(1\), then \(\delta=2B-E\le B/(a-2)=O(a)\). The proof of §5 gives \(n/m\ge(a/b)[1-\tau-O(a^{-1})]\); indeed its exact normalized rounding loss is \(O(a^{-1})\). In both upper wedges one has \(|\tau-\beta|=O(a^{-1})\) directly from \(d=B-A+O(a)\), so that normalized lower bound is at least \(1-(\beta^2+\tau^2)/(\beta+\tau)-O(a^{-1})\).

When the Farey pair is strict with both proper endpoints, write \(h=\min(q_0,Q_0)\). If \(h>a/2\), \(a/(q_0Q_0)\le4/a\). Otherwise \(\max(q_0,Q_0)\ge a-1-h\) by adjacency and
\[
 \frac{a}{q_0Q_0}\le\frac1h+O(a^{-1}).
\]
Indeed the difference \(a/[h(a-1-h)]-1/h\) is \((1+h)/[h(a-1-h)]=O(a^{-1})\) uniformly for \(h\le a/2\). The proper endpoint \(g/h\) with smaller denominator satisfies \(1/h\le1-g/h\le1-u+O(a^{-1})\), since the entire neighbor gap is \(O(a^{-1})\). Also \(p_0/q_0=u+O(a^{-1})\). Consequently the normalized rounding loss in §6 is at most \(\beta(1-u)/(1+u)+O(a^{-1})\). Adding \(\tau+O(a^{-1})\) for movement and using \(u=\tau/\beta+O(a^{-1})\) yields the combined bound
\[
 \tau+\frac{\beta(\beta-\tau)}{\beta+\tau}+O(a^{-1})
 =\frac{\beta^2+\tau^2}{\beta+\tau}+O(a^{-1}).
\]
Thus in every case under (F), \(n/m\ge .5(a/b)a^{-1/2+\kappa}\) for all sufficiently large \(a\).

The aggregate proof remains uniform under this varying margin: for \(m\ge.1\sqrt N\) the last bound gives \(n\ge .04a^\kappa\), because \(\beta\le1.21\). Use any fixed integer \(z>4/\kappa\) in the lex-shadow step, since \((.02a^\kappa)^z/z!>N=O(a^3)\) eventually. The frame condition \(h_0>.95s_0n\) and the bound \(s_0\ge.0009 a w/L\) follow as in §§2,6, using \(d>a/24\) and \(\beta>1/500\). In its final dimension contradiction the left-side growth after cancelling \(wm\) is \(\Omega_\kappa(a^{1/2+\kappa})\), since \(a^2r/(bL)=\Omega(a)\) and the normalized projection margin is at least \(.5a^{-1/2+\kappa}\). The small-contact LONG_RADIAL contradiction does not depend on this margin except requiring \(n>0\), and applies unchanged. Thus the genuine full minor and integer grid follow. The unresolved boundary includes \(\tau\to1\) with \(\beta\) near or above \(1\) when the boxed margin is smaller, formats violating the circle-like inequality without another rank/local construction, and small or moderate \(a\).


**Absolute shrinking margin.** The power margin in (F) can be replaced by \(1000/\sqrt a\), for all sufficiently large \(a\) with an absolute threshold. In particular the whole first layer holds for \(b\le a^2-1001a^{3/2}\). The normalized first projection lower bound is at least \(500/\sqrt a\), by the uniform \(O(a^{-1})\) estimates above. In the large-contact case \(m\ge.1\sqrt N\) this gives \(n\ge50/\sqrt{1.21}>45\). Since \(d<L=(1+o(1))B\), the frame rank error \(2d/(nB)+2A/(s_0B)\) is then \(<.05\) for large \(a\). Choose \(z=\lceil a^{1/4}\rceil\) rather than a fixed shadow degree. Each useful frame component has at least \(n/2>22\) independent linear leading variables, hence the binomial growth criterion holds already because \(\binom{20+z}{20}\ge z^{20}/20!\gg 1.21a^3\ge N\). The aggregate dimension-inequality contradiction now grows as \(\Omega(a^{1/4})\) after cancellation, since the projection margin contributes \(a^{-1/2}\), the geometric factor contributes order \(a\), and the divider \(z+1\) has order \(a^{1/4}\). Small contacts and the integer minor are unchanged. No cutoff within a smaller \(o(a^{3/2})\) square-boundary deficit is asserted by this refinement.
