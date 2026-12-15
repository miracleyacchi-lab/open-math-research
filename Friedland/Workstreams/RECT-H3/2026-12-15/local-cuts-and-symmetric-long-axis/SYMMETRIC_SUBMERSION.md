# Symmetric submersion extension and coefficient two (M)

**Theorem.** In strict H3, with \(X=b/a\), if
\[
       a\ge1000,\qquad X\ge100,\qquad ac\ge 2b^2,\qquad E\ge2L ,
\]
the actual tangent map is surjective and gives the integer witness. No restriction on the obstruction ranks or on the slack is imposed. The method extends the auxiliary test beyond the old uniform full-spark range and uses both contact projections.

Use f365461f461b6ee9371d49c8a32fa70b0e8183e0, under Friedland/Workstreams/RECT-H3/2026-12-15: contact-planes-and-global-negative-peeling/CONTACT_PLANES.md (1),(3), bounded-gale-closure-and-extended-negative-routing/FRACTIONAL_PURE_ARM.md (4), all-c-coverage-and-mixed-hessian/MIXED_HESSIAN.md (M),(5), linear-50-and-global-negative-packets/{MIXED_PROJECTION,LONG_RADIAL}.md (relaxed gates and sequential incidence (3)), and non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md. Notation as there: \(N=ab,\ A=a-1,\ B=b-1,\ L=A+B,\ Q=E/L,\ Y=Q-1,\ d=E-L\).

**Generic symmetric old coefficients.** In the plane test (3) and mixed test (M), the old submersion inequality may be replaced here by \(1\le e\le 6.2a\), with at most \(a\) selected labels in the plane test. This is *only* at the generic witnesses in these relabelling-symmetric incidences, not for all full-spark choices. Write \(a',b'\) for the two old axis sizes (either \(a,b\) or \(A,B\)), and \(R_0\) for the old count, either \(r-t\) or \(r-1\). We have \(a'\ge.999a,\ b'\ge.999b,\ R_0>.994N\), as \(L/c\le.505/X,\ 1/b\le10^{-5}\). The old projected pairs are generic.

Suppose the old differential fails to be onto at the generic witness. Pick a general nonzero annihilator in the kernel bundle on the constant-rank open. This is a map from the coefficient space of dimension \(e\) to bilinear forms, all vanishing at every old pair, taking the respective coefficient columns to forms \(G_i\) separately singular there. Its image has dimension \(1\le e'\le e\) and is spanned by the \(G_i\), because the old columns span. All the \(G_i\) are nonzero: some is, and permutation symmetry applies on the irreducible bundle. The same symmetry holds for their ranks and for all the dimensions below. For clarity, arbitrary row bases of the auxiliary relation planes can be used before choosing the annihilator. Those basis bundles are irreducible, the old permutations act on them, and changing bases does not affect the argument. Thus no independence from the old pairs is assumed.

Use the sequential incidence (3) of LONG_RADIAL for these old data in sizes \(a',b'\). Its proof uses only genericity of old pairs, old symmetry, the spanning and the two annihilation properties just established. Explicitly let \(f\) be the evaluation rank of this image space at the first mark, \(q=f+z\) the dimension after adjoining the row space of its \(G_i\), and \(k'\) the rank of \(G_i\). Then
\[
 M_0(b'-2q)\le(a'b'-R_0)f+(a'b'-R_0+a')z+a'f(e'-f),
 \qquad M_0=\sum_{j=1}^{a'}\min(j-1,k').
\]
Indeed evaluation images and enlarged spaces are chosen at an old first-axis basis, charging the intersections from earlier basis vectors via \(G_j\); each remaining first mark costs \(z\) by differentiating the evaluation rank stratum, and each second mark costs \(f\). The argument bounds projected incidences without charging choices of coefficient columns. The old rank-stratum test gives \(k'>.98a\), since \(k'(a'+b'-k')\le .98a(b+.02a)<.994N\) for \(k'\le .98a\). Thus \(M_0>.48a^2,\ q\le e'+a'\le7.2a\). The left side exceeds \(.48(.999-.144)a^2b>.41a^2b\). The right side is below
\[
             (.0061\cdot7.2+6.2^2/400)a^2b<.141a^2b ,
\]
using \(f(e'-f)\le(e')^2/4\). This contradiction proves generic old submersion. In the two incidence arguments only the differential at this generic point was needed; projecting the differential in (M) and taking relation Grassmann charts work unchanged.

**Estimates.** Suppose a generic defect. Then \(m\ge1,\ m<L\), since \(w=0\) would force every form in \(P\) to kill all first factors. Also \(D=H\) because \(c>2L\). We have \(Q\le a/(2X)\) and \(a\ge4X\). From \(H\le rm/(c-L)\), \(r=cQ+\sigma/L\), \(0\le\sigma<L+c\), and \(\sigma/(cE)<.00051/X\), obtain
\[
 H\le(1+.51/X)Qm\le1.0051Qm,\qquad
 d-H+m+j\ge .989Y(L-m).
\]
The second estimate uses the calculation (5) of MIXED_HESSIAN giving \(1-2L/c\) as the factor, since \(Y\ge1\).

For the second pure arm put \(v=E/B,\ e_0=\lfloor a/v\rfloor,\ t_0=\lfloor e_0v\rfloor\). As \(v\le1.011Q\le .506a/X\), the relative loss in \(t_0/e_0\) against \(v\) is at most \(1/(a-v)\le1.006/a\le.252/X\). Thus (4) of fractional pure-arm interpolation gives
\[
 m-n_1\le \frac{1+.51/X}{1-.252/X}\frac BL m
          \le(1+.765/X)\frac BL m .
\]
Here \(A/L\ge .999/(1+X)>.989/X\), hence \(n_1>.22m/X\). The transposed estimate (5) there, with \(E/A<b\) as \(r>b\), gives \(m-n_2\le(1+.51/X)(A/L)m/(1-2/b)\), so \(n_2>.989m\).

**Large contacts.** If \(m\ge2.8a\), put
\[
 x=\lceil .21m/X\rceil,\qquad y=\lceil4.9QX\rceil,\qquad e=\lfloor2.75a\rfloor .
\]
Then \(x\le n_1,\ y\le2.45a+1<n_2,\ x+y<2.666a<m\), since \(m\le L\le(1+X)a\). Also \(xy\ge1.029Qm>H\), so \(e\le xy-H+m+j\). The relaxed mixed test (M) with generic submersion just proved yields \(.989 eY\le x+y\), impossible.

**Small contacts.** Otherwise \(H<.0282E\). For \(m\le10\) take \(M=1,\ \alpha=.55\). For \(11\le m<2.8a\) take \(M=\max(11,\lceil m/32\rceil),\ \alpha=6.1\). Choose general \(M\)-planes in the \(J_i\), set \(t=\lceil(H+\alpha a)/M\rceil,\ e=tM-H\). In the first case \(t<.603a\); in the second \(M\le .089a,\ H/M\le32(1.0051)Q<.161a\), so \(t+M<a\) in both and \(\alpha a\le e<\alpha a+M\le6.2a\). The plane test (3) gives
\[
      .4718\alpha a E < e(E-H-L+M)\le H(L-M)\le1.0051mE .
\]
For \(m\le10\) this contradicts \(a\ge1000\); otherwise \(.4718\cdot6.1>1.0051\cdot2.8\). This excludes all generic defects under the theorem hypotheses. A nonzero full tangent minor has total degree at most \(2abc\); interpolation in every coordinate gives a witness in \(\{0,\ldots,2abc\}\). This does not close unrestricted H3.

## Corollary: unrestricted third dimension

Assume \(X\ge100,\ a\ge13X^2/4\). Then **every** strict \(c\) satisfies H3. Besides the preceding theorem, use the inputs of quadratic-aspect-and-primitive-negative-path/QUADRATIC_ASPECT.md at the same commit: LINEAR_50, canonical positive and equality closure, and the WIDE_FREE cubic negative criterion.

If \(E<2L\), the floor identity gives \(c>N/2-L\ge (a/2-1.01)b>50Xb\) and LINEAR_50 applies. If \(E\ge2L,\ c\ge2Xb\), use coefficient two above. Otherwise \(L+c<2.02X^2a\) and put \(T_0=a/(2.02X)>160\). Then \(E=\lfloor NL/(L+c)\rfloor\ge\lfloor T_0\rfloor L\), so the canonical index \(t\ge\lfloor T_0\rfloor\). In the remaining strict negative case
\[
 (t-22)t(t-1)>(T_0-23)(T_0-1)(T_0-2)
 >.84T_0^3\ge \frac{.84(13/4)^2}{2.02^3}Xa>1.01Xa\ge L.
\]
Indeed \(137\cdot159\cdot158>.84\cdot160^3\) and the normalized factors increase. The cubic gate therefore holds in full, as claimed.
