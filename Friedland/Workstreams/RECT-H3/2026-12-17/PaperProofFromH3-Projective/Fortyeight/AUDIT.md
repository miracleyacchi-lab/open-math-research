# FORTYEIGHT: exact cover and comparison audit

**Scope.** Fixed 58927f725f961e631b70391e5c009c50cb93fe14,
FORTYEIGHT §§2–4 and its exact replay. This audits inclusion in the
cover and implication of its final comparison predicates. Genuine
contact, rank, width and auxiliary geometry theorems remain named
paper inputs, not conclusions of the script. Use the corrected
stationary Fourier theorem for the long selection (§2). No Lean work.

## 1. From admissible formats to the root boxes

Let \(\alpha,b,c\) be actual dimensions, reserve \(a,A\) for
axis endpoints, and put \(X=b/\alpha,\ L=\alpha+b-2,\ D=c-L,\ Q=E/L\).
The earlier short/diagonal proofs, SIXTYFIVE (\(\alpha\ge65\)),
SEVEN/EIGHT outer width (\(b\ge400\alpha\) here), THIRD (\(E\le3b\)),
canonical equality and nonnegative-budget constructions are separate
inputs. For \(X\ge4\), HALL_WINDOW and the first four gaps exclude
\(0<D\le b/3\); thus \(D/b>D_0\), where \(D_0=1/3\) if the box's
lower aspect endpoint \(x\ge4\), zero otherwise.

For \(f(t)=t(L-t+1)\), \(f(\alpha-1)=(\alpha-1)b>E\), since
\(E<\alpha b/2\) at \(c>L\), and \(f\) is strictly increasing up
to \(\alpha-1\). Removing equality and nonnegative layers leaves
\(tL<E<f(t+1)\) for the canonical lower index. Thus \(s=\lfloor Q\rfloor=t\),
\(0<Y=E-sL<L-s(s+1)\) and \(2s+1\le\alpha\) since \(s<Q<\alpha/2\).
Hence every surviving input enters the initial axis range \([48,64]\),
aspect range \([1,400]\) and layer list \(1,\dots,31\).
Axis splits use adjacent integer intervals, aspect splits use
closed half intervals, and the two ratio refinements cover
\([s,s+1]\) by sixteen successive strips or \([1,8/5]\cup[8/5,2]\).
Equality at any subdivision boundary remains in the cover.

In a box \(a\le\alpha\le A,\ x\le X\le z\), with optional ratio
strip \([l,h]\), write \(L_-=1+x-2/a,\ L_+=1+z-2/A\).
Then \(L_-\le L/\alpha\le L_+\), and
\[
 \frac{3}{1+(1-2/A)/x}<Q,\quad s<Q<
 s+1-\frac{s(s+1)}{A L_+},\quad
 Q<\frac{A}{2(1+(1-2/a)/z)+D_0}.
\]
The first two use \(E>3b\) and the canonical layer. The last uses
\(Q\le\alpha b/(2L+D)\), strict \(D>D_0b\) and
\(L/b\ge1+(1-2/a)/z\). Hence the script's bounds \(Q_0\le Q\le q\)
are conservative. **Empty-box test:** if \(Q_0\ge q\), equality cannot
hide an actual format: either at least one active bound is strict,
or both active bounds are strip endpoints \(l<h\).
Also \(2s+1>A\) is empty. The width check upper-bounds
\((Y/L)(Y+2W)\) by \((q-s)((q-s)AL_++2W)\).
The folded branch ensures \(b\ge\alpha^2,\ Q\le\alpha/4\),
and \(\alpha\ge48\), the cited FOLDED_CROSSES scope.

## 2. Scalar substitution and inherited geometry

- \(1+(1-1/a)/z\le L/(b-1)\le \Gamma:=1+1/x\).
  The reverse ratio has bounds \(1+x\) and \(1+z+(z-1)/(a-1)\).
  Thus \(q\Gamma\) bounds \(E/(b-1)\) and its ceiling \(K\)
  bounds the actual column ceiling, including \(\lceil E/b\rceil\).
  Writing \(E+\theta=\alpha bL/(L+c)\), \(0\le\theta<1\), both
  caps on xi bound \(\xi_*=(E+\theta)/(\alpha b)\);
  \(\xi_*/(1-2\xi_*)=L/D\). If the cap is at least \(1/2\) the
  routine makes no transformed comparison. Otherwise the monotone
  transform gives a valid upper \(\eta\).
- In BALANCED_HESSIAN §2 / EXACT_CONTACT_FLAG §3 the upper contact
  scalar \(C\) uses \(1/Q\le1/Q_0,\ 1-1/Q\le1-1/q\),
  \(b-1\ge ax-1,\ L\ge aL_-\). The lower \(p\) is used for growth
  only with \(G=pQ_0-1>0\); division by the upper denominator is
  then valid. The loss-free gate \(m/\alpha\le M<x-(K-1)/a\)
  implies \(m\le b-1-K_{\rm actual}+2\).
- For balanced blocks write \(v=E/B,\ d=\lceil v/2\rceil\).
  Normalized block sizes lie between \(v/d-1/B\) and
  \(\min(2,v/d+1/B)\). If \(v\in[l,h]\), \(d_0=\lceil l/2\rceil\),
  then \(v/d\ge l/d_0\) for \(d=d_0\); otherwise
  \(v/d>2(d-1)/d\ge2d_0/(d_0+1)\).
  This verifies the script's bounds on \(\tau\) and \(kB/u_i\)
  in BALANCED_HESSIAN (B), in either orientation. In the projection
  search the initial upper cap on the complement comes from the
  fractional-arm bound on projection rank; it need not bound
  \(\dim(S\cap U_i)/m\). Each accepted candidate independently
  bounds that last ratio by (B), hence gives another valid
  projection bound. No assumption of optimal or monotone bisection
  output is needed.
- Nodal tests use \(V=\lfloor Q_0\rfloor+1\le\lfloor r/c\rfloor+1\)
  because \(rL\ge cE\). The \(t\) groups have at least two nodes
  each. The caps on \(\beta=c/b-1\) follow from
  \(\beta=\alpha/(Q+\theta/L)-L/b-1\).
  The values \(N_1,C_0\) upper-bound the counterparts in
  LINEAR_MIXED (7); the concavity endpoint at \(b\) gives
  \((t-1-\beta)b\). Its comparisons give \(u<U\).
  Then \(m\le L-z_1\) and \(k-z_1\le N_1k/r\), with
  \(r/b\ge a-q\Gamma>0\), give the implemented \(m/\alpha\) bound.
- For exact submersion, the checked root inequality
  \(t(1+(1-t)/x)<r_*\), \(0<t<1\), gives
  \(t\alpha(\alpha+b-t\alpha)<R_0\). In the reduced sizes
  \((\alpha-1,b-1)\) it also entails \(t\alpha<\alpha-1\):
  otherwise the full-size expression is at least
  \((\alpha-1)(b+1)>(\alpha-1)(b-1)>R_0\).
  Thus it brackets the increasing root in both old-pair problems,
  and SIXTYFIVE §1 yields submersion up to integer \(e\le t\alpha\).
  The compressed gates are BALANCED_HESSIAN §§3–4 and SIXTYFIVE §1.
  For the submersion exit \(e_0=\lfloor(h/G)m\rfloor+1\) and
  \(t_0=\lceil(H+e_0)/m\rceil\le h+h/G+2\), so \(e_0g>Hw\).
  The script's second old-count bound is valid on \(r-t_0\) points.
  The three successful final inequalities imply \(e_0/\alpha<t\)
  (here \(t\) is the second checked root approximation),
  \(m+t_0<b,\ t_0<\alpha\), respectively.
  Apply the selected-count variation of FIRST_1000 §1 and
  genuine auxiliary submersion, rather than an abstract rank count.

## 3. Implication of the mixed comparison

Use \(u=0\) or \(2\), \(k_*=0\) or \((x-1)/2\),
\(k=\lceil k_*\alpha\rceil\), and
\(\rho=\lceil(\alpha-u-h)m+k_*\alpha\rceil\).
Then \(H+\rho\le(\alpha-u)m+k\) by integrality.
In the long case \(\alpha-2+2(k-1)<b\) from \(X\ge x\),
and \(N=r-\alpha+2-k\ge b\) from \(r>\alpha b/2\) and
\(k<(b-\alpha)/2+1\). Since \(M\le x-1\) implies \(m\le b-\alpha\),
TORUS §1.1 or FORTYEIGHT §2 applies, respectively. The latter needs
the corrected stationary Fourier input. The stored bounds satisfy
\(n_*\le N/\alpha^2\), \(\rho_*\ge\rho/\alpha^2\),
\(U_*\ge P_* /(b\rho)\). The ceiling costs at most \(1/a^2\).
The quotient of contact/selected counts uses monotonicity of
\(h v/((a-u-h)v+k_*)\) for \(v=m/\alpha\le M\). Thus
\(n_*\ge2\rho_*\) certifies \(N\ge2\rho\).

The product count is inclusion–exclusion on \(n\) ordered integers
in \(0,\dots,q_0-1\) with total \(\le a-1\): at each excluded
position subtract \(q_0\), then apply stars-and-bars. Here
\(q_0\le\lfloor E/b\rfloor\) and \(a\le\alpha\).
When the final test succeeds \(T_0>0\), so the used lower
bracket for the surviving term is positive. Then
\(T_*/\alpha^2\ge T_0\), \(nK_*H/(b\alpha^2)\le A_0\),
and \(\pi\ge\pi_0>0\) by the union bound. In \(T_0\) the debit
\(nN/(b\alpha^2)\) is bounded by \(n/a\).
With \(d^n=(1-\epsilon)\pi_0T_0/\rho_*\) we have
\(\pi T_*-d^n\rho\ge\epsilon\pi T_0\alpha^2>0\).
FORTYEIGHT §3 therefore gives
\(d(1-A_0/(\epsilon T_0))\le U_*\), precisely contradicted by
the final strict rational comparison. This uses the uniform
bound with correlated cuts and not independence of selected cuts.

**Verification boundary.** These implications, the common box cover,
and the replay PASS are distinct from proving their imported
geometric inputs. In particular this audit does not independently
re-establish FORTYEIGHT §1's transport or the conormal flag
identities. No additional gap was identified in this numerical
interface; this is not an independent certificate of all H3.
