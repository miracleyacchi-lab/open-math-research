# Superquadratic first layer: exact movement and long pure-arm rounding

**M.** Fix 0<ε<1 and 0<η<1. For all sufficiently large a depending only on these constants, the full original H3 tangent rank holds under the strict dimensions and
  a²/2 ≤ b ≤ a^(3−ε),  0<d=E−L<L,  b≥a+d,
  τ(2−1/(1+τ/β))≤1−η,     τ=d/a², β=b/a².
In particular for a²≤b≤a^(3−ε) this proves all 0<d≤2a²/3. This is an actual all-rank result in the stated first-layer strip, not a result for all d or all c. The base argument combines actual long pure-arm interpolation, exact radial correction, and the pinned aggregate frame shadow. The extra numerical gain from retaining the exact ratios is recorded below.

Write \(N=ab\), \(A=a-1\), \(B=b-1\), \(Y=d/L\), \(Q=E/L=1+Y\). We may assume \(d\ge a/2\): for smaller \(d\), the pinned all-\(d\) axis-sum theorem or the whole \(d\le9\) layer results apply, since \(a+b\ge .5a^2>d^2-2d+2\).

## 1. Long pure-arm input makes the actual first projection large

Assume generic defect. Use the notation \(p,w,s,j,H,m,n=\dim\pi_1 J_i\), \(S=\sum J_i\), and \(u=H-m\) of HIGHER_FRAMES. Since \(Q<2\) and \(E=\lfloor NL/(L+c)\rfloor\), rounding gives \(c/L>N/(E+1)-1>E/L\) for large \(a\), so \(p<c\). Thus \(H=E-p\), \(w>0\), \(m>0\); the exact non-full-support movement bounds are
\[
 u<C_*Ym,\quad s=d-u+j,\quad s>Yw/C_*,\quad C_*=\frac{c}{c-L}.
\]
The floor estimate gives C_*−1<ξ/(1−2ξ) with ξ=(E+1)/N. Uniformly here a(C_*−1)≤Q+O(1/a), C_*<1.01, H<2.02m. 

Use LONG_PURE_ARM.md with s'=a−2, Z=a−1+d, e=ceil(s'B/Z), t=e+s', with B=b−1. Its gate e≥s' holds by b≥a+d. Its t≤b gate follows from b(1+d)≥(a−2)(a−2+d): equivalently (b−a+2)d+b≥(a−2)², true for b≥a²/2,d≥a/2 and a large. The label budget t≤r holds since r>b; tB≤eE is exactly s'B≤eZ. We obtain t(m−n)≤eH and thus
  n/m ≥ F(e/s'),   F(z)=(1−C_*Yz)/(1+z).
At z₀=B/Z and C_*=1, the exact value is A/L. Restoring movement and rounding z₀ up by at most 1/s', the first loss is exactly (C_*−1)Y B/E; the next is at most (1+C_*Y) Z²/[(a−2) E²]. Unlike a cruder estimate, retain both factors E in this formula. Multiplying by b/a, the movement loss is at most τ+O(1/a) because a(C_*−1)≤Q+O(1/a) and B/E=(1+O(1/a))/(Q). The rounding loss is at most τ²/[β(1+τ/β)]+O(1/a) because 1+C_*Y≤Q+O(1/a), E=Q L, b/L=1+O(1/a), and Q=1+τ/β+O(1/a). All errors are uniform: β≥1/2, 0<τ≤1, Q≤2. The baseline A/L=(a/b)(1+O(1/a)). The theorem's margin therefore gives, for large a,
  n/m ≥ (η/2)(a/b).                                             (1)

## 2. Large contacts: actual small-frame incidence and arbitrary-degree shadows

Suppose \(m\ge .1\sqrt N\). By (1), n≥(η/20)a^(ε/2). Set \(s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)\) and take a general \(s_0\)-plane \(U\subset P_i\). Here \(b\ge .5a^2\), \(d\le a^2\), hence \(R=r-1=AB-d>.99AB\) for large \(a\), and \((A-.99A)(B-.99A)>d\). All the actual small-frame evaluation and frame rank incidence conditions of HIGHER_FRAMES apply: they use these inequalities and the truncations defining \(s_0\), not the earlier upper bound \(b\le .8a^2/Q\). In detail, each nonzero form in \(K_i\) has rank \(>.99 A\). If at one old first mark some member of \(U\) were killed generically, it would happen at all old marks by permutation symmetry; the incidence through first marks then costs \(>.99 AR\), but the \(s_0 AB\) frame parameters and the \((s_0-1)R\) witness parameters contribute less than that. Once first evaluation is injective, the old second mark costs \(s_0\) conditions. For \(h_0=\dim\langle G^tv:G\in U,\ v\in \pi_1J_i\rangle\), the rank cost on that frame is \((s_0n-h_0)(B-h_0)\), giving
\[
 (s_0n-h_0)(B-h_0)\le s_0(d-s_0)+n(A-n).
\]
Since \(s_0n\le B/2\) and \(n\to\infty\), \(2d/(nB)+2A/(s_0B)<.05\), so \(h_0>.95s_0n\).

Choose an integer \(z>8/\varepsilon\). In each of the normalized frame components with at least \(n/2\) independent first leading variables, the binomial requirement of the aggregate-shadow proof holds at degree \(z\): \(((\eta/40)a^{\varepsilon/2})^z/z!>a^4\ge N\) for large \(a\). Apply that exact proof with \(z\) in place of \(40\): the chosen components carry more than \(.45s_0n\) variables altogether, and the lex-shadow growth is at least the chosen variable count divided by \(z+1\), times the radial-germ dimension. The genuine radial lower dimension \(r+H\) and non-full-support upper bound \(rs+pH\) therefore yield
\[
 \frac{.45}{z+1}s_0 n r\le wH .
\]
But \(s>Yw/C_*\ge (a/2)w/(1.01L)\), and the other two quantities in the minimum defining \(s_0\) exceed \(.2a\) for large \(a\). Thus \(s_0\ge .2 a\, w/L\), since \(w\le L\). Cancel wm and use (1) to get
  2.02 > [.045η/(z+1)] a² r/(bL) > [.044η/(z+1)] a³/b ≥ [.044η/(z+1)] a^ε.
The middle inequality uses \(r>.99N\), \(L<1.01b\). This contradicts sufficiently large \(a\).

## 3. Small contacts: genuine long selection and sequential incidence

Now \(m<.1\sqrt N\). If \(u=0\), the nonzero common projected tangent is excluded by COMMON_TANGENT (here \(r>5L+11\)). Otherwise \(u+1\le2u\), \(m/L=O(a^{-1/2})\) uniformly, and \(s\ge d-u>.99d\) for large \(a\). Hence
\[
 t_*=\left\lfloor \frac{(u+1)p}{s}\right\rfloor+1
 < 2(1.01)(2)m/.99+1<.42\sqrt N.
\]
In particular \(2t_*<b\), \(r-t_*>b\); by (1), \(n>0\). The genuine long selection with the exact radial correction in LONG_RADIAL therefore gives a nonzero symmetric outside coefficient tuple of span dimension \(e_*\le t_*\), for \(R_0=r-t_*\) generic old pairs. In its sequential estimate take \(q=f+z_{\rm inc}\le e_*+a<.43\sqrt N\). Since \(N-R_0=E+t_*=O(b)\) uniformly, the rank-stratum argument gives \(k'>.99a\) for all sufficiently large \(a\); in fact \((a-.99a)(b-.99a)>E+t_*\). Then \(M=\sum_{i=1}^a\min(i-1,k')>.49a^2\), \(b-2q>.98b\), and \(E+t_*+a<2.03b\). The left side of the sequential inequality exceeds \(.48a^2b\) (for large \(a\), \(b-2q>.99b\) as needed for that product), whereas the right side is at most
\[
 (2.03b)(.43\sqrt N)+a(.42\sqrt N)^2/4
 <a^2b\Big(.873\sqrt{b/a^3}+.045\Big)
 \le a^2b(.873a^{-\varepsilon/2}+.045).
\]
Again a contradiction. A nonzero original full tangent minor has degree at most \(2abc\); interpolation in the coordinatewise integer grid \(0,\ldots,2abc\) gives the required integer witness.

## Dependencies and remaining scope

Pinned main 3f1cefdbae8fcaaf8eb7d636e56b7bb58f1d4fd7, under Friedland/Workstreams/RECT-H3/2026-12-15/: high-aspect-coefficient-one-and-zero-cut/HIGHER_FRAMES.md (blob 65ecd4b57f45eb6265a9413b8635ee4629fdb099); full-first-layer-and-aggregate-frame-shadow/AGGREGATE_SHADOW.md (4354f641914304dc23f201efa66dfaad152490fd); linear-50-and-global-negative-packets/LONG_RADIAL.md; bounded-gale-closure-and-extended-negative-routing/EXACT_RADIAL_KERNEL.md; diagonal-threshold-and-larger-defect-free-band/COMMON_TANGENT.md; normal-eight-nine-and-coupled-cauchy-modules/AXIS_SUM.md. The new long pure interpolation is in LONG_PURE_ARM.md of this bundle. No assumption of independent random own normal spaces is made. No finite experiment or Lean check is used. No unrestricted \(d,b,a\), noncontained Gale exclusion outside this strip, or GitHub write is claimed.
