## Arithmetic bridge: all uncapped reciprocal seeds for a≥1018

**M+C (only finite integer arithmetic, no new tangent-rank computation).** Assume the archived full critical b≤3a theorem. For every strict short-third gap, parity and critical target at a≥1018, either its critical plateau is already present by its largest parity width bmax≤3a, or it has an independent integer-budget seed at an earlier same-parity b≤3a. There is no restriction on J here; any later corank propagation needs its own proven scope.

For each a, δ=a−2−(c−b), parity p choose the largest positive residue Jmax with Jmax Smax<P, in the parity's required class modulo four (if none, there is no unsaturated positive residue). The saturation-by-3a branch is handled exactly as in the previous seed note. At each checked same-parity b compute dimensions c=b+s, S=a+b+c−2, R=ceil(abc/S), σ=RS−abc, r0=(a(b+c−a+2)+Jmax)/4, q=R−r0. Any width with σ≤q gives independent r0 tuple by convexity deletion from known full critical rank. Every smaller unsaturated J in the same residue uses a subset of this independent tuple. Thus only Jmax is tested, not an unverified sample across J. The residual test uses the complete interval 1018≤a<40000, δ≤131; the analytical a≥40000 seed proof handles the tail separately. For δ≥132, use P=aDδ≥132a(a−1) and (P−JS0)>P(4a−4)/(8a−7)>.4999P>64a²≥4S0² at all a≥1018, so the first b0 seed has σ≤q with no enumeration. Both remainders are rigorous.

Exact run output:



# Uncapped exact reciprocal seeds from a≥40,000

**M arithmetic addendum, independent rank input still required.**
Use the known \(b\le3a\) full critical short-third band and the
convexity deletion argument in
the archived reciprocal-start manuscript cited in DEPENDENCIES.md.
For any target \(b>3a\) in the strict short-third regime at
\(a\ge40{,}000\), take its actual critical residue \(J>0\)
in the appropriate parity, with no cap on \(J\).
If the same-parity plateau already reaches a critical point
at \(b_{\max}\le3a\), that is a full seed. Otherwise there
exists \(b_*\le3a\) with the same parity where the literal
\(r_0(b_*)\) tangent spaces are independent. Here \(s,\delta,D,S,P\)
and \(r_0(b)\) have their previous meanings. This does not
assert any propagation theorem above its separately proved cap.

As before, if \(P/S_{\max}\le J\), then \(P/S_{\max}>J-4\) by
the target's own critical membership; use \(b_{\max}\).
Otherwise \(J<P/S_{\max}\). At the earliest parity width
\(b_0\in\{a,a+1\}\), with \(S_0=2b_0+D\), the exact ratio gives
\[
 P-JS_0>P(1-S_0/S_{\max})
 \ \ge\ P\frac{4a-4}{8a-7}
 \ >\ (49,999/100,000)P .
\]
Indeed \(b_{\max}\ge3a-1\), \(b_0\le a+1\), \(D\le2a-5\),
and maximizing the ratio of the two \(S\)'s gives the middle
bound. For \(\delta\ge129\), \(P\ge129a(a-1)\), whereas
for \(65\le\delta\le128\), \(D\ge2a-132>1.996a\), so
\(P>129a^2\). In either case \(P-JS_0>64a^2>4S_0^2\).
Therefore \(q=R(b_0)-r_0(b_0)\ge S_0>\sigma\), and
deletion proves independence directly.

For \(1\le\delta\le64\), \(D=2a-4-\delta\ge2a-68\)
and \(S_{\max}>7.9a\). Take q on the positive-denominator
reciprocal interval
\[
  (8+1/16)/\delta\le P/(4q+J)^2
                        \le(8+3/25)/\delta .
\]
With \(X=P/(4q+J)\) this gives \(4a<X<4.04a\);
positivity of q follows from \(JX/P<4.04/7.9<1\).
The q-length is at least
\[
  \sqrt P\sqrt\delta\,\frac{23/400}{8(8+3/25)^{3/2}}
        >17\delta.
\]
For the strict numerical estimate use
\(\sqrt P\sqrt\delta=\sqrt{aD}\delta>1.4a\delta\),
\((8+3/25)^{3/2}<23.2\), and \(a\ge40{,}000\).
Choose at least 17 consecutive q on an integer progression
of step \(\delta\). For the required \(S_{\rm ref}\) residue,
write \(F(q)=(X-S_{\rm ref})/4\). Then
\(F(q)+8q/\delta\) **decreases** by between \(1/16\)
and \(3/25\) in each step. Its fractional shift
\(8q/\delta\) is constant modulo integers along this
progression. Over 16 steps it crosses a corresponding
shifted integer; at a point exactly at it, or at the
first point below it, one has
\(0\le\lceil F(q)\rceil-F(q)\le3/25\).
Take \(S_*=S_{\rm ref}+4\lceil F(q)\rceil\);
then \(4a<S_*\le4.04a+12/25\), yielding \(b_*\in[a,3a]\)
with the correct parity.

The slack of \(r_0(b_*)+q\) has the two independent bounds
\[
 \frac{q}{4q+J}=\frac14(1-JX/P)>
 \frac14(1-4.04/7.9)=193/1580>3/25,\qquad
 \sigma\le(3/25)P/X<(3/25)\,128a^2/(4a)=3.84a<S_*.
\]
Hence \(0\le\sigma\le q\) and the proposed integer is
indeed critical. Deletion gives the required independent
seed. No assumption \(J\le C a\) was made.
