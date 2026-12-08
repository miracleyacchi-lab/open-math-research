# Late source update: shared-normal chart

2026-12-08 JST. This note supplements the start-snapshot chart audit.
CHART_AUDIT.md and its original audit scope are unchanged.

## Source and read scope

The late source is
[shared-normal-chart/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/1a4e3f8ee8dc7fbec8073fb307274ac83c5fa0fc/Friedland/Research/2026-12-08/shared-normal-chart/PROOF.md),
read at commit 1a4e3f8ee8dc7fbec8073fb307274ac83c5fa0fc, Git blob
da20ed68df95b841f42b60a3c6034b35512632c3. An unchanged copy is saved as
sources/SHARED_NORMAL_CHART_PROOF.md; SOURCE_PROVENANCE.json records its
verified Git blob, SHA256 and byte length.

I read the full statement, construction, proof, conditional composition and
limitations. I checked the definitions and its relationship to the earlier
chart statements. This is a late source-and-scope comparison, not a second
independent reproof of every step. Its verifier and reported numerical
checks were not executed by this reviewer; none of its historical counts
are added to MIXED_AUDIT_CHECKS.json.

## New chart statement

In the same fixed-generic-pair setting, let

\[
d=p+q,\quad p,q,k\ge1,\quad w\ge2,\quad
t=dw-q,\quad \dim B=k+w,\quad h=w-1.
\]

For the image dimension \(I\) of the projected-normal map, the new source
proves the bounds

\[
\max\!\left\{
 \min(kw,p\min(q,h)),
 \min(kw,q\min(p,k,h))
\right\}
\le I\le \min(kw,qp,(t-w)(w-1)).
\]

In particular,

\[
\boxed{\min(p,q)\le w-1\quad\Longrightarrow\quad I=\min(kw,qp).}
\]

Thus dominance in that regime is equivalent to \(kw\ge qp\). The proof uses
one explicit common actual rank-one annihilator basis. One chart combines
root-specific lifts with Hall–Rado independent representatives; the other
uses shared normal basis vectors and Vandermonde lift assignments. It
does not replace normal entries by independently chosen abstract entries.

This enlarges the previously established exact regimes beyond \(q=1\).
The previous exact \(w=2\) formula is retained; the new source does not
contradict or replace its nondominance result for \(q\ge3,p\ge2\).
The complementary region \(p,q\ge w\) is not generally settled by this
source. Therefore the original audit's statement that general
\(w\ge3,q\ge2\) was not proved must be read at its explicitly recorded
start snapshot, with this later exact subregion now added.

## Effect on the current continuation

The source composes its new gate with the existing marked/free pooling
theorem only when the marked-only floor/ceiling premise holds and marked
long columns are independent, in particular \(c\ge t\). It gives an
associated rectangular family relative to the older chart gates, while
explicitly avoiding a claim of new-to-all-project or literature coverage.

It does not prove the dependent-marked-column case \(t>c\), the joint
mixed long-arm independence condition, or the whole assigned square
parent. Accordingly:

- the actual dependent-column relative criteria and method barriers in
  ACTUAL_MIXED_RELATIVE_POSITION.md remain applicable;
- the start-snapshot projective-pencil audit remains a valid audit of its
  pinned source;
- the current tail proof and its reviews are unaffected, because they use
  the actual head detectors, unrestricted-core openness transfer and
  reconstruction, rather than this auxiliary chart theorem.

No additional original-square coverage is attributed to this late source
comparison.
