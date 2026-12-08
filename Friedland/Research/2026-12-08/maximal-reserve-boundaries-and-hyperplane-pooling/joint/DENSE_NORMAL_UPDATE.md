# Concurrent dense-normal update and correction of the historical comparison

2026-12-08 JST. Read at main
`004b32a37e1d3d1fd5bd98fedc8a6775518f9289`, following the new ledger entry
reported at blob `abc02f3fccb7596a2e961816614f105711194afe`.

## Main conclusion: the endpoint is already covered by a stronger old theorem

The fixed `HYPERPLANE_NORMAL_POOLING.md` is a valid alternative proof of a
restricted endpoint theorem, but **none of its parameter coverage is new
relative to the full preceding repository history**. In particular its free
column restrictions are unnecessary for the endpoint's already established
status. The original comparison against F062's `h|d` condition was only a
comparison with that particular theorem and did not establish a gap in all
earlier work.

The decisive earlier source is **2026-12-03 normal-restriction, Theorem 3**,
Git blob `23e1d2b01cc3d0f77e35ac6c940292ed0c7a555d`, copied unchanged as
`sources/NORMAL_RESTRICTION_PROOF.md`. Its title is "one hyperplane layer,
no rounding for any b>=p". It already establishes exact corank for all
numbers of external columns and every number of additional arms. The
earlier complementary-batches theorem also covers the marked-only endpoint,
since its complementary normal codimension is one, which divides every
first-factor dimension. Complementary-batches explicitly points back to
the full hyperplane theorem for the stronger free-column statement.

The corrected position of this continuation's hyperplane manuscript is
therefore: **an independently reconstructed restricted proof, explicit
actual-factor implementation, and verification record for an already
proved endpoint**. The independently reconstructed equality between the
normal evaluation image and the actual hyperplane is also present in
the earlier proof. It must not be presented as a new geometric insight or
as newly solved tensor formats. Its perfect rectangular corollary likewise
adds no coverage beyond this stronger prior theorem and the usual group
gluing. The boundary-detector theorem developed elsewhere in this
continuation is a separate result and is not affected by this comparison.

The fixed main manuscript and its already issued review have not been
edited. Main manuscript SHA256 remains
`09e6790694583dfaec97c95b914a1a5c9c0410d0a53631c275419abde8b575c0`.
This update records the broader source comparison explicitly.

## Exact translation of every hypothesis and formula

Denote the earlier normal-restriction variables by
\((a_0,b_0,t_0;p_0,q_0)\). Its dummy arms vary the entire factor of
dimension \(t_0\). This continuation uses
\((d,b,c;t,E)\), with first-only arms varying the factor of dimension d.
Permuting the three tensor factors gives the following exact dictionary:

| Earlier normal-restriction notation | This continuation |
|---|---|
| \(a_0\) | \(b\) |
| \(b_0\) | \(c\) |
| \(t_0\) | \(d\) |
| marked count \(p_0\) | \(t\) |
| dummy count \(q_0\) | \(E\) |
| normal dimension \(h_0=t_0-1\) | \(d-1\) |
| free normal dimension \(d_0=a_0t_0-p_0\) | \(n=db-t\) |
| unmarked width \(u_0=b_0-p_0\) | \(u=c-t\) |

Theorem 3's assumptions translate to

\[
 b\ge3,\qquad d\ge2,\qquad
 t=(b-2)(d-1)+1,\qquad c\ge t.
\]

Its setup condition \(t_0\le p_0\) holds because
\(t-d=(b-3)(d-1)\ge0\). Its upper condition
\(p_0\le(a_0-1)(t_0-1)\) holds because the difference is \(d-2\ge0\).
Thus all assumptions, including d=2 and b=3 endpoints, match.

The earlier total conormal count translates to

\[
 D=p_0h_0+d_0u_0=t(d-1)+(db-t)(c-t).
\]

Consequently that theorem already gives

\[
 \boxed{
 f_d(b,c,t,E)
 =[t(d-1)+(2d+b-3)(c-t)-dE]_+
 }
\]

for **every** \(d\ge2,b\ge3,c\ge t,E\ge0\), with no divisibility
condition and no free-plane dominance gate.

The earlier proof's carry argument was checked directly. First kill full
batches of external dimensions. A prospective external probe embeds its
remaining r_E-dimensional kernel in the common target. Marked normal
evaluations are the actual hyperplanes annihilating the marked vectors.
Choose an incomplete equality group whose marked vectors have maximal
restriction rank on that external image, using their spanning property;
fill all other equality groups to size d. This makes the two remainder
images have their maximal possible sum dimension. One actual mixed probe,
and when necessary one last pure normal probe, remove the remainder with
the exact budget and optimal prefixes. This directly handles the shared
remainder without full Grassmann dominance. It is mathematically stronger
at this endpoint than the fixed continuation proof.

## What the new dense chart does prove

The new concurrent source `dense-normal-plane/PROOF.md`, blob
`25bf7a18662723ce68217d404f7cb1deaf2a7561`, supplies a valid sufficient
condition for a different, general auxiliary assertion. For

\[
 b=k+w,\qquad0<q<d,\qquad w-1\ge q,
 \qquad k(w-1)\ge q(d-q),\qquad t=dw-q,
\]

the actual free-column evaluation-plane map from \(\operatorname{Gr}(k,B)\)
to \(\operatorname{Gr}(q,A^*)\) is dominant. This can replace the earlier
chart's condition \(k\ge d-q\) in appropriate general marked-normal
problems. The source also composes either chart with **any** exact
marked-only floor/ceiling threshold theorem. Its broader assertion is not
limited to the hyperplane endpoint.

I checked the complete differential construction. The selected cells
\(j(\alpha,p)=1+(((p-q)q+\alpha)\bmod(w-1))\) are distinct as alpha
varies for a fixed p. Each slot has at most k different p's by the capacity
condition. The displayed rank-one replacements annihilate every stated
normal: their +1 and -1 contributions cancel, and each replacement has
its unique selected-cell pivot. Together with the retained coordinate
pairs they give exactly dw-q independent actual rank-one pairs. Only
the retained cells \(e_p\otimes f_0\) are lifted into Y0.

Differentiating their actual equations gives the target-coordinate entries
\(S_{j(\alpha,p),:}a_p\). For each slot j these are at most k
Vandermonde evaluations at distinct p's, hence independent. Different
slots use disjoint rows of S. The differential therefore has exactly the
required full rank q(d-q), and the stated generic and common-pair product
dominance follows from nonzero pivots and minors over C. No abstract
independence of normal entries is being assumed.

For reference only, in the fixed endpoint manuscript write
\(b-3=\ell d+q\). Then \(k=\ell+2\) and
\(w-1=\ell(d-1)+q\), so the new chart would replace its sufficient gate
by

\[
 (\ell+2)(\ell(d-1)+q)\ge q(d-q).
\]

This is an immediate extension **relative to that restricted proof only**.
It is not additional endpoint coverage, because the older Theorem 3
already covers every u without either gate. The new concurrent source
also retains the independent marked-column condition t<=c and does not
resolve the original square group's dependent-column mixed-arm problem.

## The q>1 derivative reshape correction and the present checks

The corrected concurrent `verify.py`, blob
`660abb5b024fc057225c43e36915afda2efb1d1c`, was read in full. Its RHS
matrices are concatenated in the order

\[
 (\text{S variable }(j,l),\ \text{normal index }\alpha).
\]

After solving the normalized derivative equations, the correct array
interpretation is `(d,w,w*k,q)`, followed by selecting f_0 and outside
first rows, transposing to `(outside-row,alpha,S-variable)`, and flattening
the first two axes. This is the corrected implementation. It also checks
entrywise equality with the separately constructed slot/Vandermonde
derivative before testing rank, so the q-index ordering is not inferred
from rank alone.

**That derivative RHS reshape is not used anywhere in this continuation's
hyperplane pooling verifier.** The latter reconstructs actual normal
nullspaces and evaluates them by
`forms.reshape(d,b,-1)` followed by
`einsum('abh,b->ah',...,y)`. Here the only last index is the basis-column
index of actual forms; there is no S-variable index to interchange with
it. The independent literal tensor-derivative checker does not use that
reshape at all. The boundary finite-base and literal controls likewise do
not construct or reshape any free-plane differential RHS. Their provenance
and equations are independent of the corrected concurrent derivative code.

Accordingly the discovered reshape correction does not invalidate the
reported 46 hyperplane systems/650 reduced prefixes, 10 literal systems/
100 literal prefixes, or the complementary boundary literal controls.
No old suite was rerun merely because an unrelated verifier had an index
bug. This is a code-path audit; I did not replay the concurrent source's
48 differential charts or its 406 prefix checks and do not claim to have
done so.

The four newly read source copies are unchanged and pinned separately in
`DENSE_NORMAL_SOURCE_MANIFEST.json`. Earlier proof/review hashes and
verification evidence remain unchanged. The original assigned parent
remains OPEN.
