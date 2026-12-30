# Even-only nested partial profile: explicit arithmetic-only sufficient gate

This is a direct constructive corollary of the actual nested partial mixed profile theorem AOP-TwoMacro-NestedPartialMixedGroups-ActualProfileRank-StructuralAddendum. It removes the need for a separate literal slot-record search in a broad arithmetic region. It is not a proof that these inequalities hold universally.

Use P≤Q, A=P−1,B=Q−1, C≥2, L=ceil(CPQ/(P+Q)), D=CPQ−(L−1)(P+Q)≥C; for EACH λ=L or L−1 test the following. Pick u,v≥0,u+v=C−1, H0=λ−1−uB≥0,G0=λ−1−vA≥0. Pick integer r≥0 with 2r≤C−1 and S=λ−A r≥0. Let s=floor(S/B), n=S−s B, s1=s+1 if n>0 and s1=s otherwise. Define
 h_R=C−1−2r,
 hmax=C−1−2s,
 hmin=C−1−2s1.
Require h_R≤H0, 0≤hmin≤hmax≤Graw=G0, G0−hmin≤A.
Choose low-row mixed residual capacities all 2r, hence high test count h_R. Choose n low-col mixed source cells with residual2s1, the others 2s, hence actual high-test counts hmin/hmax; assign nested first h_i external low-col groups after baseline. This makes all residual mixed dimensions even, sum in each uniform pair of low row and low col total
  A(2r)+B(2s)+2n=2λ.
Therefore signed high-target demand automatically correct in both signs: X−N=C−D_λ, lower≥0, upper≤0; the scalar HH per-row target counts l_i=G0−h_i≤A from the explicit gate. Both actual LL target rows must be filled and all residual mixed source slots allocated (perfect residual), even if HH high target count has surplus/deficit.

Set R=A r,S=λ−R. Number of exclusive LL target cells row-side R, col-side S; NO singletons at all. Forbidden offsets count F_R=hmax for row side, F_C=h_R for col side. Free offsets count f_R=G0+1−hmax, f_C=H0+1−h_R (both≥1). Private baseline capacity v groups per low-row mixed source, u per low-col source. Number of assigned exclusive offsets forced to be non-private/nonbaseline is at least
 e_R=A max(0,r−v),
 e_C=(B−n) max(0,s−u)+n max(0,s1−u).
Require either (case row owns own offset0)
  R≥F_C+1, S≥F_R,
  max(1,e_R)≤f_R, e_C+1≤f_C,
or (case column owns offset0)
  R≥F_C, S≥F_R+1,
  e_R+1≤f_R, max(1,e_C)≤f_C.
These explicit finite arithmetic conditions suffice for the exact physical rank certificate, with no other packing search. Proof:

Partition λ cyclic offsets into R wholly row-owned, S wholly col-owned, assign offset0 to selected side. Choose F_C distinct forbidden col-side offsets inside row-owned offsets excluding0, and F_R row-forbidden inside col-owned excluding0, possible by displayed inequalities. They are disjoint. Within each low row give each of A mixed sources r distinct row-owned offsets, exclusive two slots; within each low col give n sources s1 and remaining B−n sources s exclusive col-owned offsets. This uses all target rows and all source slots. Arrange offset0, on its selected side, among some source's excess (over its private baseline budget) if any excess exists; else use any source. Mark as free every excess target offset beyond v per row-source / u per col-source, exactly e_R/e_C minimum. Also mark offset0 free on both sides: if selected side excess already includes0 no extra free needed; if not, at most one extra free, captured by max(1,e). On the opposite side offset0 unowned consumes one additional free, captured by e+1. The free quota conditions then allow filling out each actual free-offset set (to f_R/f_C) by arbitrary additional allowed offsets (not forbidden). For remaining row-side allowed offsets NOT free (vA many), assign each row-owned exclusive offset to its actual source j, at most v by construction; fill each source's unused private slots from offsets not row-owned. Exactly fills total vA labels. Column symmetric. These are literal valid private baseline assignments, none at0 or forbidden. No same-side or opposite-side singleton complications. This is precisely the private LL slot gate of the actual structural theorem.

Apply that theorem to both λ values once arithmetic picks found. It proves all actual ranks for t≥L for every fixed actual core with these literal M,C and slopes P,Q under this gate. It does NOT require h_i group counts uniform; n cells use two fewer mixed high tests than others, actual nested lists ensure forbidden count only hmax. Physical rank proof uses true HH tree local surjections, groupwise/partial mixed test actual ranks and permitted LL slots, all already detailed independently of arithmetic choices. No empirical extrapolation.

Diagnostic only (not a theorem or coverage estimate): brute arithmetic choices of u,r for C≥5,P,Q≤120 show many successes, but failures remain at smaller C and skew ratios. C≥17 had no failure in that bounded diagnostic; this is not used to infer a universal dimension threshold. The genuine remaining tasks are symbolic existence at arbitrary sizes (including cases where even-only fails and singleton packing needed) and D<C cross-packet beyond the accepted finite C4 chain exception.
