# One-column residuals and shifted nonintegral density charts

Build WideMatrixTail30 after WideFrames29; then WideShift31 after both
WideMatrixTail30 and WideBackFinal30. Lean 4.33.1 compilation with
warnings as errors and axiom auditing is recorded in pack31.log.

For arbitrary a,c and t≤a, matrix_tail constructs the actual tangent span
NatRealized a 1 c t x ((a−t)*(c−(x+t))) 0. The proof peels one genuine
owner at a time and exactly pays the remaining matrix rectangle. The
Piece.add gluing uses one actual B arm from every outside label; unused
labels are restored as full labels by Piece.close.

For 13≤a≤24, grid_of_shift proves GridSpan a b c R whenever integers
q,p,n,d,s satisfy q=2 or 3, q<p, p+3q<qa, p mod q ≠0,
start30(q,p)≤qn, b=qn+d, s≤a, pn+sd≤R,
(qa−p)c≤p(a−2)+qR and either d=0 or s+(a−s)(C−s)≤R,
where C=floor((p(a−2)+qR)/(qa−p)), subtraction is natural and
start30 is 300 for q=3,p≤5 and 65 otherwise.
These are only arithmetic hypotheses; neither b∣qR nor q∣b is needed.
Theorem wide_shift accepts either orientation at the official critical rank.
No proof of completeness of these arithmetic gates is asserted.
