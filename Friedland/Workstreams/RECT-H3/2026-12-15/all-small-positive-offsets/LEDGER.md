# G16–G17: full small positive offsets, 2026-12-15 JST
- M G16 extends clean shared star from weight one to arbitrary weight w subject to direct t-side coordinate witness or small-side rank gate. The latter loses at most max(0,w+2-r) normalized conditions, proven affordable for mixed odd d<=t-1.
- M G17 proves all integers d=1,...,t-1, strict H3 and 128<=t<=a, using t-target pairing by full shared star of weight d, optional mixed odd pair, unmatched star, exact budget, Hall, clean preloads and descending packing. No ordinary t tests are needed at paired t targets. All actual tangent rank and finite-grid conclusions hold by G12/G14 perturbation.
- Combined with G9,G12,G14: ALL integer d from 0 through 2floor(t²/16) at 128<=t<=a. Removes holes 2,3,5, and subsumes G15. If L-2t-1<=2floor(t²/16), whole adjacent interval is covered.
- C: 554 arithmetic, 39 full integer routes, 2,936,832 mixed gate inequalities, 64 local GF1009 normalized matrices. No full tensor matrix, Lean or official submission.
- O: remaining formats outside combined band and other earlier results, low t, larger offsets and negative global allocation. NOT unrestricted H3.
