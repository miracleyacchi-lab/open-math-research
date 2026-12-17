# NEAR_DIAGONAL: the single partial donor needs no augmented test

Scope: the \(D\ge0\) four-consecutive-owner branch of NEAR_DIAGONAL, and only its unsplit donors. Assume that theorem's preceding rounding, width and cyclic budget conclusions. Use its \(M_i=m+u_i,\ K_g=b-m-u_g,\ D=2m-b,\ d_i=D+u_i+u_{i+1}\) for a single full edge \(i\to i+1\). The partial edges are \(i\to i+3\) cyclically. In particular for each target \(g\) only \(i=g-3\) can contribute partial derivatives, regardless of how many ordinary sources remain. Distinctness of \(i,i+1,g-1,g\) holds even at \(a=4\).

## 1. Reduced local input

Put \(M=M_i,\ K=K_g,\ d=d_i,\ v=u_g\). The exact identities are
\[
 M-K=D+u_i+v,\qquad
 (M-K)-d=v-u_{i+1}\in\{-1,0,1\}.
\]
The width hypothesis yields \(D+2\le b-m-2\); thus \(d\le K-1\). More precisely the possibilities are:

* \(d=0\), or zero receiver deficit: only ordinary completion is required; no local derivative theorem.
* \(M>K,\ 1\le d\le K-2,\ v\ge u_{i+1}\): wide original rank by G49A/G50A, since \(M\ge K+d\).
* \(M>K,\ 1\le d\le K-2,\ v=0,\ u_{i+1}=1\): narrow original rank at \(M=K+d-1\); consequently \(d\ge2\). Use G52A for \(d\ge4\) and its full-evaluation \(d=2,3\) corollary. This is valid at **every actual** third length \(\ell_g\), for both zero and nonzero remainder. At the integral boundary \(K\mid d^2-1\), there is no \(d=2\) case with \(K\ge d+2\); for \(d=3\) only \(K=8,\ M=10\), giving the exact length-five original bin with bins of size 10 and no split cuts. The generic fractional narrow theorem is used only for its original rows, not its augmented part.
* \(d=K-1,\ M>K\): the residual spans all \(K\) directions at each evaluation in the original rows. Indeed take partial slopes equal to full slopes, so the derivative images are the projected \(W\) modulo the ordinary choice. In the usual common-functional model \(D_0=Y(W)\) has dimension \(K-1\) and generic ordinary \(Y_i\) completes it. The equality is also the easy case stated in SPLIT_GLOBAL §6.
* \(M=K,\ d>0\): the identities force \(D=u_i=v=0,\ u_{i+1}=1,\ d=1\). This is the separate split-color branch, **not** included here. The \(D=-1\) odd first-gap branch is also separate.

## 2. Proof at the entire receiver, no slots to pool

Fix \(g\) and generic raw quotient maps \(P_j\). The own and incoming head vectors leave the residual space of dimension \(K\ell_g\) from SPLIT_GLOBAL §2. Let \(N\) be the number of its exterior labels. If there is an active unsplit donor, its \(M\) ordinary and \(Md\) derivative rows have rank \(\min(K\ell_g,M(d+1))\) **at length \(\ell_g\)** by the original rank theorem, not the private-length test. The model witness is realized with true basis and third values at a common-functional specialization for that single donor; G50B needs only the one full receiver. Passing to generic fixed \(P\) requires only that the original minor is nonzero on the special fibre: clear its chart denominators and take a nonzero coefficient in vertical variables, thereby obtaining a nonempty base open, as in SPLIT_GLOBAL §3. If the original rank saturates the ambient space stop. If there is no active donor take all exterior labels as ordinary and start with the zero span.

Otherwise all \(N-M\) remaining exterior labels give ordinary products. At fixed quotient maps, each sender has \(M_h\ge K\) and \(P_g|_{U_h}\) onto generically. Every array of projected columns lifts to some array in \(U_h\); independent bases form a nonempty open in this array space. Hence the image of the independent-basis arrays is dense in the independent affine projected-column parameter space. Exterior third vectors vary freely after their receiver projection. Ordinary products may therefore be added successively until the residual is filled: decomposable vectors span \(V_g\otimes(C/\langle Z_g,Z_{g-1}\rangle)\), and nonvanishing of the resulting minor intersects the independent-basis open. This also holds if an ordinary sender is the active donor's full successor: its kernel **subspace** \(U_{i+1}\) remains fixed, so changing its basis changes neither \(P_{i+1}\) nor the original active kernel rows. Distinctness from the two head lists ensures no exterior third freedom is spent on the heads.

The live receiver rank is thus at least \(\min(K\ell_g,N+Md)\), which is full by the verified four-owner budget. No residual flag is compared with another residual flag. In particular **no G51D diagnostic, private projection, augmented test, shared last slot or fractional pooling enters this unsplit proof**. Small diagnostics in a cited proof of an original-rank lemma are not counted as tangent generators; the terminal handoff here uses only the original rank conclusion.

Every receiver witness gives a nonzero minor on the common irreducible actual family, not a globally fixed set of local specializations. Thus one intersects the opens, also including the separately verified square split branch (disjoint receiver type; its coefficient extraction remains required). SPLIT_GLOBAL §2's literal divided columns yield actual tangents after perturbation reversal. This audit neither treats the odd first-gap split case as unsplit nor claims that augmentation can be dropped when more than one partial donor goes to the same receiver.
