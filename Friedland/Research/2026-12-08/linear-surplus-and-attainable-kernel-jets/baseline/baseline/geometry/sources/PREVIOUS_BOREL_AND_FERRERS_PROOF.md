# Arbitrary surplus: Borel reduction and adaptive Ferrers detectors

2026-12-07 JST. Independent mathematical audit by `literature_audit`.

**Outcome.** The surplus-three Borel argument generalizes to every positive surplus `d`. The stronger adaptive assignment proposed by the root agent is legitimate: the reserved pure-tail powers may depend on the lower ideal being tested, while the mixed marks, unused covectors, support subspaces, and Borel group remain fixed. It gives an actual determinant route with only `s>=d+3`, subject to the separately audited scaled-copy one-row identity. The earlier fixed-weight obstruction does not obstruct this adaptive construction.

## 1. General fixed-point criterion

Let `A,B,C` have dimensions `a,h,h`, and let `A0,B0,C0` be fixed codimension-`d` subspaces. Assume `d>=1`, `k>=1`, and `h>=d+1`. Take all actual shared marks

\[
P=((x_l,y_l,z_l))_{l=1}^k
\quad\text{in}\quad(A0\times B0\times C0)^k.
\]

Let `K(P)` be the conormal of their full core tangent arms. The fixed unused product

\[
W=\operatorname{Ann}(A0)\otimes
\operatorname{Ann}(B0)\otimes\operatorname{Ann}(C0)
\]

is contained in `K(P)` for every such tuple. Choose ordered bases `alpha_i,beta_j,chi_k`, with indices `0,...,d-1`, for the three annihilators. These bases are fixed throughout the argument.

Assume that each actual admissible head block gives an intrinsic Schur map

\[
\mathcal S_p:K(P)\longrightarrow Q_p,
\qquad \dim Q_p=d.
\]

The full intrinsic homogeneous-injectivity open is used. For the width-two construction,

\[
\nu=2h-a+2,\qquad d=4k-a\nu,
\]

and the raw homogeneous matrix has `D=a(2h+1)` columns and `D+d` rows. Thus `Q_p` is its cokernel. This definition avoids choosing a fixed elimination chart.

**Criterion.** Suppose that for every lower order ideal `I` of cardinality `d` in `{0,...,d-1}^3`, some actual admissible block has rank `d` on

\[
V_I=\langle\alpha_i\beta_j\chi_k:(i,j,k)\in I\rangle.
\tag{1}
\]

Different ideals may use different blocks. Then every subspace `S` of `K(P)` admits a block of rank `min(d,dim S)`. A generic stack of any fixed number `q` of independent actual blocks, sharing `P`, has rank `min(dq,dim K(P))`.

### Proof of the criterion

The universally bad locus in `Gr(d,K(P))` is defined by rank at most `d-1` for every admissible block. Each such condition is closed, either by an exterior-power determinant of the tautological bundle or by an augmented-rank condition. Their intersection is closed and projective.

In each factor take the group of all shears from the unused complement into the fixed support, together with a triangular group on that complement, fixing the support pointwise. Their product is smooth, connected and solvable over C. It preserves the marks, the core conormal, the full actual pure-block family, and the intrinsic admissibility open. Thus it acts on the bad locus.

If the bad locus were nonempty, Borel fixed point would give an invariant `d`-plane `S`. Suppose `F in S` has a nonzero contraction on some `x in A0`. For every `lambda in Ann(A0)`, the shear pullback difference is

\[
(g^*-I)F=\lambda\otimes F(x,-,-),\qquad g=I+x\lambda.
\]

These differences span `d` independent tensors in `S` annihilating `A0`; the original `F` does not annihilate `A0` and is independent of them. This contradicts `dim S=d`. Repeat in B and C. Hence `S` lies in `W`.

The product diagonal torus has distinct weights on the `d^3` coordinate tensors, so `S` is coordinate. Triangular invariance makes its coordinates a lower order ideal. Since `dim S=d`, it is one of (1), excluded by the corresponding actual detector. The bad locus is empty. Restricting a larger subspace to a `d`-plane, or extending a smaller subspace to one, gives the maximal-rank claim. Successive choices give the stated stack rank.

The external fixed-point theorem is Milne, *Algebraic Groups*, corrected 2022 file, Corollary 17.3, printed p.353:

https://www.jmilne.org/math/Books/iAG2022.pdf

The smoothness, connectedness, solvability and completeness hypotheses all hold here. Pullback is used as the inverse of the usual contragredient action; since the group is closed under inversion, the displayed shear difference is valid for invariant subspaces.

## 2. Exact restricted core dimension

The precise sufficient conditions are

\[
k\le a-d,\qquad h\ge d+1,\qquad
k-1\le(h-d-1)^2.
\tag{2}
\]

The first factors can then be independent inside `A0`. For each marked pair `(y_l,z_l)`, the other `k-1` product images can be independent in

\[
(B0/\langle y_l\rangle)\otimes(C0/\langle z_l\rangle),
\]

whose dimension is `(h-d-1)^2`. Product vectors span this quotient, so each individual rank condition is a nonempty open. Their finite intersection with first-vector independence is nonempty in the irreducible restricted parameter space.

Consequently the marked product span has dimension `k` and meets each full matrix tangent only in the corresponding radial line. The slice count gives

\[
Z=\dim K(P)=a(h^2-k)-2k(h-1).
\tag{3}
\]

This argument does not require the marks to span all three fixed support subspaces, nor does it assume independence of the long factor vectors themselves.

## 3. General scalar monomial identity

Write `a=2s+1`, with core width `h=s` or `s+1`, and use the inherited reserved monomial tails. Let a fixed beta covector receive Y exponent `s+1+b`, and a fixed chi covector receive Z exponent `l`, where

\[
b\ge0,\qquad l\ge4,\qquad b+l\le s.
\tag{4}
\]

The radial annihilating functional satisfies

\[
\ell(D_tX^{s+1+b}D_tX^l)
=C(b,l)t^{s+b+l-1},
\]

where

\[
\boxed{
C(b,l)=\left\lfloor\frac{l+(b\bmod2)}2\right\rfloor-1.
}
\tag{5}
\]

In particular `C(b,l)>=1` under (4). To derive (5), the constant and linear coefficients contribute `-1`. The coefficients above degree s consist of `b` copies of l, followed by `l-1,l-2,...,1`. Taking their alternating sum gives `floor(l/2)-1` for even b and `ceil(l/2)-1` for odd b.

The starred compatibility relation is therefore

\[
q_i(star)=t_i^{-3}p_i(star)
+C(b,l)\alpha_i t_i^{s+b+l-4}.
\tag{6}
\]

Condition (4) is exactly the polynomial-degree condition `s+b+l-1<=2s-1`. It also puts the selected coordinate powers in the available reserved ranges. These identities are independent of all other interpolation nodes.

## 4. The adaptive Ferrers assignment

Fix any ideal `I` of cardinality d from (1). Its projection onto the beta/chi coordinates is

\[
J=\{(j,k):(0,j,k)\in I\}.
\]

Because I is lower closed, this is also its full projection: a pair occurring at any alpha index occurs at alpha index zero. Write the positive, nonincreasing Ferrers row lengths as

\[
\lambda_0\ge\lambda_1\ge\cdots\ge\lambda_{b_*-1}>0,
\quad
p=|J|=\sum_j\lambda_j\le d.
\]

Define

\[
e_0=0,\qquad e_j=\sum_{v<j}\lambda_v.
\]

For each used fixed beta covector `beta_j`, assign Y power `s+1+e_j`; for each used fixed chi covector `chi_k`, assign Z power `4+k`. Then

\[
(j,k)\longmapsto e_j+k
\]

is a bijection from J onto `{0,...,p-1}`: the j-th Ferrers row occupies exactly its consecutive interval of length `lambda_j`.

It follows that all exponents

\[
w(i,j,k)=d i+e_j+k,
\qquad(i,j,k)\in I,
\tag{7}
\]

are distinct. Two cells with different alpha indices lie in disjoint intervals of length d, while cells with the same alpha index use distinct projection values.

The first-factor covectors can remain fixed for every ideal. For d scaled scalar gadgets with scales `r_g=6^g`, `g=0,...,d-1`, use

\[
\alpha_i=\sum_{g=0}^{d-1}r_g^{d i}\alpha^{(g)}.
\tag{8}
\]

The coefficient matrix in (8) is Vandermonde in the distinct numbers `r_g^d`, so these are d independent covectors. All marked first vectors annihilate them if they annihilate the component gadget covectors.

Under the separately checked scaled-copy scalar identity, the detector column indexed by `(i,j,k)` has entries

\[
r_g^s\,C(e_j,4+k)\,P_{s+e_j+k}\,r_g^{w(i,j,k)}.
\tag{9}
\]

The factors `C` are nonzero by (5); the scalar base-gadget values `P_n` are nonzero in the required exponent range. Removing nonzero row and column factors leaves

\[
[6^{g w(i,j,k)}]_{g,(i,j,k)},
\]

an ordinary Vandermonde matrix in the d distinct positive integers `6^w`. Its determinant is nonzero. No generic d-row independence assumption is needed.

## 5. Why changing powers between ideals is allowed

The coordinate covectors `alpha_i,beta_j,chi_k`, the support spaces, and the actual mixed marks are all fixed. Only the values of the pure tails change from the block chosen for one ideal to the block chosen for another.

The used Y exponents are distinct, and the used Z exponents are distinct. Extend each assignment to a permutation of the complete reserved monomial powers among the fixed reserved coordinate slots. Fill unused beta/chi slots, and every other reserved slot, with the remaining powers. The starred and extra E coordinates are kept unchanged.

This preserves the span of all reserved radial polynomial columns, so the annihilating functional and the homogeneous free-mode reduction are unchanged. It also keeps every specialized mixed long factor supported on star/E. Thus all these block witnesses use the same initial mixed tuple, and the literal core-tail corrections vanish at that tuple for the fixed unused test tensors.

There is no requirement to preserve the chosen restricted support by a global coordinate permutation: no global permutation is applied to the marks or covectors at all. Pure vectors are assigned different coordinate values. After perturbing the marks within the fixed supports, the nonzero detector minors persist on their respective nonempty opens, even though the convenient star/E formulas need no longer hold verbatim.

There are finitely many ideals of cardinality d. Freeze the chosen pure block for each one, take the corresponding nonzero minors as polynomials in the restricted marks, and intersect all their opens with the exact-core open from (2). A single common mark tuple then satisfies every detector test, each with its own frozen pure block. The general Borel criterion applies to that tuple.

This is the same common-mark intersection principle used in the surplus-three theorem. It never asks independently chosen final blocks to use different mixed marks.

## 6. Exact degree and coordinate capacity

For every used pair `(j,k)` in J,

\[
e_j+(4+k)\le p+3\le d+3.
\]

Hence

\[
\boxed{s\ge d+3}
\tag{10}
\]

suffices for (4) for every tensor of every ideal.

There are `s-1` reserved coordinate slots in each long factor. Condition (10) gives at least `d+2` such slots, so all d fixed unused covectors can be assigned distinct powers, including those not used in a particular ideal. The largest used Y offset is at most d-1 and the largest used Z power is at most d+3. Thus the assignments extend to full reserved-coordinate permutations without collision or shortage.

For the three-mode construction with d copies of the five-slice gadget,

\[
a=5d+4v,\quad k=4d+3v=(3a+d)/4,
\quad h=(a+1)/2,
\quad v\ge0.
\]

For odd `d>=3`, `a>=5d` implies (10), since `(5d-1)/2>=d+3`. It also implies all core conditions (2). Indeed `k<=a-d` is equivalent to `a>=5d`; at `a=5d`, the remaining condition is

\[
9d^2-22d+5\ge0,
\]

valid for every d>=3, and its left-side analogue increases with a. The case d=1 requires its separate small-dimension bounds, as in the existing scalar-family theorem.

The one-mode construction has a different base-slice count and must separately retain (2); `a>=3d` alone does not always imply those core inequalities at small d. At its smallest base `a=3d,k=d,h=(3d-1)/2`, the core inequality becomes `d^2-10d+13>=0`, which holds for odd `d>=9`; condition (10) holds there for `d>=7`. These inequalities improve as a grows. Smaller d can be handled with their exact conditions and the prior results, but may not be silently included under `a>=3d` alone.

### Independent three-slice scalar check for the one-mode companion

Take nodes `(1,2,3)`, one star mark with first vector `(1,1,1)`, and the fixed kernel covector `alpha=(-1,1,0)`. After the usual nonzero column rescaling, the homogeneous matrix has rows `(t^3,t^4,1,t^2)`. Its left null vector is

\[
(-60,11,-36,85).
\]

The corresponding scalar inhomogeneous coefficients at the three nodes are `(49,304,729)`. Thus the actual detector is

\[
Q_n=304\,2^n-49>0\qquad(n\ge0).
\]

This calculation supplies a simple one-mode scalar input to (9). It is independent of the three-mode five-slice certificate. Under scaling `t -> r t`, use `v=r^3v'`; the four row factors are `(r^3,r^4,1,r^2)`, so the rescaled left null vector yields exactly `r^n Q_n`. The same row factors, with `p_E=r^3p'_E,q_E=q'_E`, apply to the three-mode gadget.

## 7. Fixed-weight obstruction and its exact limit

For context, one fixed power assignment for every ideal would require much larger degrees. The previous surplus-three shifts already fail for d>=4: beta shift 2 and chi shift 2 give proportional scalar columns in a four-cell lower ideal.

More generally, put `t=floor(d/2)` and consider the two-dimensional hyperbolic cross

\[
H_t=\{(j,k):(j+1)(k+1)\le t\}.
\]

The principal downsets of any two of its cells have union of size at most d and extend to a size-d ideal. Therefore any fixed additive integer exponent assignment must distinguish every cell of H_t. Its cardinality is

\[
D(t)=\sum_{r=1}^t\left\lfloor\frac t r\right\rfloor
=\Theta(t\log t).
\]

Thus a fixed integer long-weight range of order d is impossible in that more restrictive architecture. A constructive fixed assignment is beta offset j and chi offset `c_k=Σ_{r=1}^k floor((d-1)/r)`, with range `D(d-1)`. Its collision proof was independently checked by the arithmetic auditor.

This barrier does **not** apply to Sections 4–6: two cells occurring in different test ideals are allowed to receive different pure-tail power assignments. The fixed-point criterion needs one actual block per ideal, not a single block that detects all ideals simultaneously.

## Audit status and next dependency

The arbitrary-d Borel criterion, exact restricted-core hypotheses, scalar coefficient (5), adaptive Ferrers encoding, coordinate capacities, and common-mark open intersection pass this mathematical review. The remaining inputs are the literal scaled-copy base-gadget formula (9), its nonzero scalar polynomial, padding, and the final expected-ceiling/parity arithmetic. Those are handled by the geometry and arithmetic agents. This note makes no claim that the unrestricted earlier Friedland range or geometric Lean formalization is complete.

As an independent finite consistency control, `check_adaptive_ideals.py` enumerates all lower ideals of sizes one through seven. Their counts are `1,3,6,13,24,48,86`. Every adaptive encoding, scalar coefficient, maximum-degree inequality and unused-coordinate filling check passes at `s=d+3`. In particular all 24 size-five ideals and all 86 size-seven ideals pass. This enumeration checks small cases of the formulas; the arbitrary-d proof is Sections 1–6, not extrapolation from these counts. Results are saved in `adaptive_ideal_checks.json`.
