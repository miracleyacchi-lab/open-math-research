# N=1 complete mixed-rank subfamily with spare β directions and exact whole-group slack

30 December 2026 JST. New true full expected-rank theorem (both signs) for a restricted N=1 regime. It uses the newly proved arbitrary-β rational-channel injectivity, not pure-line source redundancy. Whole-group literal layout avoids any assumed independent c values at split target groups. It requires an explicit integer slack away from perfect (or separately supplied aligned exact layout), and p_ch<k so one-dimensional spare genuine β directions exist. No universal N1 claim.

## 1. Scope and exact hypotheses

Use true mixed unequal Gale definitions:
    b,c<=r<=2b,2c; p0=r-b=ku+h,u=2b-r,k>=1,0<h<u;
    q0=r-c,v=2c-r; kq0<v<(k+1)q0; Δ=v-kq0;
    q0=Δ+R (N=1),0<R<Δ; s=Δ-R; z=u-h=m,1<=m<=h.
    ℓ0=2k+1,ℓ1=2k+3,P0=k+1,L=P0+2;
    D0=(L-1)+1,D1=D0+L-1,r=ℓ0 m+ℓ1 h=D0 s+D1R.
    k0=floor(s/R), S=s-k0R>0, H0=h-m-k0m>0.

Take either prior right-side rank/active-kernel construction:
(A) uniform cyclic-convolution P_ch=k0+min(R,ceil(R/S)+1), residual pole bound <=D0;
(B) three-pole tall-left-pencil with k0>=1, P_ch=k0+2.
These constructions and modewise torus proof require only arbitrary independent left coefficient matrices at generic extra poles and the stated dimensions; they are consumed here as right-side rank witnesses, not their earlier pure-line source-redundancy lift.

If H0R>=mS, assume P_ch<=k. Then W derivative injects all residual, yielding actual column-full rank without the literal allocation below.

Otherwise let
    m_A=ceil(H0R/S), d_A=m_A S-H0R, t=m-m_A,
so 0<=d_A<S. Impose
    P_ch<k, S>=ℓ1,  hℓ1>=d_A+ℓ1,
    |r-(d_A+tS)| >= (t+1)(ℓ1-1).
When d_A+tS>=r (row-full), require t>=1; when d_A+tS<=r (column-full), t=0 allowed. There are m source groups, and t or t+1 reserves below always possible since m_A>=1 under H0>0. Then expected original tangent rank holds. The slack condition can instead be replaced by existence of the aligned contiguous whole-group layout specified in §3, which can hold at exact equality in compatible congruence cases. We make no general perfect rank assertion from this replacement.

## 2. Independent left maps now genuinely available for N1

In N=1 actual short W map has no rows and K_A=C^m, z=m. Choose ANY basis ℓ'_s of its coordinate covectors (full rank, not a generic Grassmann assumption). Actual long W map η is arbitrary h-by-m; choose generic injective η, giving actual coker C_A dimension h−m. Each target's coefficient vector E_H in its W-coker is the image of that target coordinate e_H, independent of extra pole (one long edge only); thus E:C^h→C_A onto.

The prior exact arbitrary-β ordinary Q derivative and injectivity theorem proves at each actual source-target pair a true W-preserving β space
    V_s={β∈C^{P0}:η_s(β)=0}, dim k.
Its scalar rational extra-Q response g_ord(z;β) is linear injective. Hence at P_ch<=k generic common extra poles, evaluations V_s→C^{P_ch} onto, simultaneously for all pairs. The same β direction preserves baseline W exactly. Given arbitrary desired left W maps at those poles, lift each map through E to h-by-m target row arrays. Since ℓ'_s is a basis, each array has arbitrary unique coefficients in these source covectors, independently for each H and pole. Solve the P_ch evals at each actual pair in V_s to realize them. This uses p-channel freedom from genuine β dimension, not source B scalars/redundancy. Works for any chosen full ℓ' basis.

When P_ch<k, every individual actual target literal coefficient c_i is nonzero on the KERNEL of these channel evaluations, by the prior injection theorem (restrict g to the hyperplane c_i=0; evals still onto when its dimension>=p; rank increment for adding c_i). Thus one may choose a spare β in that exact evaluation kernel with ALL its ℓ1 target literal coefficients simultaneously nonzero (finite complement of hyperplanes). Its W derivative response at all consumed poles is zero and its baseline W response zero, even though it has genuine target literal effect. This is the only target coefficient freedom used below. We do not assume c_i values independently arbitrary.

## 3. Exact whole-group physical layout, no split targets

Use mechanical Fourier short-segment J and prior W right witness. Final ideal active W-kernel projects injectively onto last active scalar coord, dimension d_A; exact modewise torus argument makes ANY d_A consecutive physical evaluation rows full rank on it. The t inactive coords have full scalar sequence spaces C^S, with distinct physical exponent set E_j and full Vandermonde rank for any consecutive interval of length<=S. All group labels are consecutive blocks with free first, adjacent pairs. Fourier chain order independent.

We need whole-group literal intervals: one active interval (possibly empty) consisting of a designated active source group and target groups ONLY; t inactive intervals with source/target groups. Each inactive interval must contain at least one reserved complete source group to serve as its dedicated coordinate. All selected intervals are consecutive physical root labels; NO target group crosses a chosen boundary. In row-full orientation all labels must be allocated with active length<=d_A and each inactive length<=S. In column-full orientation it suffices to have active length>=d_A and each inactive length>=S, discarding extra rows only after whole-group placement. All other source groups may appear in inactive bins or unused column-full tail.

The explicit slack guarantees such layout as follows.

Row-full: if d_A>=ℓ0, reserve one source group for the active interval and append as many whole target groups as fit to length<=d_A. Since hℓ1>=d_A+ℓ1, target supply sufficient and the unused active capacity <ℓ1. If d_A<ℓ0, make active interval empty (unused capacity d_A<ℓ1). Reserve one source group for each of the t inactive bins. For each bin place its reserve first, then append unused nonreserved whole source/target groups in any fixed order until the next group would exceed S, leave this remainder unfilled and go to next bin. Because S>=ℓ1>=ℓ0 and all whole groups have size<=ℓ1, every such unfinished remainder is <=ℓ1−1. Reservations for future bins kept aside. If any group remained unallocated after final bin, every bin would have stopped only for a non-fitting group, so total unused capacity<= (t+1)(ℓ1−1) (including active interval), and used labels>= total capacity−this bound>=r by slack, contradiction to some unused label. Thus all labels fit. Bins with no extra groups still contain their reserve. No source group or target group split.

Column-full: if d_A>0, reserve one source group for active interval and append whole target groups until length>=d_A (if ℓ0 already sufficient none); its overshoot <=ℓ1−1. If d_A=0 active empty. Reserve one source group per inactive bin. Place each bin's reserve and append remaining nonreserved whole groups until length>=S, overshoot<=ℓ1−1. The total maximum used labels through all bins is d_A+tS+(t+1)(ℓ1−1)<=r. Reservations can be respected since each future bin's minimum S>=ℓ0: after holding future reserves, enough total nonreserved weight remains to finish current bin, because preceding overshoots bounded as above and total remaining label weight includes all remaining minima. After filling all bins, place remaining unused groups afterward. If t=0 this simply selects the active interval; unused source groups ignored.

The same argument can be bypassed when an exact compatible whole-group allocation is already supplied, e.g. when at r=d_A+tS one can solve d_A=ℓ0+aℓ1 with a>=0 (or d_A=0) and S=ℓ0 n_j+ℓ1 b_j, n_j>=1, with total source/target group counts matching these expressions. Such arithmetic conditions are sufficient, not inferred universally.

## 4. Actual source basis roles, literal dominance and all rank

If an active interval with its reserved source exists, make that source's coordinate covector PURE last active e_A. The other m_A−1 active roles are distinct remaining sources. If active interval empty, all m_A roles assigned remaining sources in the same dual way below, and no active literal rows needed. For t>0 each inactive bin's reserved source has PURE covector e_bin. Every other source is an active role (except pure last active if used), with ℓ'_s=e_{bin(s)}+δ e_active, where bin(s) is its literal bin if counted, otherwise any inactive bin (outside groups column-full ignored). For δ≠0 these m rows are a basis (dedicated e_bin + δ active distinct gives all coordinates). At δ→0 literal source rows in bins tend EXACT desired pure bin evaluation. If active interval not empty its source is exactly last active covector. For t=0 use any invertible active coordinate basis with designated last source pure e_A, all other source labels ignored in column-full.

Choose desired right W maps from the prior active-kernel witness (uniform or nested tall pencil). Its ideal literal stack has consecutive bin evaluation forms e_bin and active interval evaluation e_A. In row-full the active interval has length<=d_A; its evaluations are independent because extend that interval to d_A consecutive physical labels and choose modewise torus witness full rank there. Inactive bins length<=S independent by ordinary distinct-exponent Vandermonde. Thus ALL literal labels independent on the W derivative kernel in this ideal stack. In column-full choose d_A consecutive rows in active interval and S consecutive rows in each bin; these kill the entire residual. Empty active case needs no active evaluations in row-full and requires d_A=0 in column-full. Scalar factors from base segment polynomials free of zeros by generic pole choice. Different residual subspaces independent in this ideal rank witness. The nonzero stacked rank minor persists with source rows at sufficiently small finite δ, and at generic independent finite extra poles/left maps near the right specializations, as in earlier abstract right-witness lifting. Choose such δ and pole/maps jointly (N1 η choice independent of source basis).

Now solve actual W maps per pair via §2, with these true ℓ'_s basis rows. Their linked target literal coefficients may be arbitrary finite background. For each physical target group inside an inactive bin choose the spare β direction (kernel of consumed pole evals) from that bin's PURE dedicated source, with ALL its label c_i nonzero. This contributes literal form exactly e_bin (different nonzero scalar at each label) and no change to any desired W channel or baseline W. For target group inside active interval use the analogous spare β from the PURE last active source. Different target groups have independent true pair coefficients. Scale these spare directions by a common large finite T and normalize their selected literal rows by T times their individual nonzero c_i; the existing actual target literal background disappears in the limit. Thus the target literal rows tend exactly ideal e_bin or e_A evaluation, with no split-group requirement. Desired W maps stay fixed. Source rows already at chosen small finite δ. Therefore actual W-preserving β coefficient choices give a nonzero maximal stacked minor for W derivative and literal rows. Additional unused literal rows in column-full harmless.

For actual ordinary baseline η background, scale all these W-preserving β additions by further U (baseline W unchanged because η=0 directions). Divide target literal and projected W derivative rows by U, leave source literal unscaled. Their limits give just the established chosen stack; finite generic U preserves rank. The derived ordinary/pure Q derivative is exact on the W-only coker, and on the actual source own-literal kernel it is the genuine derivative. Thus prior nested Schur applies: stack injective implies derivative injective on combined literal-free kernel, stack onto implies literal map onto and derivative onto missing W coker after restriction. Subsequent actual Q, free-X and conic Gale parameter perturbations produce literal original expected affine tangent rank. In variant (B) its internal normalized third-pole and tall-pencil rank limiting steps are made as abstract coefficient witnesses before generic independent finite pole/actual β lift, unchanged.

## 5. Limits

This N1 subfamily handles sufficient k relative to channel count and enough actual integer slack or exact aligned group counts. No all-array target independence inferred from a single spare β. Perfect or near-perfect ranks with incompatible group boundary congruences/slack remain, as do p_ch>=k, other chart/seam cases. No general N1 or full min3 claim.
