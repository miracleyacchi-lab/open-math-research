# Odd-own simultaneous two-spare-plane pole growth (2026-12-09)

Paper theorem relative to the retained actual two-dimensional partial tangent theorem, with executed finite controls. Not full Friedland or H2-H4 closure, Lean proof, or official acceptance. Baseline 3c4be2fd6ba25853902bd9e515eb76f7a21781b6. Prior even-own-higher-residual/PROOF.md (blob 318d3cfa4f6c2c244dbfe93813b850b28313da93) now published; this is a different odd-t construction.

## 1. Actual residual detector

Let t=2q+1>=3, d>=2, a,b>=t+1, L=a+b-2,
r=ab-(tL+d)/2 integer, and d<=(t-2)(a+b-2t). All spaces over C.
Each selected two-plane P_i has t disjoint own labels with fixed distinct directions x_j=(1,j); every plane retains the same r actual radial pairs (y_j,z_j). Only its own labels have both additional long arms. Its actual conormal K_i has generic dimension d by the retained exact pair theorem (two-column-gale/PROOF.md, blob 0871ec23c867e6c6fa12f608d89959015bf27185). A designated external pair y0,z0 supplies receiver W=y0^perp direct-sum z0^perp, dimension L. The detector condition is actual injection of the direct sum of n whole K_i into W, one mixed first vector x0 per plane, with 2t spare labels and the receiver disjoint from all own labels, so t(n+2)+1<=r. The spare label sets define two further local systems A,B, each with t own labels and all r radials. All actual factors are shared.

For either spare plane contraction F->F(x1,-,-) is injective on generic K. Indeed if zero, F=w1 tensor Q with w1 annihilating x1. The other t-1 own directions force Q to annihilate their rows and columns. The dimension of that scalar space is (a-t+1)(b-t+1). The other r-(t-1) radial constraints generically kill it by ordinary rank-one interpolation (choose a pair where a remaining nonzero bilinear form is nonzero). The difference is ((t-2)(a+b-2t)-d)/2>=0. This is a minor-open condition on the actual common pair space. Thus actual functionals F->F(x1,u,v) span K*, for each spare. Old detector and all three types of local open coexist on an irreducible common factor space.

## 2. One paired-row tile with two different poles

Adjoin two A-rows e,f. Write E=b-q-1. Take E external pairs (e+u_h,v_h), E pairs (f+u'_h,v'_h), one (e+f+u_*,w); tails u are in old A. The exact count is 2E+1=2b-t. For every selected or spare plane the old restriction of any extended conormal is F in its old K. The two unknown rows H_e,H_f in P_i* tensor B* satisfy t own equations in each row H_e(x_j,z_j)=H_f(x_j,z_j)=0, E radial vector equations per row H_e(-,v_h)=-F(-,u_h,v_h), H_f(-,v'_h)=-F(-,u'_h,v'_h), and one vector cross equation H_e(-,w)+H_f(-,w)=-F(-,u_*,w). These are exactly 4b scalar equations, with all original factors retained.

Let z_A,z_B be the first own B-vectors of the two distinct spare planes. At tau=0 impose v_2=z_A-v_1 and v'_2=z_B-v'_1. Require each probe family to be independent, with spans S_e,S_f of dimension E. Their quotient spaces Q_e,Q_f each have dimension q+1; the joint quotient map from B can be onto since b>=t+1=2(q+1). These conditions define a nonempty open of the affine parameterization, whose projection to all old pairs is surjective before the open restriction. E>=2. The same actual pairs are used in all plane equations.

For homogeneous unknown rows H_e,H_f, each factors through its corresponding quotient. Write w_j for a nonzero covector annihilating the own x_j; distinct indices give independent lines. Use quotient bases g_1,...,g_(q+1) in both spaces, choose the cross vector w to project to g_q in both, and the old receiver z0 to g_(q+1) in both.

On spare A, assign z_1 projection zero in Q_e, z_2 to g_q, z_3 to g_(q+1), and the remaining 2(q-1) marks in pairs to the first q-1 coordinates. Thus H_e has just two free scalar values H_e(g_q)=alpha w_2, H_e(g_(q+1))=beta w_3. In Q_f, assign z_1 to g_q and pair the other t-1 marks across the other q coordinates. H_f has just H_f(g_q)=gamma w_1. Cross condition alpha w_2+gamma w_1=0 kills both, leaving H_e(g_(q+1))=beta w_3, H_f=0. Its 4b-square matrix has rank 4b-1. The same construction with e,f reversed on spare B gives H_e=0,H_f(g_(q+1))=beta' w_3. At a mixed x0 not parallel to x_3 the two output vectors (H_e(x0,z0), H_f(x0,z0)) of the two pole directions are independent. Joint quotient surjectivity realizes all displayed projections of old z_A,z_B, other marks, w,z0 simultaneously. For any ordinary selected plane, put one singleton at g_q in each quotient, using different mark indices in the two quotients, pairing the remaining labels across the other q coordinates. Then H_e,H_f each have one scalar coefficient with distinct covector lines, killed by the cross condition. Its matrix is invertible. This coordinate description proves nonzero rank minors on the common constrained parameter space, not a prescription of the old K at the same coordinate point.

For spare A the sole left relation ell_A is its own first e-row constraint minus the x1 evaluations at v1,v2. On B it is the analogous f-row relation. The right-side obstructions, up to sign, are
ell_A B_F = F(x1,u_1-u_2,v_1),
ell_B B_F = F(x1,u'_1-u'_2,v'_1).
The old constraint F(x1,-,z_A)=0 or F(x1,-,z_B)=0 is used here. Perturb the two imposed relations by adding tau times independent velocities to v2,v'_2. On A the left pairing of the derivative with the right kernel H* is H*_e(x1,velocity_e); on B it is H*_f(x1,velocity_f), up to sign. The coordinate witnesses above make these nonzero for suitable velocities because w3(x1)!=0. Both simple poles, independence of their receiver directions, and invertibility on ordinary planes hold on a nonempty common open by nonzero minors. Pivot denominators may be cleared; the affine imposed-sum equations never constrain the old detector minor.

## 3. Add 2d rows, gain two whole d-dimensional kernels

Use d disjoint paired-row tiles, all with the same old label sets for A,B, and independent new probe variables in each tile. Both families of d obstruction functionals on K_A and K_B can be chosen independent, because for fixed generic old pairs their attainable functionals span each dual by Section 1, and v1,u1-u2 and their primed analogues remain free parameters. This is another nonzero determinant open in the same parameter space as the rank witnesses. Finite intersection of the nonempty opens is nonempty; we do not independently prescribe quotient matrices. The old determinant and generic local rank conditions also pull back to nonzero polynomials by surjectivity of the old-parameter projection.

For nonzero generic tau all new-sector matrices are invertible and every old K extends isomorphically. By elimination of a regular (4b-1)-minor, the target inverse has simple pole with leading coefficient H* ell B_F/(ell T'(0)H*). This is the actual solution of the linear system, not a freely assigned gradient. Old selected planes extend regularly. The old receiver y0,z0 stays in old coordinates. Scaling all 2d columns of the two spare conormals by tau gives zero old receiver coordinates in the limit. On each new pair of rows, the two independent pole directions multiply the respective A and B obstruction functionals. Invertible two-by-two row operations separate them; on the d row pairs the combined 2d-square coefficient matrix is invertible because both sets of d functionals are independent. Append the new rows and columns to the old nonzero nd-minor: limiting block triangular determinant nonzero. Hence actual receiver injection at some nonzero tau. All d columns from each plane share its single actual first component, and all radial pairs remain common.

The growth rule is
(a,b;r,n) -> (a+2d,b;r+d(2b-t),n+2),
also transposed. Spare labels replenished since d(2b-t)>=2t (d>=2,b>=t+1), exact residual identity maintained, contraction inequality preserved. Regular paired-row growth by 2 with zero old tails and no imposed relation preserves the detector: use the ordinary-plane quotient witness in Section 2 for each plane, multiply minors to get simultaneous invertibility. It adds 2b-t external labels. Thus every even increment can be composed with pole tiles and regular tiles. The theorem is independent of finite tests.

## 4. Explicit odd-t, odd-d criterion

For odd t>=3, odd 3<=d<=min(t+10,5(t-2),2t+3), take a0=t+2, b0=t+3. Then L0=2t+3 and r0=(7t+12-d)/2>=3t+1, contraction inequality holds, and promoting the designated receiver to a full label gives zero residual by the exact pair theorem because d<=L0 and t+1<=min(a0,b0). This is an unconditional symbolic base n=1 with two spare sets. Grow to any a>=t+2 odd, b>=t+3 even (or transpose); obtain
n=1+2 floor((a-t-2)/(2d))+2 floor((b-t-3)/(2d)).
The criterion also permits other bases under Section 1, including even d when parity permits. The displayed formula makes no claim that larger detectors cannot exist.

For an ordered critical format (a,b,c=2p), r=ceil(abc/(a+b+c-2))=pt+k, 1<=k<p, d=2ab-t(a+b-2)-2r, under the displayed odd-t/odd-d conditions and p<=kn, split p planes into at most k groups of size <=n. Each group uses one actual mixed receiver and all r common radials. Retain the group's selected planes and reclassify remaining labels as external. By relabeling the determinant open for each group is nonempty on the same common long-factor space, with independent per-plane mixed first components. All groups coexist by product of nonzero minors. Support the k mixed first factors on their respective groups. The mixed map is block diagonal and injective; actual full Jacobian onto. Lower dimension bound then gives the conjectured generic rank. This is sufficient, not necessary.

## 5. Assigned square consequences

For odd a>=15, even m>=a, d=3, k>=1, canonical t=floor(2r/m), r=ceil(am^2/(a+2m-2)), L=a+m-2, D=L+m, p=m/2. Since L is odd, d=3 forces t odd. As in prior square arithmetic, floor(2a/3)<=t<a (D<=3m and am/2-am^2/D>=a(a-2)/6>1), so t<=a-2 and the base hypotheses hold. Since both increments are even,
n >= (a+m-2t-10)/3 >= (m-a-6)/3.
Here sigma=kL-3m/2 satisfies 0<=sigma<D, which forces k<=3. If k=3 then m>4a-8, implying m>=2a+12 for a>=15; hence 3n>=p. If m>=4a+24, k=1 is impossible by sigma>=0, and 2n>=p, so all such d=3 square formats also follow. This does not settle d=3 at every smaller width.

Unbounded family: odd a>=25, d=3 mod 4, 3<=d<=a/8. Set
t=a-2, k=(d+1)/2, m=((a-2)^2+2d+1)/4, p=m/2, r=pt+k.
m is an even integer since (a-2)^2=1 mod 8 and 2d+1=7 mod 8. m>=a, 1<=k<p, and the residual identity is exact by expansion. The surplus sigma=m/2+k(a-2) is nonnegative and less than D because m>=(d+1)(a+d-1), as proved below. Thus r really is the critical ceiling. Base conditions hold and
n=1+2 floor((m-a-1)/(2d)) >= (m-a+1-d)/d.
Consequently kn>=p if m>=(d+1)(a+d-1). In fact
m-(d+1)(a+d-1) >= a^2/4-a+1 -(a/8+1)(9a/8-1)
=7a^2/64-2a+2>0 for a>=25.
This is an all-dimensional arithmetic proof, not an extrapolation. Therefore grank_C(a,m,m)=r=(m(a-2)+d+1)/2, with a,m,d,k unbounded. This is an advance for the odd-first-axis square branch, not a claim of literature novelty or proof of the entire assigned parent.

## 6. Verification and limitations

verify.py and VERIFICATION.txt are exact executed local files. SHA256 code 69b33470b514ea53555cb386d9f81dbdbc892fbf9c9e5ae7fa9ac00ffcf06f59, log 588e6c9811f1e59799dbe11db878cbe64d7392226dce747519ac15c1d1771243. Reproduce OPENBLAS_NUM_THREADS=1 python -u verify.py. Seven fixed profiles (including even d), two primes, same integer factors. Thirteen of fourteen prime/profile checks reach pole rank 2d, and all twenty-six corresponding actual extensions at tau=1,2 have rank 3d. Every reconstructed conormal checked against all original radial and own long-arm equations. At (t,d,a,b)=(5,7,7,8), prime 1013, row-pair 0, spare B, derivative pairing zero. Same unchanged integers succeed at 1009. This stop is explicitly logged, no resampling or claim of a complex defect. A first run stopped at this assertion; final run retained the stop and continued remaining fixed cases. 7688 family arithmetic checks agree. The infinite theorem rests on the symbolic quotient construction and the simultaneous nonzero-open argument, not the modular fixtures. No active Lean changes, geometric Lean verification, official submission or acceptance claim.

References: Friedland arXiv:0805.3777; Abo--Ottaviani--Peterson math/0607191; retained actual exact pair theorem and even-own-higher-residual proof. Primary abstract checked, arxiv HTML endpoints inaccessible in current web session; retained source proofs read, not archive-wide independent reproof. Latest ledger and storage policy consulted. Remaining: general receiver capacity beyond the sufficient grouping condition, large d, odd maximum-axis triple coupling, and arbitrary optimal-rank square residuals. Full Friedland conjecture and H2-H4 not closed.
