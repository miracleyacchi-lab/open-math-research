# Uniform interval of even square formats by enlarged core and exact quotas

2026-12-07. Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2 (assigned square parent). Paper theorem dependent on the previously audited GUC geometric transfer, not a new independent proof of that transfer. Parent open. No literature novelty claim.

## Theorem
For every integer s>=100 and m>=2s with m+s-1 <= (s-1)^2/2, full actual tangent span at r=ceil(s*m^2/(m+s-1)) holds. In fact the same conclusion holds whenever the following parity-compatible enlargement fits: d=s-1, K=ceil(s*d^2/(m+d)), e0=floor(K/s), j in {1,2} uniquely chosen so that W=m-d+e0-j is even, and j<=e0. The band condition guarantees e0>=2. There are no congruence restrictions within the band and no assumption of perfect rank.

Dependency: assigned-variable-core-audit/PROOF.md, blob 6aef27e3f4f34a724050b32e2b38875d694addff, section 1 (GUC). Its hypotheses and exact integer quota requirements are verified below. GUC uses actual geometric transfer, not an independent shared-label model. No generic corank divisibility is needed here.

## Proof
Set h=d-e0+j, k=K-s*e0+s*j, W=m-h, e=d-h, Q=h^2-k, H=h-1, A=Q-e*W, S=r(m+d)-s*m^2. Then r=sW+k, 0<=S<m+d, s<=k<3s, W even, 0<=e<=e0<=d/3. Indeed e0<=d^2/(m+d)+1/s<=d^2/(3d+2)+1/(d+1)<=d/3 (s>=100). Thus h>=2d/3+1, h<=d, k<=h^2 and Q>=6H (from h>=2d/3+1 and k<3s, s>=100). L=min(h,k,floor((d-2e)/2))>=floor(d/6)>=16. Direct expansion gives sA=k(m-1)-S.

Choose owner counts z_i in {floor(k/s),ceil(k/s)} with sum k, so 1<=z_i<=3. Put u=k/s. For each pair, A-z_i H >= u W-H-S/s >= m-2h+1-S/s. If m>=3s, using h<=s-1, S<m+s-1, the last expression exceeds s-1: the lower affine bound in m is increasing. If 2s<=m<3s, e0>=floor(d^2/(4s-1))>=s/4-2, hence h<=3s/4+3. The expression exceeds s/2-9>=41. In both cases A-z_i H>41, so A>0. Also A<3(m-1) (since k<3s and S>=0).

Use F=0, q3=1 when W=2 mod4 and q3=2 when W=0 mod4, q2=(W-6q3)/4. Then W=4q2+6q3 and q2>0 because W>=m/2>=100. For U=Q the local GUC ranks are M_i=2z_iH and J_i=min(Q,z_i(2h-z_i-1))>=z_iH+1 (h>=2d/3+1, z_i<=3).

Start both residual targets at z_iH. If their parity differs from A, pair off the offending indices, assigning +1,-1 in angle 0 and -1,+1 in angle 1. If one offending index remains, subtract 1 in both angles there. Let eps be the parity of the number of offending indices. Every R_ij is nonnegative, has parity A, is <=J_i and R_i0+R_i1<=M_i. Each angle has sum R_ij=kH-eps. Since sA-kH=kW-S and W is even, eps=S mod2.

In each angle separately set D_i=(A-R_ij)/2, a positive integer >=21, sum D_i=kW/2-floor(S/2). Increase one D_i by floor(S/2). Now sum D_i=kW/2 exactly and D_i<(3(m-1)+m+d)/2<9m/4 for each i. Oversupply only decreases the true residual, preserving the local cuts. This step handles arbitrary nonperfect rank as well as perfect rank.

Choose y_i with parity D_i in the interval [D_i mod2, 3q3+((D_i-3q3) mod2)] in steps of 2. The lower total is <=s<=q3*k, the upper total >=3q3*s>q3*k. The target total has the requisite parity: sum D_i=kW/2 and W/2-q3=2q2+2q3. Thus sequential filling in steps of two gives sum y_i=q3*k. Each y_i<=7, so y_i<=q3 L and D_i>=3y_i. Put x_i=(D_i-3y_i)/2>=0, integral. Then sum x_i=q2*k. Also x_i<9m/8<=q2 L: q2 L>=16(W-12)/4>=2m-48>=9m/8 for m>=200. This constructs both angle quota vectors independently, obeying all GUC caps. No assumption of independence of coupled shared core rows is used.

Finally the actual residual R'_ij=[A-4x_ij-6y_ij]_+ is at most its target. Hence every summand in GUC is zero, giving full actual tangent span. The expected rank lower bound supplies equality of generic rank. As in the audited GUC theorem, the nonzero am^2-row minor has total degree <=2am^2; a nonzero polynomial of this degree cannot vanish on the full product integer grid 0..2am^2 (induction on variables). Thus the precise assigned bounded integer witness exists for this interval. All proof inequalities apply to arbitrary s,m satisfying the hypotheses; finite scans are not the proof.

## Remaining
Not all even widths are included: in particular the intermediate band beyond this construction and below the earlier quadratic tail may still contain unresolved cases. Small first axes s<100 are not handled by this proof. Odd axes and general rectangles remain outside it. New proof is an arithmetic application of the earlier paper-level GUC theorem, not a new independently verified geometric theorem or formal Lean proof. Local Lean/lake absent. No official submission.
