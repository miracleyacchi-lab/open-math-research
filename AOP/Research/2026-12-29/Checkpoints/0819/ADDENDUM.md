# Symmetric and singleton extensions of the exact binary pair dispatch

2027-01-01 JST. Addendum to the independently auditable exact binary mixed pair proof (separate immutable source SHA256 87eba4a70be7b7f56f5b49ab4fa7acb9392cb54b270d55acb81518b8c513f687). New arithmetic/elementary matrix complement. No tangent sweep, no claim of universal classification. Do not apply the binary pair source before its own independent acceptance.

## 1. Axis symmetry, including odd minimum

The pair proof works for ANY first-axis vector dimension 2u with other dimensions B<=C, after permuting axes. It does not require the divided axis be the smallest. At literal global rank R, define ell=B+C-2, M=2(BC-R). For any even dimension 2u, lower gate
    2u<=R<=u*min(B,floor(M/ell))
and upper gate
    u*max(2,ceil(M/ell))<=R<=u B
(with max(2,ceil(M/ell))<=B), as before. Sub/superabundance sign required for the relevant conclusion. Thus an odd smallest factor is no obstruction when either of the other two dimensions even. Each critical may choose a DIFFERENT axis: a generic independent floor witness and generic full ceiling witness are separate open rank statements, with no need for a simultaneous supported-axis decomposition across different mark counts.

## 2. Exact singleton mixed local law

A one-dimensional first-factor group, with t own full rank-one matrix tangents and s external pure matrix products, inside B⊗C, has exact generic rank
    BC-max(0, (B-t)_+ (C-t)_+-s).
Proof: own generic t marks have first-two vector spans U⊂C^B, V⊂C^C of dimensions min(t,B),min(t,C). Sum of their matrix tangents is exactly U⊗C^C + C^B⊗V. Quotient is (C^B/U)⊗(C^C/V). External pure products project to generic independent rank-one pure pairs until quotient full (coordinate pure basis witness). This is actual generic mixed rank, not replacing pure products by arbitrary generic matrices. For a global lower subabundant sign, local full parameter contribution is R+t ell with s=R-t. If t=0 or1, local rank attains it whenever R+t ell<=BC. If t>=2 and t<=B, local own rank loses t(t-1) so cannot be silently counted as independent. We use singleton t=0 or1 ONLY for lower. For upper, any t∈[0,min(B,R)] with R-t>=(B-t)(C-t) gives full singleton.

## 3. Arbitrary odd split axis (one singleton + u pairs)

Let distinguished dimension =2u+1>=3; B<=C (any permutation). Construct one singleton group plus u binary pair groups. Given total R marks and integer t own marks in singleton, each binary pair group has t_i own marks and receives R-t_i external products. Choose t_i∈[2,B], sum_i t_i=R-t. Same physical generic common-open argument across the groups: a mark's first-arm splits into their exact direct sum, B/C arms stay in own group. The singleton and pair mixed witnesses need not have the same convenient pairwise specialization; all local rank opens nonempty on unrestricted B,C factors at fixed own first-axis support types, so finite intersection yields actual common rank.

For lower at subabundant R, try t=0,1 only. Require
    R>=t, R+t ell<=BC,
    2u<=R-t<=u*min(B,floor(M/ell)).
This gives full lower parameter dimension, no hidden matrix own defect.

For upper at superabundant R, put k=max(2,ceil(M/ell)). Require k<=B and seek t∈[0,B] such that
    u k<=R-t<=u B,
    t<=R,
    t+(B-t)(C-t)<=R.
All conditions can be checked without t enumeration. Let t_lo=max(0,R-u B), t_hi=min(B,R,R-u k). If t_lo>t_hi no gate. Function f(t)=t+(B-t)(C-t) non-increasing on integer 0<=t<=B because f(t+1)-f(t)=2(t+1)-B-C<=0. Thus t=t_hi passes iff any t in interval passes; simply evaluate f(t_hi)<=R. If so all groups actual superabundant and full. Otherwise this particular decomposition fails only as a strategy.

Proof uses precisely the local pair and singleton mixed formulas, and the original AOP same-sign splitting principle (arXiv:math/0607191, Theorem3.4/3.5), not an unproved global mixed-sign repair. This gives cheap direct finite gates on all axis parity types. At critical floor or ceiling, test any of the three axis choices; add/delete marks only after appropriate actual critical ranks known. For full proof target, a gate failure is not defect or an exhaustive residual count, no claim every previously unclosed case is covered. No H3/Lean actions.
