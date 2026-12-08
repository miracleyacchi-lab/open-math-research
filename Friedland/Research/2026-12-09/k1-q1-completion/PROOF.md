# Completion of the one-mixed-point q=1 branch for a>=5

2026-12-09 JST. Status: conditional on the retained proved local pair rank formula for the zero-residue case; unconditional exact finite witnesses and elementary arithmetic otherwise. The entire conjecture is NOT proved. This closes a precisely defined unbounded input domain, not all one-mixed-point configurations.

## Statement

Let 3<=a<=b<=c<=(a-1)(b-1), excluding (3,odd,odd) with b=c. Put
L=a+b-2, D=L+c, r=ceil(abc/D), sigma=rD-abc, r=cq+R, 0<=R<c.
As in the retained canonical allocation, eta=c mod 2, p=(c-3eta)/2,
epsilon=floor(2R/c), k=R-p epsilon.
If q=1 and k=1, Friedland's rank formula follows for every a>=5.
The same proof covers a<=4 except possibly the infinite family
(4,6h+3,10h+2;15h+4), h>=1. No general a<=4 rectangular theorem is assumed: the accessible BFZ primary text explicitly cites the square cases, while the FormalConjectures commentary asserts the broader range without giving its proof.

## Arithmetic exhaustion

If epsilon=0, then R=1 and r=c+1. If c is odd and epsilon=1, k=1 would force R=(c-1)/2, inconsistent with epsilon=1. Thus the only other branch is even c=2p, epsilon=1, r=3p+1.

For r=c+1 let Delta=(a-1)(b-1)-c>=0. Direct expansion gives sigma=L-c Delta.
Since L<=2c-2, Delta<=1. If Delta=1 then c<=L implies
(a-2)(b-2)<=2. Only (3,3,3) and (3,4,5) occur; the first is excluded, the second is explicitly certified below. If Delta=0, r=(a-1)(b-1)+1. At each fixed rank-one pair y_i z_i the annihilator of its matrix tangent has dimension (a-1)(b-1); the other r-1 radial evaluations generically fill this annihilator's dual, by projection to the two quotients and coordinate rank-one pairs. The finite product of nonzero minors gives simultaneous vanishing of every such annihilator. In the tensor conormal each slice vanishes on all r radial pairs; contraction with each first factor must then vanish by the two long arms. Choose first factors spanning C (dimension c<=r); the conormal is zero. This also proves the known boundary without needing an external rank claim.

In the remaining branch c=2p, r=3p+1, put d=2ab-3D-2. Then sigma=L-pd. If d<=0, the retained exact pair formula at three own labels and r-3 external first arms gives zero conormal on every plane; product of the nonzero local minors on the actual shared factor space gives full span. Here a>=4 since a=3 implies 3b/D<3/2 and hence r<=3p, contrary to r=3p+1. For d>0, sigma>=0 implies 1<=d<=3 since L<=4p-2.
Solving for c gives 3c=(2a-3)b-3a+4-d. Also c<=2L. Therefore (2a-9)b<=9a-13. For a>=5 and b>=a this forces a<=8 (for a>=9 the quadratic 2a^2-18a+13 is positive and increasing). Exact inclusive bounds for b are 32,13,10,8 for a=5,6,7,8. The code enumerates every d=1,2,3 and checks parity, critical range, exact ceiling and sigma. The only nine triples are:
(5,6,10;16), (5,12,24;37), (5,18,38;58), (5,24,52;79), (5,30,66;100),
(6,7,16;25), (6,9,22;34), (6,11,28;43), (6,13,34;52).
All have d=1. This is a derived exhaustive bound, not an empirical cutoff.

For a=4, d=1 gives b=6h+3,c=10h+2,r=15h+4, h>=1. These satisfy sigma=h+4<D, and the ordered critical conditions. For d=2, parity/integrality give b=6h+2,c=10h; sigma=4-4h forces h=1, hence (4,8,10;16). For d=3, b=6h+1,c=10h-2 and sigma=6-9h<0 for h>=1, impossible. The exceptional finite case is certified too. The d=1 infinite family remains unproved by this work.

## Exact certificates with all factors shared

Write V=ann span{y_j tensor z_j} in the a by b matrix dual space. Let G_j:V -> A* direct-sum B* be the two gradient evaluations F(-,z_j),F(y_j,-). Use c/2 planes with three pure first directions (1,0),(0,1),(1,1) each. Label r is one actual mixed point with first component (1,2) in every plane. The dual of the full tensor tangent system is exactly the direct sum of pair residuals
K_i={(F,G) in V^2:G_{3i}(F)=0,G_{3i+1}(G)=0,G_{3i+2}(F+G)=0}
(using zero-based label indices), subject to sum_i G_last(F_i+2G_i)=0. All local radial conditions use precisely the same r pairs. Thus injection of the concatenated mixed evaluation matrix gives zero conormal. The singleton proof for (3,4,5) uses one own point per coordinate and mixed first factor all ones, giving K_i=ker G_i and mixed sum G_last.

verify.py fixes all long factors by a SHA-256 sequence, without rank-dependent retries, and does exact modular row elimination and kernel checking. Both primes 1009,1013 use identical integer factors. On all nine cases the radial rank is r, every pair kernel has dimension 1 and the mixed map has rank c/2. For (4,8,10) the pair kernel dimension is 2 and mixed rank is 10; for (3,4,5) the singleton kernel dimension is 1 and mixed rank is 5. All 22 checks passed locally. The computed conormal is the actual original conormal modulo the prime, so zero conormal proves a nonzero integer full-size tangent minor, which remains nonzero over C. No geometric Lean check or official submission. The dimension-count lower bound gives the claimed generic rank in each case. These results establish explicit witnesses but make no claim of literature novelty.

Local executed verify.py SHA256 2453d18e5f5bb64ea1b94de2488b461e61fccba72616477f3248b00b78c9c508; local output JSONL SHA256 b6a51161bfcde2d9d8bf8a0a8147219fed5f858a6c792ffa94979d75698b31bb.
Reproduce: OPENBLAS_NUM_THREADS=1 python verify.py.
Results (each at both primes), format: mixed rank / full tangent rank:
(4,8,10):10/320; (5,6,10):5/300; (5,12,24):12/1440; (5,18,38):19/3420; (5,24,52):26/6240; (5,30,66):33/9900; (6,7,16):8/672; (6,9,22):11/1188; (6,11,28):14/1848; (6,13,34):17/2652; (3,4,5):5/60.

## Why an identical-template growth attempt for the remaining family fails

For (4,6h+3,10h+2), use h groups of five planes, each group having 15 own labels, plus one base plane with 3 labels and the common mixed label. Split the b-space as Z0 (dimension 3) plus h spaces Z_g (dimension 6). Suppose group g's label z-factors are in Z0+Z_g, the base/mixed z-factors are in Z0, and all groups repeat the same ordered y-factor template. In a plane i, the three own C-arm conditions cut out a subspace R_i of the 8-dimensional P_i* tensor A* with dimension at least 5. On any other Z_g the 15 radial pairs would need to impose 30 conditions on R_i tensor Z_g*. At the three matching y directions, the radial evaluation has rank at most 1 on R_i (one own x direction annihilates it). Thus these evaluations impose at most 27 conditions. There are at least 3 conormal dimensions supported in each such external sector, satisfying every pure and radial arm. These sectors are a direct sum across i,g. The baseline has at least 15h(h-1) conormal dimensions, before the two mixed long arms of capacity L=6h+5. For h>=2 this exceeds L, so identical templates of this specific form cannot fill. Allowing genuinely varying y templates evades this obstruction; its global rank is not established. This is not a defect of the unrestricted tensor.

Dependencies: ../ relative to 2026-12-09, see ../2026-12-08/shared-factor-first-order-completion/local/PROOF.md under Research (the exact pair baseline), ../2026-12-08/uniform-core-and-global-closure/global/PROOF.md (canonical allocation). Friedland arXiv:0805.3777, AOP arXiv:math/0607191, BFZ arXiv:1912.06854v4. Latest ledger read; no archive-wide reproof. No full conjecture, q>=2 mixed cases, general a=4 rectangular cases, official acceptance, or new Lean verification claimed.
