# Near-square Rado deletion: shift-slice zeros on expansion and exact per-deletion inequalities

30 December 2026. New exact support amplification of AOP-2-OneBase-Rado-RestrictedZeroThird-NearSquare-ExactLambdaTwoSeam.md and all-block count addendum. Pinned primary external proof read directly at the-omega-institute/trureturing f5a925080b2b5ea21072ebddf2b08b5323cb09dc; no local independent Lean kernel check. This changes only sufficient restricted-moment zero-row gate, all actual low/raw/literal Rado geometry inherited. No numerical global cutoff.

## 1. Exact zero rows from shift slices on expanding left

Primary ShiftPencilBlocks.lean lines128–132, 453–468 defines blockLength p alpha beta short p/long p+1, arrow0 block diagonal rectId(L,L+1), arrow1 block diagonal shift1(L) = shifted identity with rows i at columns i+1. Standard widthTwo witness lines535–546 uses threeSlices(arrow0,arrow1,0) on left, transposed arrows on right; different_depth_witness lines567+ uses that witness or exact witness_swap. LongReservoir.lean lines113–114 and651–652 and ReservoirSchur.lean lines916–917 explicitly use these SAME first two shift slices for all three-channel nonzero-defect witnesses. Previous source checked typed-slice reindexing and witness_swap are exact simultaneous permutation/exchanged transpose, not arbitrary basis transformations. Thus on an expanding left H>S, first two actual slices are transposes of these block-diagonal contracting shift arrows for its own sorted parameterization. Each transposed rectId has one zero output LAST row per block; each transposed shift has one zero output FIRST row per block. These rows from all alpha+beta=b0=H−S disjoint blocks are jointly zero. Therefore at least b0 zero left output rows in ONE chosen slice (either shift). Simultaneously permute channels to make that slice channel0, and left output indices to chosen t labels, as prior. This is a genuinely actual sparse support property in addition to prior third-slice count >=p+1. 

Consequently for any expanding left H>S (opposite right, both sorted ratios in (1,2)), **if H−S>=t** then the needed t zero rows exist regardless of p. On contracting left H<S retain prior p>=t+1 or improved exact all-short count. If same direction or square, use pure first channel and all other zero as previous. 

## 2. Uniform per-deletion sufficient test avoiding former product of independent maxima

For one-base/multibase residual seam let h,z0,T,E,D and m0=ceil(D/E)<z0 as exact parent, right min(E,T)>|E−T|. For each needed deletion integer t=0..m0 set H=h,S=z0−t and delta=z0−h. Thus S−H=delta−t. For any actual t:
- if t=0, no zero rows required; ordinary width3 maxrank under both sorted ratios<2, or easy same-direction/square.
- if delta−t>0 (left contraction), sufficient h−1 >= (t+1)(delta−t). This ensures p=floor[(h−1)/(delta−t)]>=t+1 and near-square left. 
- if delta−t<0 (left expansion) and delta<=0, then H−S=t−delta>=t; shift-slice zero rows above suffice (still check left ratio<2).
- if delta−t<0 and delta>0, then H−S=t−delta<t. Hence sufficient S−1 >= (t+1) t implies p>=t+1. Can instead keep tighter S−1 >= (t+1)(t−delta) when exact. 
- if equality square, trivial.

Thus a safe rational interval gate may check all integers t=0..m_upper (conservative upper covering m0), using normalized T0=1/B. Form interval S=(z0/B)-t T0 and diff=(z0-h)/B-t T0. Require S,H positive and min(S_lower,H_lower)>absmax(diff) to ensure both left ratios<2; right previous gate retained. For t>0:
  if diff upper>0 (contraction possible), check H_lower−T0_upper >= (t+1) diff upper (strict safe).
  if diff lower<0 AND delta interval upper>0 (expansion with positive delta possible), check S_lower−T0_upper >= (t+1) min(-diff lower,t T0_upper).
  if delta interval upper<=0, no expansion p gate needed, shift zeros suffice.
These are sufficient for ALL actual allowed deletions, including cases in interval with different orientation. No necessity claim. Can independently use earlier corrected global Diff gate as OR, rather than discard it. Exact normalized S and diff can use accepted correlated alpha and epsilon intervals:
 S=1−(k+1)alpha+[(k+1)epsilon−t]/B,
 diff=1−(k+2)alpha+[(k+2)epsilon−t]/B,
 delta corresponding t=0. 

The actual common B/M restricted image rank proof and literal Rado follow literally prior §3, since each subset deletion now obtains an explicit pinned width-three sparse witness with its forced-zero rows. Condition t=0 and positivity handles complete residual moment. This is exact support-based strengthening, not assumed generic zero pattern, no continuity or extra external theorem. No numerical global B promotion.