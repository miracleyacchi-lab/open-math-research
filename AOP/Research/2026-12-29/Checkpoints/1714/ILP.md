# Exact balanced-row two-type arithmetic and fixed-variable width-count ILP

Parent proof SHA256 82bc3970a80fe16f60d163105e5c1e897dc272cd357f053c50fcd0e120fd5296; unchanged. This is an exact restricted arithmetic dispatcher consuming its actual rank theorem, NOT an extra tensor-rank inference.

## 1. Exact table existence for balanced d-row totals, no graph flow needed

At given critical endpoint n, write n=d m+H (0<=H<d). Choose H actual rows of total N_H=m+1 and D_L=d-H rows of total N_L=m. (If H=0 only low rows present.) For any chosen column type (physical slab width q, total ordinary count s, repair binary or local-direct), compute the integer owner intervals [a_H,b_H],[a_L,b_L] from parent §1 for these row totals, provided aggregate column sign correct. Discard type if either interval empty in a NONEMPTY row group.
For one such actual column the sum X of its owner counts in H high rows has exact allowed integer interval
   lo=max(H a_H, s-D_L b_L), hi=min(H b_H,s-D_L a_L).
If H=0 use zero for both H products, and omit empty-group checks; similarly if other group empty. If lo>hi discard type. Necessity direct by row groups and total s. 
For any prescribed list of actual columns j, a full table with these intervals and row totals exists IFF
   sum_j lo_j <= H N_H <= sum_j hi_j,
assuming also sum_j s_j=n. Necessity trivial. Sufficiency choose each X_j in its interval with exact sum H N_H by greedily distributing increments above all lows. Then in high group (H>0) place floor(X_j/H) in all H rows of column j, plus one in X_j mod H distinct consecutive rows on a cyclic list of those same H actual rows, starting after previous extra assignment. These all lie in [a_H,b_H] because H a_H<=X_j<=H b_H. Since sum X_j=H N_H, the total cyclic extra visits is divisible by H, so EACH actual high row has exactly N_H owners. For low group independently do same with column totals s_j-X_j and D_L rows, exact sum D_L N_L. Every actual column has s_j, every row has its required N total, all true cell constraints. This is deterministic exact integer construction; no theorem that arbitrary table signs must pass this balanced-row restriction.

## 2. Small fixed-variable exact width-count dispatch

Prescribe a finite set Q of allowed widths (e.g. {2,3,4}) and corresponding actual marked direct gates. Allow q=2 binary repair and optionally q=2 direct, for other widths direct unless independent oracle added. Restrict column populations for each physical width q to s=floor(q n/C) or ceil(q n/C), duplicates removed. (More specified integer s candidates can be added without changing proof.) For each type (q,s,repair/direct) compute aggregate sign, high/low cell owner intervals and [lo,hi] as §1, retaining only valid types. Let c_type be nonnegative INTEGER counts of physical columns of each retained type. Exact existence of a width partition and supported population table within these specific restrictions is equivalent to finite integer linear system
   sum_type q c_type = C,
   sum_type s c_type = n,
   sum_type lo_type c_type <= H N_H <= sum_type hi_type c_type.
Necessity evident. Sufficiency instantiate c_type columns and choose high group totals by exact interval sum, then construct actual rows by cyclic method. No exhaustive scan over all C width compositions: for Q={2,3,4} this has at most 6 nonnegative variables (8 if including both q2 repair/direct), exact integer linear constraints. A certified solver witness is checked by just these integer equations/inequalities, not numerical tensor calculations. An infeasibility claim is only about this explicitly restricted integer system (balanced rows plus listed column counts), NOT about expected geometric rank.

Construction can be compressed: distribute needed total high-group increment among each type with total capacity c_type(hi-lo); within a type with width hi-lo>0 use as many columns as full saturation as possible, at most one partially filled column, rest at low. For width0 all fixed. Thus at most three subtypes per original type, plus cyclic formulas for row visits; no enormous stored array required. Actual mathematical support and phases still exactly defined. At each critical rank, any successful witness yields real proof by parent physical theorem; success at both gives all ordinary ranks. No unverified Lean or full AOP claim.
