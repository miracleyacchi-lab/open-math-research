# Exact two-auxiliary marked (3,4,C) t=w=0, all u,v, C>=2

Paper-level unbounded exact affine rank and defect classify. Actual dimensions (3,4,C), no ordinary or C-direction aux, u first (A3) and v second (B4) auxiliaries. C>=2. Put r=(3C−v)_+, s=(4C−u)_+. Exact generic conormal
    if r<=3: delta=r(4−u)_+;
    else if s<=4: delta=s(3−v)_+;
    else: delta=(12C−3u−4v)_+.
At both heavy conditions formulas coincide (zero), and equality r3 or s4 gives raw expected. C1 matrix formula previously proven, not extrapolate. No full AOP/Lean. True defects precisely endpoints r∈{1,2}, u∈{1,2,3}, or s∈{1,2,3}, v∈{1,2}, within stated C>=2 (from comparison of positive expressions; if either r or s0 full, if other label count0 no defect). Not inferred from finite failures.

## 1. Heavy side exact actual common conormal

Each B aux fixes actual x∈A,z∈C, varies entire B factor. Thus all four B-columns share SAME common R in (A⊗C)^*, annihilator of v actual pure x⊗z labels. Generic dim R=r by pure spanning. If r=0 full. If 1<=r<=3, evaluation at generic actual z' is injective R→A*: its kernel is R∩(A⊗(C/<z'>))^*, latter before R intersection dimension3(C−1). Holding z' fixed, v pure x,z projected restrictions span its dual; v>=3(C−1) so generically no intersection. This true rank-open depends on shared B marks and actual z', not arbitrary relative subspace. For u actual A aux fixed y∈B,z', intersect each evaluation-injective open with true R rank and generic y-list rank. For conormal array (F_1,...,F_4)∈R^4, its actual A condition is evaluation at z' of linear combination Σ y_j F_j; injectivity makes equivalent to Σ y_j F_j=0 in R. Generic u genuine y vectors span min(u,4), giving delta=r(4−u)_+. Symmetric argument if s<=4 after A aux (each three A rows shares same annihilator in B⊗C), evaluation at generic z' injective by u>=4(C−1), then B aux impose x-linear combos in common s-space, delta=s(3−v)_+. At both heavy C>=2 implies u>=4,v>=3 (indeed u>=4C−4,v>=3C−3), so both zero. At r=3,s=4 boundaries agree with raw expectation. This also proves exact upper and explains true edge defects.

## 2. Both-light central proof

It suffices to cover inclusive central u<=4C−4, v<=3C−3 (boundary covered and expected). True conormal raw lower bound (12C−3u−4v)_+ simply each A/B aux adds <=3/4. A-only 4 A labels with one free C coordinate can fill all 3x4 there (their actual y form B basis); B-only3 B labels with one coordinate fill likewise. Each gives 12 added rows and removes 1 C slot, leaving exact independent conormal parts; no shared radial data (n0). A/B single aux per slot contributes rank3/4. 

If raw excess, can cap u to min(u,ceil((12C−4v)_+/3)) retaining raw saturation, append removed excess after exact attainment. For C>=5 repeatedly:
- if v>=3 and u<=4C−8, remove B tile C−1,v−3. Child central thresholds valid u<=4(C−1)−4, v−3<=3(C−1)−3. Equal capacity/raw decrease12.
- otherwise if v>=3 and u>4C−8, cap implies u<=ceil((12C−4v)/3)=4C−floor(4v/3), so v<6, and u>=4. Then v<=5<=3C−6; remove A tile C−1,u−4, valid child central thresholds. Equal capacity/raw decrease12.
- if v<3 and u>=4, same A removal (v<=2<=3C−6).
- otherwise u<=3,v<=2 hence at most5 labels<=C, assign distinct slots, independent full rows.
If u0 or v0 may use direct pure-label rank; loop still valid. Each step maintains actual C>=4 and correct central thresholds. Continued until solved or C<=4. For initial C2/3 no bulk. C1 boundary never used by central recurrence.

Finite C2,3,4 central rectangles u∈[0,4C−4],v∈[0,3C−3]. As previous exact tile proofs, need only maximal underabundant and minimal overabundant profiles coordinatewise, given raw3u+4v vs capacity12C. Exact full raw at maximal under implies every smaller via deleting actual whole labels; exact saturation at minimal over implies larger by appending actual labels. Exclude u+v<=C already solved by independent single actual aux per C coordinate. Exactly 18 bounded frontier profiles, all actual GF1009 witnesses pass. Prior tiles elementary no finite computation needed. Thus both-light exact for all C by proved disjoint slot decomposition and finite residues.

## 3. Evidence, scope

WITNESSES.json actual A/B test marks and C factors for 18 profiles, actual rank; independent pure-Python verifier reconstructs required frontier exact list and each literal actual full A/B aux row (tensor row order C,A,B). Nonzero modular minors lift to characteristic zero, actual dimensional upper known. No unsupported arbitrary evaluation geometry. Exploratory failures outside central not in proof: heavy exact formula explains them. Comparison to binary C2 and permuted C3 rank proofs consistent; proof above self-contained all C>=2. Matrix C1 covered by separate exact projector formula; no claim n1/2 or ordinary t>0. 
