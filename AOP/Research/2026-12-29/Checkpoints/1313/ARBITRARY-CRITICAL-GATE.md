# General actual two-binary rectangular rank gate at arbitrary critical counts

2027-01-02 JST. Extends PROOF.md SHA 979c73d5159b435f6ebc2cc8942ac32133e7e4fd1ff591b7321615c4b0dc0d23 without assuming R=2b+d-1 or -2, nor balanced split a,e. Same actual Cauchy group rank proof, now exact combinatorial sufficient gate. No numerical tensor tests or universal classification.

Take b>=2,c>=b+1, physical (2,2,b,c). Choose any ordinary R and split R=t_1+t_2, t_1=b+a,t_2=b+e, a,e nonnegative, b+a,b+e<=min(c,2b), and a,e<b (exclude zero row quotient; special endpoints need separate proof). For transfer from source a to receiver e define
   K=c-b-e>=0, r=b-e>0, t=b+a.
Opposite core quotient after genuine generic target row plane and C marks is dimension r*K. Source actual core kernel dimension t*a, incoming radial count t. Need augmented source radial+cross derivative (t*(a+1) columns) to fill or be independent in opposite core quotient. Prior group lemma applies without change: a group of g ordinary indices and eta in {0,1} extra source owner has actual generic realizable rank min(r,(a+1)(g+eta)) when projected to one assigned Y coordinate; shared actual marks/group-witness rank opens intersect. If group has g=0 and eta=1, formula still true (no ordinary radial row pivot, extra owner columns v_h + d vector as proved using rational functions constant and1/t; enough rows). Empty group gives rank0.

## Lower independent gate (both directions separately)

Assume K>=1, q=floor(r/(a+1))>=1,
    K>=a,     t<=K q.
Then partition t owner labels into at most K groups of size<=q, with at most one of the a extra labels per group (place extras separately, fill remaining ordinary arbitrary; allow empty groups). Choose Y projections coordinate group labels. Number nonempty groups U can be chosen max possible min(K,t), e.g. split groups if spare empties (still at most one extra and <=q); since t<=c and K=c-t_2, have t-U<=t_2. Thus true source last-vector independent lifts exist (kernel of prescribed projection dim t-U fits target t_2 core last span). Each group augmented columns independent by exact lemma. Direct sum Y group axes yields total augmented independent; opposite incoming source radials independent and cross injection actual. Require same conditions with a,e swapped. Then global lower truth via core block+derivative Schur as PROOF.md, as long actual R S<=N (otherwise conditions cannot supply independent all raw). 

## Upper full gate (both directions separately)

If K=0 receiver core already full (C/C'_0 zero). If K>0 set q=ceil(r/(a+1)). It suffices
    K q <= b + min(a,K).
Use all b ordinary owner labels and at most min(a,K) of extra source labels, partition some of them into K groups each size>=q, at most1 extra per group (extra omitted if needed). Actual grouped augmented columns span whole row quotient each, hence opposite core quotient full. Unused source extras can be given arbitrary Y projections (their actual tangent columns not required in this augmented witness). At least K projection groups used, t<=c ensures independent source last lifts as above. If some group g=0, eta1 allowed and lemma valid. Require same conditions swapped (K=0 direct full allowed). Then upper critical or any R with RS>=N true full; derivative from actual source core kernel subspace suffices regardless additional true split kernel. 

## Scope and potential arithmetic use
For b,d=c-b with d>=2 previous theorem's balanced a,e gives upper exact whenever R_+=2b+d-1 and lower under its sizing bound. More generally actual R floor/ceil varies near 4bc/(b+c+1), and a,e may be chosen by finite exact integer test of the displayed gates (no tensor sweeps). Near aspect c/b=1+2/q0 with bounded integer q0, row budget r/(a+1) approaches q0, so arithmetic can potentially give linear-width gap families when rounding simultaneously permits both directions. This is only sufficient gate, not claimed automatically. For large aspect c≥~3b, a+1>r possible, lower per-owner injection gate impossible (true opposite row quotient too small for that group's t*a relations), needs different geometry. Known unbalanced flattening regimes separate. 

All rank assertions consume actual original q,t_i,extra-star pure marks and literal independent C lifts, no fake quotient directions or arbitrary core regrouping. No Lean, no global AOP claim.
