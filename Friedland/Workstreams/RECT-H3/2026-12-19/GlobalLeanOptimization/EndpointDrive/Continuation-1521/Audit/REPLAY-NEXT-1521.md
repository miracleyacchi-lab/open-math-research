# G9 1521: exact wide arithmetic, mixed frontier, and native P38 consumption

## Official cut (not queued until native P38)

`OfficialAfterD2AndG9Wide1521.lean` SHA256 030439ff3166c703849ef92549f8b9dfb2ee1d5e27663a95811f8ed1a566c0ef consumes authentic `official_after_g29_and_d2_both_0203` and both independently accepted geometric Valids. Exact new scope target is `afterHit (afterHit scopeAfterG29D2Both0203 thirdG9EvenWideHitP371300) thirdG9OddWideHit1444`. Cap and Ends are the authentic definitions; no replacement root or dropped ancestor cap. Pending: native P37/P38 relink, strict + independent checker, then exact Scope/Cap membership where necessary. No official cut currently.

The old `thirdG9PureHitNext` source at immutable commit 51158e9def41f86190931cd2f2287763597551c4 (Continuation-2045/Third/Verified/OfficialAfterG9Pure/OfficialAfterG9Pure.lean; blob 5ea67ff2ca05db6efac0e97406b9d460925d6d3b) is exactly the two literal points (13,90,104) or (13,91,105). New odd mode does not overlap: at a=13 the bound 6≤t and 2t+1≤13 forces t=6. For the first point q≡0 mod5 from the exact original rank and roster, against 1≤q≤4. The second has (t−1)(L−t)=480 even. Other ancestors have not been proved disjoint. Even/odd wide modes are disjoint by uniqueness of t: t(L+1−t) strictly increases on 4t≤L. Then 1≤q≤t−2 determines q modulo t−1, and v,u are fixed.

## Exact minimum roster arithmetic

By the exact lower bound for expected=ceil, writing w=L−t+1 and B=(t−1)u+q, one has [t(t−1)−1]c<(B+1)L. D odd forces t even, L odd and w even; wide v≥w/2 and 4t≤L give c>3L/8. This excludes u≤1 (coefficient times 3/8 >2(t−1)). If u=2, t≥10 excluded by analogous 3(t−1) bound, t=8 by c≥(L−1)/2, and t=6 by exterior arithmetic: c≥(L+1)/2 and 29c<(11+q)L force q=4 and L>29. Then (a−6)(b−6)=6c−20 with both factors ≥7 gives 29(7L−99)<90L hence L≤25, contradiction. Thus even-u exact wide Hit automatically has 2≤u/2; the staged no-min variant is logically equivalent, not a new official exclusion. Outside current wide and size hypotheses no claim about lone pairs.

Odd u≥3 is not arithmetically empty: (14,117,155;894), L=129,E=744,D=615, (u,q,v,t)=(7,1,147,6), exact ceiling and unrestricted plateau (rank at c=156 is 897), but native P37 Scope unknown. Its specific mixed bin is original axes 6 and 7. t=4,5 local ordinary geometry exists but no integrated current wide theorem; t≤3 outside that geometry. Smaller donor counts, inadmissible q and width hypotheses are separate.

## Staged mixed proofs and real gaps

- `ThirdG9MixedReceiverRows1521`: actual shared row fibre is the final ordinary singleton and special owner, exactly two distinct original axes.
- `ThirdG9MixedSpecialTag1521`: special head retains true actual local labels; three removed labels are its opposite ordinary head, last and penultimate incoming labels.
- `ThirdG9MixedSpecialRank1521`: consumes old rank-one margin and exact occupied special rank≥2 payment with actual floor-shaped slot; yields the untransposed special P normalized rank. It requires original labelled slot flags, floor mass and e-directions.
- `ThirdG9MixedFloorReadback1521`: preserves original retained book; temporarily individualizes every ineligible label into a dummy singleton, pulls back the accepted floor placement only over identical qualifying fibres (no change of width or ordinal order of those fibres), proves exact original legal flags, floor mass and hNone. Special's omitted bridge donor must be excluded from eligibility.
- `ThirdG9MixedFirstBin1521`: actual first normal bin anchored to contain whole omitted donor and all special stock, with distinct intact seed; remainders exactly partition physical stock and retain chronological donor chunks. This is essential so mixed ordinary Q uses no special mark and omitted donor lies outside its own bin.
- `ThirdG9MixedTailReserve1521`: with real residual bin and no special block, H+1>2T forces a complete outgoing native t-donor; removing original weight-1 leaves exact H for Q. No ordinary pair theorem can assume the same reserve label is also a chosen ordinary one.
- Remaining: build full ordered residual wants of m−1 normal D then mixed H+1, pick clean reserve/seed from each normal tail, route cycle of m+1 bins, instantiate floor hNone/actual pay and full masks, prove ordinary mixed retained mass with deleted inactive special fibre, and apply special-P / ordinary-Q actual paired local from one raw coordinate family. Normal pairs need port of actual pair readback to m+1 bin cycle, reusing both verified rank consumers. No whole mixed hLocal or GridSpan yet.

No independent Lean invocation or Git publication from this lane.
