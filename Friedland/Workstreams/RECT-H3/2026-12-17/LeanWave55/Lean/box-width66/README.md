# FORTYEIGHT §1 width comparator

**M.** `Route65.wide_of_leaf` converts **every** wide leaf in the 741-record binary cover to the actual inequality

    s≥6,  W=s(s−1),  Y²+2WY ≤ M L W

with the original five-piece M: 3 through s=9, 7 through 14, 13 at 15, 10 through 19 and s−9 above. All variables are natural. The exact assumptions are stated in the Lean source; use t=L, E=ab−R=sL+Y, Y+s(s+1)≤L. No floating threshold, rounded critical value or claimed full rank is an input to the test.

For each row with axis upper bound A and integer numerator z for the aspect upper endpoint z/32, take B=A+floor(zA/32)−2 ≥ t. Each comparison uses integers D>0 and U with DY≤Ut. The single checked inequality U(UB+2DW)≤D²MW implies D²Y(Y+2W)≤D²MWt. The four ways to establish DY≤Ut are:

1. The row's upper ratio with denominator 80, minus s.
2. The canonical budget Y+s(s+1)≤t≤B, giving BY≤(B−s(s+1))t.
3. If b≥4a, use b<3(c−t), t≥b, so 7b≤3(t+c) and thus 7E≤3at.
4. Additionally if b≤144a then b≤156(a−2) since a≥48. Hence 183b≤78(t+c), giving 183E≤78at.

Write the last two estimates using the same critical inequality E(t+c)≤abt, proved from E+R=ab and Ec≤Rt. All 31 layers are checked by definitional reduction (`decide +kernel`); the row checks and geometric meaning are not conflated.

**O.** The §1 width-to-tangent construction is still required. No H3 terminal, mixed or submersion conclusion is claimed. The tag proof imports the matching BoxCore65/BoxRows65 source and Coverage.lean only; use INPUT_SHA256 for their hashes. Compile Lean 4.33.1 with the imports on LEAN_PATH using `lean -j1 -M3130 -DwarningAsError=true --root=. -o BoxWidth66.olean BoxWidth66.lean` then `leanchecker -v BoxWidth66` against the built imports. This is not an external checker audit.
