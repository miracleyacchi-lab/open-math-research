# Two fixed multiplicities suffice through every offset δ≤js

For strict H3, set a=s+2, A=a−j and E=jL+δ. Suppose 2≤j<a/2,
1≤δ≤js, j≤2m, m≤j. Assume ℓ≥2 and actual marked charts
Scaled a q (j*q+u) 1 (q−s) for u=1,m and every q≥ℓ.
Then Many.all_layers proves GridSpan at R for every
b≥max((js+2)ℓ, 2ja s²). There is no residue condition on b,
c, δ or the slack. The sharper Many.funded uses only b≥(δ+2)ℓ
and Aδ≤j(R−jc) in place of that wide bound. Geometric realization
of both chart species is a premise, not an output of these modules.

Proof mechanism: write n=R−jc=xm+t with 0≤t<m. For δ≥m, the exact
ceiling funds the total rounding loss of all x+t packets, giving
c≤x floor(mL/δ)+t floor(L/δ). The lower bound (x+t)ℓ≤c permits
a simultaneous assignment of widths. Each resulting cell is paid
from its own actual chart by pure-arm continuation, and the common
rank split and integer grid join are used. If δ<m the old unit
branch applies. The conclusion never follows just from counting.

Lean 4.33.1 with WideForest39 and WideForestAll39 available. In
order WideForestManyBill39, WideForestManyCells39, WideForestMany39
run lean -j1 -M4600 -DwarningAsError=true -o X.olean X.lean and
leanchecker -v X. Logs are the compiler and axiom checks only.
