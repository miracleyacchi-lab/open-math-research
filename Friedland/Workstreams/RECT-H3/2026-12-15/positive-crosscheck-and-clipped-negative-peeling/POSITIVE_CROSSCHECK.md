# Cross-check of t=3 canonical positive closures

This is a second route, begun before the common ledger's all-canonical-positive-budgets entry was read. The latter already declares the entire positive region closed, so this is NOT counted as a new positive region. We use the existing geometry rather than independently re-proving all earlier results.

G33 section 5 works for a>=15 and L>=60 instead of L>=1000: ab>=15(L-13), so c/L>ab/(3L+1)-1>=15(L-13)/(3L+1)-1>2.89. With m<=2.5c/L+1, v=c-m, available B units >=v/2-3m-20>=c(1/2-8.75/L)-23.5 > 2.89(1/2-8.75/60)L-23.5 > L/2+3. The last strict inequality holds at L=60 and has positive slope. v>160, and u=0,q=1 implies g<1+2L/c<3. All full quotients have A>=4,B>=10. Singleton scalar gate (A-r)(B-r)>=9(L/2-6)>1.34L+20 for L>=60. The G33 intermediate and unit-only remainder estimates remain valid. This extends the arbitrary-L tail with no dimension sampling.

For remaining t=3, d=1..5, n=3c-R>0 and a>=7 (other cases are G3/G9/sliced matching), G33 bounds all L>=1000. For each L=12..999 and a=7..floor(L/2)+1, set b=L+2-a, E=3(L-2)+d, R=ab-E, require d<L-6, and enumerate exactly
 max(b+1, floor(abL/(E+1))-L+1, floor(R/3)+1) <= c <= min((a-1)(b-1)-1, floor(abL/E)-L).
This is equivalent to strict format, n>0 and E=floor(abL/(L+c)); it is not a heuristic range. Skip a>=15,L>=60, then the class-specific G33 rays, and short axis c=L or c<L,b<=3a (fixed prior proof). count.py gives 41972 initial, 34036 G33, 69 short-axis, 7867 remaining. The generated cases.json SHA256 is 844b6d17dd85bf6d8b5ea9943689997785b9126f820f66caea3845984380b747.

replay.py verifies 7866 explicit whole-star and shared-star allocations, checking ownership, actual labels, total demand, parity surplus, no repeated spending, and clean orientation. Counts d=1,2,3,4,5 respectively 2012,1893,1736,1304,921. The directed star cells have the original provenance G33/G32/G25. The scalar gate of parallel POSITIVE_T45 section 2 for one shared star applies unchanged at t=3: for j=1,2,3, A=a-j,B=b-j,D_j=(3-j)(L-3-j+1)+d, require for 2<=r<min(A,6)
 ((A-r)(B-r)-1)*6 >= (D_j+12)*floor((6-r)^2/4).
At ranks >=6 below A loss is zero; at A the injective-first-vector proof works because A>=4, and at rank one R>=L+1. The actual orientation check ensures at least one endpoint has no ordinary input from its partner. In the two-star shared triangle case d=3, there are no ordinary blocks at either endpoint, so G32 section 1's coordinate proof uses only A,B>=4 (no 3t+1 column reservation needed). All these finite gates are checked, not extrapolated.

The sole remaining format (7,23,27), R=80, is verified by literal factors in GF(1009). Every entry is an integer 0..1008 within the required grid. The radial rank is 80, quotient rank (161-80)*27=2187, so full rank=80*27+2187=4347=7*23*27. A nonzero finite-field minor is nonzero as an integer determinant and over C. literal.py replays the stored factors, not just random numerical ranks; no float arithmetic. This is an additional exact witness, not a substitute for the infinite tail.

The official paper target remains conditional on the referenced earlier unformalized geometry; no new Lean check or external review. The latest common positive proof at b31fd7834c6989113217ac922814b0a56b8ab371 already claims all canonical positive cases.
