## Addendum: the same sector from the second gap onward

The condition $D\ge32$ in (1) can be replaced by $t\ge2$, with no change to the other constants. Indeed suppose $D<32$, so $t<100$. Put $y=t-2D$, $h=R-am$ as above. The identity
$$ h=\left\lceil ay/4-\frac{at(2a-4+t)}{4(2b+2a-4+t)}\right\rceil $$
shows $1\le y\le4$ whenever $h>0$ and $|h/a-y/4|<.001$ in the stated range. If $h=0$ use G49B, the known divisible-$a$ theorem. If $h=\lceil ay/4\rceil$ one can also use the separate four-consecutive-owners theorem (under $b\ge3t+8$). In particular when $y=2$ we can assume $h\le a/2$.

Choose the $u_i$ as follows. A binary word has $h$ ones and $a-h$ zeros.
- If $y=1$, then $D\ge1$. Use a cyclic binary word with isolated ones. Adjacent sums are $0,1$.
- If $y=2$ and $D\ge1$, use exactly $\lfloor a/4\rfloor$ runs of ones and the same number of runs of zeros, all nonempty. Adjacent sums are $0,1,2$.
- If $y=2$ and $D=0$, use isolated ones. Adjacent sums are $0,1$, the zero derivative class being inactive.
- If $y=3$, then $D\ge0$. Use isolated zeros. Adjacent sums are $1,2$.
- If $y=4$ and $D\ge0$, repeat $(0,2,1,1)$ exactly $\lfloor a/8\rfloor$ times, and put ones on the remaining positions except for $a-h$ isolated zeros there, starting and ending the remaining positions with ones. Adjacent sums are $1,2,3$.
- If $y=4$ and $D=-1$, then $t=2$ and $b$ is odd. Use isolated zeros. Adjacent sums are $1,2$, only the latter active.

These cover all cases since $D=(t-y)/2\ge-1$. In every case the positive derivative sizes $d=D+u_i+u_{i+1}$ form one, two, or three consecutive integers, each occurring at least $a/10$ times by the displayed words and the bound on $h/a$. Inactive owners need no allocation and contribute only ordinary exterior rows. If the smallest and largest positive sizes are $d_-,d_+$, then $d_+\le d_-+2$ and for every target
$$ 1\le D+y-u_g-u_{g-1}\in [d_-,d_++1]. $$
In the isolated-ones case $y=1$ and the isolated-zeros case $y=3$ this just interchanges the two positive sizes. In the three-size cases it reflects the interval about its midpoint. The possible $+1$ enlargement occurs only with a single positive size ($d_-=d_+=1$).

Distribute the integer slack $\sigma$ across **all** target demands equally to within one, rather than adding it at a single target. By direct expansion
$$ x_g=m(D+y-u_g-u_{g-1})-(D+u_g)(D+y+a-2-u_g-u_{g-1})-h+u_g+u_{g-1}. $$
The second term in absolute value is at most $34(a+100)$, and $\sigma/a+1\le5m/a+1$. Thus $X_g/m$ differs from $D+y-u_g-u_{g-1}$ by less than $.01$. The total identity of §4 still holds. The ideal fractional counts from §5 are now between $m/40$ and $3.5m$, using $N_j\ge a(m-1)/10$, $d_-\ge1$, and the preceding bounds. A single active size is always one, so use exactly its prescribed demands. For two or three classes, round all but the two smallest classes as in §5, then enforce the residue modulo $d_-$ on the $d_-+1$ class as in §5. The final errors are at most $d_-+1+(d_-+2)/d_-<40$ on any entry. Consequently the integer counts are in $[m/100,4m]$.

Use §6 with the new upper bound $4m$. Each donor still excludes at most 50 provisional positions (two forbidden arcs of lengths at most $12m$ each), the bound 2404 for forbidden donors per position is unchanged, and donor degree is still at most 402. Target degree is at most ten. The outside-donor distance estimate becomes $8m$ instead of $6m$, hence the slack loss is at most $(16S/m)\,402p_0<S$ for $S>0$, and vanishes at $S=0$. The same positive edge minimum works. We have $\ell_g\ge d_h+2$ and $\ell_g\le a+t+1$, so $p_0\ge3\ell_g$.

The geometry of §§1–3 applies without any adjustment except as follows. A source with $d=0$ needs no partial-destination perturbations or derivative subgroup rank; the full pivot, ordinary rows and chain proof still work with the zero-dimensional plane. In the last case ($D=-1$), the only positive-$d$ sources are high followed by high, so at every target those sources and their full receivers have $M=m+1\ge K_g$. To apply §2 just use the edges of the Hamilton path whose origins send a positive number of labels to this target. This is a disjoint union of paths, each with both endpoints and every intermediate vertex high. Apply the same inductive prescription on each path separately. Its final vertex, if exterior, may be prescribed any generic ordinary projection as well. All low exterior owners are ordinary only and do not belong to these paths. Their bases may be varied freely before defining their quotient maps, so their projected columns are generic lists of $m$ vectors even if $K_g=m+1$. No saturation from a fixed lower-dimensional map is presumed. The ordinary maps and full normalizations at other targets are separate nonempty opens. This proves the stated extension.

The missing gap $t=1$ does not follow from this allocation alone: at some full receiver types the unclipped count is negative and deleting it may use more than the available slack.
