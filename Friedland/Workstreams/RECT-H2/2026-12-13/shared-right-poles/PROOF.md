# Realizing the multiple-pole right matrices in rectangular H2

The notation follows Compression and the local argument in §5 of the unbalanced-chain manuscript. Use $a,g,u,d$ for the cardinalities denoted there by $A,G,B,D$. They are local parameters. The first axis of the original tensor remains 3. The dimensions at quotient zero are
$$q=5a+2g,\quad b=3a+g,\quad p=4u+d,\quad T=3u+d.$$
The joint proof requires one actual right chart for all poles and a left prescription on a nonempty open set.

## The single right chart

Choose mutually distinct nonzero nodes $x_{bt}$ for $0\le t<4$ and $z_l$, all disjoint from the poles $\lambda_i$. Let $f_b(X)=\prod_t(X-x_{bt})$. With fixed weights $\beta_{bl}$ define $N_i$ of size $d\times u$ by
$$
N_i(l,b)=\frac{\beta_{bl}\lambda_i f_b(z_l)}
{(z_l-\lambda_i)f_b(\lambda_i)} .
$$
Theorem simultaneous constructs the actual right parameters and verifies regularity at every pole. The same triangular evaluation inverse works for all of them. For the given $g\times a$ left matrices $M_i$, the compressed map is $Z\mapsto\sum_i M_i Z N_i$. Theorem projected_dimension identifies its rank and nullity by writing out the matrix with entry $\sum_i M_i(r,j)N_i(l,b)$ at row $(r,b)$ and column $(j,l)$. Thus a lower bound of $ad-(4u+d)$ on this rank suffices. Theorem of_rank still requires the left open condition and this rank bound.

## Up to three poles

The coalesced specialization $N_i(l,b)=s_{bi}V_{bl}$ permits arbitrary nonzero $s_{bi}$ and a single common $V$. At a common low node $z_0$, prescribe
$$
f_b(\lambda_i)=\frac{\lambda_i}{(z_0-\lambda_i)s_{bi}},\qquad
\beta_{bl}=V_{bl}/f_b(z_0).
$$
The monic quartics have simple pairwise disjoint roots avoiding zero and the indicated nodes. QuarticReal contains the finite exceptional set argument, the identification with nodal polynomials, and separation of the low nodes along a straight line preserving the rank of a nonzero minor. The functions in this calculation are the right entries above. theorem realize in the PoleCompression namespace proves the transfer from ScaledData to ChartData and of_scaled gives the original partial tangent witness. There is no conclusion that all right matrices can be freely prescribed for arbitrary numbers of poles.

## Keeping the low nodes separated

When $a n\le g$ and $u(n+1)\le d$, select distinct left rows indexed by $(j,i)$ with $j<a$ and $i<n$, and distinct low slots $(b,t)$ with $b<u$, $t\le n$. Suppose the selected left rows pick the entry at input $j$ only for their assigned pole $i$. Assign weight one at the slots of the corresponding right group, zero elsewhere. A linear relation on the selected output rows, tested at a fixed input $j$ and slot $(b,t)$, becomes
$$
\sum_i c_{jib}\frac{\lambda_i f_b(z_{bt})}
{(z_{bt}-\lambda_i)f_b(\lambda_i)}=0 .
$$
Divide by the nonzero factor $f_b(z_{bt})$. A sum of $n$ simple fractions vanishes at $n+1$ distinct arguments. Clearing denominators and evaluating at its poles forces every coefficient to vanish. Theorem separated_rank proves rank at least $anu$ for the actual separated right chart. Thus the remaining rank budget is met if $ad\le anu+4u+d$. Theorem of_channels constructs all the right parameters from the left data.

For example $c=2b-4$ with $b\ge13$ gives $r=2b-2$. Put $a=u=2$, $g=b-6$, $d=2b-10$ and $n=\lfloor g/2\rfloor$. Both numerical conditions are satisfied. Theorem penultimate therefore needs only LeftChannels for these parameters. It does not assert this hypothesis. This matters already at $(13,22)$.

Theorem exact_of_explicit retains the positive-quotient and narrow-block premises. It allows the three alternatives ChartData, ScaledData and LeftChannels with the stated inequalities. None of these alternatives is asserted universally.

## Sources

The working sources for the interpolation, quartics, node separation and triangular right chart are in [ResearchVerification/Friedland/RectH2](https://github.com/miracleyacchi-lab/open-math-research/tree/eec4bce2c1dd79ac2403a29235b89c4c200f2b8f/ResearchVerification/Friedland/RectH2). The proofs use the definitions already present in RectOpen and Compression. The new implications and specific pole allocation are in ActualCauchy, ThreePoles, Allocated and Channels. See ChartAudit and ChannelAudit for the hypotheses.
