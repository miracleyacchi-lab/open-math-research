# Exact mixed and repeated gates, and the six-row seam

**M+C.** In strict H3 write $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $R=\lceil abc/(L+c)\rceil$, $E=ab-R$, $\sigma=RL-cE$, $t=c-L$. We give two exact **sufficient** tests for genuine tangent rank, a lower-flank theorem for $a=6,b\ge2600$, and a finite scalar replay covering the seam and reducing the rest to an explicit list. The replay on its own does not claim the ranks of that remaining list.

**Frozen inputs.** Under Friedland/Workstreams/RECT-H3 at 72f08c7bb48c600aeeb26a8b768d110bcc00f6b8:
* G49B in 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §2 and the four-owner test in 2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md.
* In 2026-12-16: interior-switches-and-wide-diagonal/CUBEROOT.md (CUBE), half-billion-and-middle-strips/MIXED_FIRST_INTERIOR.md (MIX), and core-seam-and-repeated-eigenslot/{REPEATED_EIGENSLOT,INTEGER_CENTRED,BELOW_TWO_B}.md (REP, IC, SEAM).
* five-rows-and-third-width/WIDE.md §2 (no mixed evaluation and projected supplements), FIVE.md §1 (independent representatives with deficiency). The WIDE and FIVE **numerical thresholds** are not needed.

## 1. Cyclic counts and exact local dimensions

Throughout the two tests take $a\ge5,\ t>0$. Write $R=am+h,\ 0\le h<a$. For cyclic indices set
$$
 M_i=m+\lfloor(i+1)h/a\rfloor-\lfloor ih/a\rfloor,\quad
 K_i=b-M_i,\quad d_i=M_i+M_{i+1}-b,\quad n_i=d_i+1,
$$
$$
 \ell_g=c-M_g-M_{g-1},\quad N_g=R-M_g-M_{g-1},\quad
 X_g=K_g\ell_g-N_g+\sigma_g ,
$$
where the $\sigma_g$ are **any** nonnegative integers summing to $\sigma$. Require $2m>b$, $d_i\ge2$, $K_{i+2},K_{i+3}>d_i$ and $\ell_g>0$. Note $d_i$ differ by at most one by consecutive flooring. Take integer solutions
$$
 y_i-y_{i-1}=M_i d_i-X_{i+2},\qquad y_i=q_i d_i+r_i\ge0,\qquad
 0\le r_i<d_i,\quad e_i=\mathbf1_{r_i>0},\quad p_i=M_i-q_i-e_i>0 .
$$
A common shift is free: the increments sum to zero by MIX §1. In both constructions $i+1$ is the full target, $A=i+2$ is primary and $B=i+3$ secondary. The derivative deliveries to $A,B$ are $M_i d_i-y_i,y_i$. Thus the counts at $g$ after removing own and full incoming third slots are $N_g$ exterior ordinary rows and $X_g$ derivatives, totaling $K_g\ell_g+\sigma_g$. All these counts are implemented by the genuine radial and partial limits MIX (5)–(6) or REP §3, not by replacing derivatives with free rows. At a fixed target put $i=g-2,\ j=g-3,\ K=K_g,\ \ell=\ell_g$.

## 2. Exact mixed test

Require at every vertex $u$ that $2d_u\le M_u$ and any three distinct incident intersection dimensions $D_{uv}=M_u+M_v-b$ sum to at most $M_u$. Require $p_u,q_u\ge n_u$, and for each target $p_i,q_i,p_j,q_j\le K$.

### 2.1. Available geometry

Use MIX §§2–3 with WIDE §2. A mixed donor sends $d_u-r_u,r_u$ derivatives at one exceptional label. When $e_u=0$ that label is absent: use the auxiliary split $(1,d_u-1)$ in the physical decomposition of the full kernel only. In both cases the two marked $d_u$-spaces fit, the full kernel contains no coordinate line and every required rank of the auxiliary splitting is between 1 and $d_u-1\le D_{uv}$. The triple bound ensures generic directness of the three incident intersections. For the triangle-plus-leaf projection in MIX (7), two edges with common vertex $u$ not meeting $g$ have dimensions summing to at most $M_u-D_{ug}=K$. Hence the annihilator surjectivity, common quotient rows and free leaf there apply. This proves simultaneous freedom of the two active projected regular clusters and any genuine exceptional slots, including their ordinary vectors. In particular a targetwise witness need not lift arbitrary independent quotient matrices outside that incidence.

At an active donor the opposite group of size $\bar p$ has $\bar p-d_u$ freely projected supplement directions, independent of the foreground. Indeed the rank of all projected columns after adding the supplements and any exceptional vector is $\min(K,M_u-d_u+r')=K$ since $M_u-d_u=K_{u+1}\ge K-1$ and the real or auxiliary split rank $r'$ here is positive. Thus the intertwining basis extension in MIX §3 applies with no reserved common directions. At every ordinary-only donor the two supplements are freely chosen basis extensions of the two marked spaces in the physical owner. They project jointly generally since the quotient map is onto on that owner; no independence after projection is required. Ordered bases of the resulting groups can vary while keeping the foreground fixed, with embeddings induced by these bases. A remaining exceptional ordinary-only vector, if present, is free. These are precisely the freedoms in WIDE §2.

### 2.2. Regular rank minor tests

Let $P=p_i,\ Q=q_j,\ n=n_i,\ n'=n_j,\ T=Pn+Qn'$. The function **reg** of the replay lower-bounds the joint rank of these two regular clusters in any projected middle and third dimensions $k,l$. A nonpositive available dimension contributes zero. For a single cluster of $P$ labels of size $n$ take
$$
 A(k,l;P,n)=
 \begin{cases}
 \min(k,n)\min(l,P),&P\le l\ \text{or}\ k\le n,\\
 \min(Pn,\ l\max(n,\min(k,P-3))),&\text{otherwise}.
 \end{cases}
$$
The first bound follows by taking linear velocity equal to slope and coefficient plane in the ones kernel, giving the per-label ranks and either independent third slots or full middle factors. The second uses CUBE on at most $P-3$ middle coordinates when that many are needed, or the elementary $n$-dimensional witness. Each lower bound embeds in the original dimension by specialization and openness.

If $k\le\min(n,n')$ both fill every occupied middle factor and give $k\min(l,P+Q)$. If $P,Q\ge l,\ P\ge\lceil Pn/l\rceil+3,\ Q\ge\lceil Qn'/l\rceil+3$, use $\min(kl,T)$ by the private-coordinate and fractional-column pooling proof of MIX §4: the private widths $\lfloor Pn/l\rfloor,\lfloor Qn'/l\rfloor$ are at least $n,n'$, and each positive remainder has one extra witnessed direction. Otherwise take any collection of integer cuts $0\le u\le k$ and use the largest of
$$ A(u,l;P,n)+A(k-u,l;Q,n') . $$
This is witnessed by disjoint private coordinates. If $k\le n$ also allow $k\min(P,l)+A(k,l-P;Q,n')$ by projecting away the full third span of the first group; similarly interchange the groups when $k\le n'$. The code's subset of cuts only reduces the available lower bound.

### 2.3. Whole-slot tests and ordinary completion

Set $s=e_i(n-r_i), u=e_j(r_j+1), h_0=T+s+u$. Require $h_0\le K\ell$, $\operatorname{reg}(K,\ell)\ge T$ and
$$
 K+\operatorname{reg}(K,\ell-1)-T\ge\max(s,u),\qquad
 2K+\operatorname{reg}(K,\ell-2)-T\ge s+u .
$$
Here $\ell\ge2$ automatically: $M_g+M_{g-1}<2R/a+1$ and $c\ge L+1$ give $\ell>c(L+c-2b)/(L+c)-1-2/a>(2a-3)/2-1-2/a\ge2$. The displayed tests are sufficient by projecting away either or both of the independent exceptional third slots. The rank increment on taking the corresponding full middle factors is at least the displayed amount, so independent representatives give the actual $s,u$ dimensions, including the two ordinary rows when present. A zero request is ignored. Denote the resulting foreground by $H$.

The regular ordinary-only blocks have pairs (size, marked dimension)
$$
 (q_i,d_i),\ (p_j,d_j),\quad
 (p_v,d_v),\ (q_v,d_v)\quad (g+1\le v\le g+a-4).
$$
For every nonempty subset let $w$ be its total size and $v_0$ the sum of size minus marked dimension. Require $v_0\ge K$ or
$$
 v_0\ell+\operatorname{reg}(K-v_0,\ell)\ \ge\ \min(K\ell,h_0+w).
$$
Indeed each block contains the indicated number of general supplement directions. Adjoin their product with the entire third space and project the regular foreground away from them, obtaining the displayed lower bound. If the smallest single-block supplement already gives full span, the other tests follow by monotonicity. Thus every subset of blocks has available increment at least $\min(K\ell-h_0,w)$. Apply independent representatives in the quotient by $H$ to the projected block spans tensored with the full third space, repeating according to block sizes. It suffices to test whole blocks since a proper selection has no larger requested total. If necessary discard excess labels first. Each arbitrary selected vector can be replaced by a decomposable one by multilinearity of a nonzero minor. The resulting polynomial witness in ordered column variables is also nonzero on the ordered basis opens, including when one or both groups are ordinary-only. The remaining exceptional ordinary columns are free extensions with unused third labels and can complete until saturation. This proves the mixed test.

## 3. Exact repeated test

Here keep $p_i$ core labels at the primary, $q_i$ whole exceptional labels at the secondary, and the one mixed exceptional label only if $e_i=1$. Use $K_+=\max K_i$ and require
$$
 p_i\ge K_+,\qquad
 e_i=1\Longrightarrow p_i\ge2d_i-r_i,\quad p_i-d_i+r_i\ge K_{i+3}
$$
where both latter conditions are required only if $e_i=1$. At target $g$ use
$$
 p=p_i,\ n=n_i,\ P=p+e_i,\ q=q_j,\ d'=d_j,\quad
 \ell_*=\ell-q-e_j>0,\qquad \delta=N_g-p-q-e_i-e_j-\sigma_g\ge0 .
$$
Require $2P\le5\ell_*$ and $p\ge K+5$, allowing $p\ge K+3$ instead when $P\le2\ell_*$.

### 3.1. Incidence and repeated evaluations

Take exactly the ordered singular-secondary slopes of REP §3. The coefficient plane $W$ lies in the core coordinates; when mixed, $W'\subset W$ has dimension $d_i-r_i$, and $D_*,D_0$ are the two Cauchy diagonals of REP. Require only SEAM (6), namely $W,D_0W$ separately miss $D_*W'$. This holds with $p_i\ge2d_i-r_i$ by the disjoint pairs there. The physical full and secondary intersections are disjoint since $d_i<K_{i+3}$, and the secondary intersection has dimension $M_i-K_{i+3}\ge d_i-1$. If $e_i=0$ omit $W'$ and all incidence at $D_*$ completely. The core has room for $W$ and no coordinate line need lie in it. The secondary quotient is then free on the label space subject to injectivity on $W$ and full rank on $D_0W$, both open. In either case all exceptional basis columns are free extensions. The rank of the projected core at the secondary is full by $p_i-d_i+r_i\ge K_{i+3}$ in the mixed case and $p_i\ge K_+$ otherwise.

The primary and secondary data vary jointly as in REP §4 and SEAM §2. One detail for the repeated case is that $D_0W,D_*W$ need not themselves be disjoint in the core. When mixed, their sum has dimension $\min(p_i,2d_i)$ generally: after factoring out one diagonal, choose a basis of $W$ on disjoint coordinate pairs as far as possible, and on remaining singletons if $p_i<2d_i$. Distinct diagonal ratios prove the claim, which then holds on the simultaneous open with SEAM (6). Modulo $D_*W'$ the sum has dimension $\min(p_i-d_i+r_i,d_i+r_i)$. A generic projected map killing $D_*W'$ therefore gives the two images joint dimension $\min(K_{i+3},d_i+r_i)$ and individual dimensions $d_i,r_i$. These are general pairs by linear transitivity, with independent exceptional ordinary columns. In the unmixed case just one whole plane is required. This uses exactly the same lift as REP §4: first vary the primary quotient data, choose the secondary projected map in its label coordinates, lift the image of its full $W$ into the primary physical owner and extend the isomorphism on kernels and complements. The two donors and the three other defining owners are distinct even when $a=5$. Other owners' restrictions impose only nonempty open incidence over general quotient maps. The simultaneous family is irreducible by the marked extension charts as in SEAM §2. In particular the actual common satellite derivative plane and actual mixed satellite plane may be used together; no tagged rows from outside the derivative bundle have been added.

### 3.2. Foreground options

The foreground consists of the primary core, any primary mixed slot, the $q$ whole secondary slots and any mixed secondary slot, counting their ordinary rows. Its intended size is
$$ h=Pn-r_i+q(d'+1)+e_j(r_j+1)=K\ell-\delta . $$
Use either of the following tests separately at each target.

* **Projected slot test:** $K\ell_*\ge Pn$. Project away the $q+e_j$ independent incoming secondary third slots, enlarging them temporarily to their full factors. The primary core and optional enlarged external evaluation have row rank $Pn$ there by SEAM §3. When $P\le\ell_*$ this is the per-label test; otherwise $K>n$ and the no-repetition case of REP §1 applies, needing no lower bound on $p-\ell_*$. Restrict to the genuine mixed directions if present. The individual secondary groups have their required dimensions since $K>d'$, and occupy distinct third positions. This gives $h$.
* **Repeated plane test:** $K>n,\ p-\ell\ge3q+1,\ \delta\ge\Lambda:=r_i+q(n-d')$. Use the local repeated lemma REP §1, enlarging the external evaluation if present to $n$ directions, and the common $d'$-plane to a common $n$-plane; $d'\le n$ by balance. Before adding the $q$ whole secondary ordinary tests and the secondary mixed group, the intended size is $h_0=h-q-e_j(r_j+1)$. Its enlargement to $h_0+\Lambda$ has full row rank since it fits. Restricting back gives $h_0$. For any $0\le s\le q$ of the whole secondary third slots and $0\le u\le e_j$ of the mixed slot, project these away. The enlarged remaining rank is $\min((P+q-s)n,K(\ell-s-u))$; restricting loses at most $r_i+(q-s)(n-d')$. Thus the corresponding whole-factor increment over $h_0$ is at least
$$
 \min\{s(K-d')+uK,\ K\ell-h_0-\Lambda\}\ \ge\ s+u(r_j+1)
$$
as in REP (10). General choices are available by §3.1, so independent representatives give the full intended rank $h$.

For the local repeated lemma the projected label count satisfies $P+q-s\le(5/2)(\ell-s-u)$ by $2P\le5\ell_*$, and likewise with factor 2 if $P\le2\ell_*$. The weaker core budget $K+3$ in that latter case is justified because the run parameter $k_0\ge1$ in REP §1, hence the CUBE marker budget suffices (all markers extracted solely on the core). At exactly twice the third dimension the same recurrence holds with $v=\ell'$, $k_0=1,w=0$: two equal blocks, $N(x,y)=x+y$, distinct nonzero scalars for the two $D$ blocks and distinct cube roots for the two $T$ blocks. One has $NT|_{\ker N}$ onto; the length-one prefix steps with zero incoming state force zero by the two distinct $D$ scalars. A terminal positive run likewise vanishes, or the last-zero CUBE ordinary pair has full rank by $NT|_{\ker N}$. This covers equality with the repeated or external labels without invoking a generic core theorem on fictitious coefficient positions.

### 3.3. Symmetric completion, with a smaller optional witness size

The regular background lists are the cores of all $a-3$ exterior owners other than $i$, including $j$. For each such list the projected columns span $V_g$: for $j$ use §3.1 and for all others use $p_u\ge K_+$ and independence of $P_g$ from that donor's own, full and secondary maps. Relabeling any one list simultaneously with its slopes and coefficient coordinates preserves the foreground as a space. In particular at $j$ the two images of the Cauchy diagonals do not change, and the exceptional ordinary and third vectors are unchanged. The uncounted third vectors are free. Thus by the irreducible-family permutation and submodularity argument of SEAM §4 the generic increment $f(s)$ on adding the span of $s$ specified projected columns of one list times the full third space to the foreground depends only on $s$, is concave, and $f(K)=\delta$. In particular **either** of the following suffices:
$$
 \delta\ge(a-3)K,\qquad\text{or}\qquad
 \ell\le p,\ k=\lceil(K\ell-pn)/\ell\rceil,\ 
 \delta\ge(a-3)k,\ p_u\ge2d_u+k\ \text{for every }u.
$$
For the latter, $0\le k\le K$ by the foreground rank. If $k=0$ the primary core alone saturates. Otherwise $f(k)=\delta$: any specified $k$ core axes of a background donor can be projected generally independently of the **primary regular tests**. For $j$ this follows by choosing the projected map of §3.1, since the axes miss $D_*W'$ (absent if unmixed) and the choices of the primary data are free as before. For ordinary-only donors their images are free before projection by extending the marked spaces: the chosen axes miss $W+D_*W'$ or just $W$ if unmixed by the disjoint-pair specialization on other coordinates. The other rank opens are compatible on the same irreducible family. After projecting away these $k$ columns, the primary core alone spans the remaining ambient space since $(K-k)\ell\le pn$ and $\ell\le p$, by CUBE with $p\ge K+3$ or the elementary full-factor case. This proves $f(k)=\delta$ without requiring the incoming mixed groups to remain independent after projection.

Now for any subset of labels use the largest count $s$ in one list. With $v=K$ or $v=k>0$ in the appropriate case the increment is at least $\delta\min(1,s/v)$, hence at least the smaller of $\delta$ and the total number chosen. Independent representatives in the quotient give full available rank, and all remaining exceptional ordinary-only columns (including the primary donor's whole exceptional labels) are free extensions. There are $\delta+\sigma_g$ remaining rows in total. This proves the repeated test.

For both tests, open rank conditions at finitely many receivers intersect in the common irreducible family. The ordered limits give individually target-separated rows as in MIX §2 and REP §3. Reversing the limits by minors proves actual rank $abc$. A nonzero full minor is an integer polynomial of total degree at most $2abc$ and gives the H3 integer witness by the standard coordinatewise grid interpolation. None of the exact inequalities above requires $c<2b$.

## 4. Analytic six-row lower seam

**M.** Let $a=6,\ b\ge2600,\ t\ge b-330,\ c<2b$. Use the preceding repeated test by its projected-slot branch. In the notation $\bar K=E/6,\ \Delta=3\bar K-b$,
$$
 2<\frac{9b}{3b+3}-\frac12<\Delta\le\frac{334b}{3b-322}\le117
$$
by $2b-326\le c\le2b-1$ and the critical floor. Thus for each donor $u$ and $v=u+2,u+3$ we have $1\le K_v-d_u\le119$ by consecutive balance as in SEAM (3). Also $D=2m-b\ge b/3-80$ and, for any target $g$ with $K=K_g$, one has $K\ge865$, $2K-120\le M_u\le2K+3$ for all $u$.

Take balanced slack distribution. The increments of §1 have partial sums of range at most $2b+t+36$ by MIX §1. Start at minimum zero and shift by $0\le\lambda\le120$ to avoid residues $0,\dots,19$ modulo every $d_u$; each donor forbids at most 20 shifts since $d_u>120$. Thus $q_u\le10$ by $y_u\le3b+156$ and the bound on $D$. The core has $p_u=M_u-q_u-1\ge K+5$ and $p_u-d_u+r_u=K_{u+1}-q_u-1+r_u\ge K_+>d_u$, giving the incidence bounds. By $b\le3(K+1)$,
$$
 \delta\ge3(2K-120)-11-(1.5K+4)\ \ge\ \max(3K,2K+1190).
$$
Indeed $N_g$ includes $M_i$ and three other counts, $M_i-p_i\ge1$, and $\sigma_g\le(L+c)/6+1$. Also
$$
 \ell_* \ge 2b-326-4K-6-11 \ge2K-583,\qquad
 P\le2K+3\le(5/2)\ell_* ,
$$
since $b\ge3K-120$. Finally
$$
 K\ell_*-Pn=\delta-r_i-q(K-d'-1)-(K-r_j-1)\ge0
$$
by $q\le10,\ K-d'\le119$ and the preceding margins. This completes the projected test and full background criterion. The archived fifth-width theorem for $a=6,b\ge2600$ and MIX and REP's main intervals overlap since $b/2-140\ge.45b$ at $b\ge2800$. For $2600\le b<2800$ this last overlap requires the exact-gate check below; no overlap is assumed there.

## 5. Finite selection of gates, and precise residual list

**C (integer selection only).** The companion JavaScript replay runs without packages under Node. The four log lines are deliberately separate: (1) five rows for the overlap and cross-list check, (2) six rows below $2b$, (3) six rows at and just above $2b$, (4) the short numerical bridge. Every arithmetic input is integral, with ordinary products far below $2^{53}$ (even $abc<3\cdot10^8$); floor and ceiling arguments have small integer denominators and nonintegral fractions separated from a neighboring integer by at least the reciprocal denominator, many orders above roundoff. The center shift is merely a search order. The program accepts each transfer after checking its actual gates at every vertex; failure is not an obstruction. No matrix rank is inferred from the counting loop.

* In the first two lines the loop takes $L<c<2b$ and $35\le b<2600$ for $a=5$, $24\le b<2600$ for $a=6$. It sets aside $E\le2b$ as **upper**, uses G49B for $a\mid R$ and NEAR_DIAGONAL for $R=\lceil a(2b+t)/4\rceil,\ b\ge3t+8$, otherwise tries §§2–3 with balanced cyclic slacks and finitely many common shifts. The preliminary size cutoffs and search limits only omit attempts. In six rows, out of 3,365,544 formats, counts are 571,805 divisible, 54,243 four-owner, 1,149,452 mixed, 1,589,894 repeated, **150 set aside**. Of these, 50 have $b\le30$ (archived IC-package small window), 45 have $b>30,\ t\le20$, and 55 have $b>30,\ t>20$. In both first axes together, the 37 five-row and 60 six-row set-asides with $t>20$ form the 97-triple cross-list (append $a$ to the front of each logged $[b,t]$). The five-row log is redundant with the fully archived FIVE proof; the new six-row conclusion requires the separate small-gap and cross-list proofs for the remaining $45+55$ formats.
* For $a=6,\ c=2b+s\ge2b$,
$$
 E-2b=\left\lfloor\frac{2b(8-s)}{3b+4+s}\right\rfloor .
$$
Thus if $E\ge2b+2$ one needs only $0\le s\le4$; the archived $E\le2b+1$ results require no width cutoff. For $b\ge4320$ IC (0) applies with $q=2$, $K=E/6\ge1440$, $3K\ge b+1$. For $31\le b<4320$ line 3 processes all 21,445 candidates. The separate function **seam6** floors the *deficits* as in IC and checks (1) and either (2a) or (2b) of IC §1, calling its remainder $p_i$ and whole count $l_i$. The ordinary-only donors at $g$ are $g+1,g+2$, so its $R_g^*=l_i+l_{g+1}+l_{g+2}+2$. Positive-increment charging and cyclic balanced charging are just choices of the slack, not new hypotheses on IC. On failure, the fallback returns to the §1 **owner** floors and tests §§2–3 with slacks balanced, charged against positive increments, or concentrated at a single target. No condition on the slack other than nonnegativity and its sum is used. Counts: 2,860 divisible, 18,492 IC positive, 16 IC balanced, 77 repeated, **none left**.
* Line 4 takes exactly $2600\le b<2800,\ b/2-140<t<9b/20$, namely 950 cases. Of them 162 are divisible and 788 pass §3, **none left**.

Consequently the entire six-row long-third problem reduces to the stated small-gap and cross-list cases using the cited earlier proofs. These last cases must be verified separately, not inferred from the behavior of successful parameters. This manuscript alone does not assert a result at unrestricted first axis or a formal proof.
