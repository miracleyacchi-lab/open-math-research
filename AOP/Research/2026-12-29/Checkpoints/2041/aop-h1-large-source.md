# Binary actual axis, complete columns, two-donor source with real scalar relay: H=1 large auxiliary width

Paper-level ordinary secant rank theorem. New geometry handles the previously excluded regime z≈G, d comparable to a large core margin, and horizontal source shortage at tiny nonzero column remainder. It consumes the literal coordinate rank/open and actual vertical/Schur facts of the earlier binary complete-column source 48382596c6a2664d9b7f8a5393a0c9aad483e797267f64ed0775d189055a66fe, but changes the difficult horizontal populations and gives a real relay allowing exact integer flow across two binary rows. Not an artificial Hom, no numerical rank, no Lean. Independent peer required.

## 1. Exact ordinary theorem

Let X be an actual Segre core, ambient P, affine tangent width G, K=G−2. Adjoin an ACTUAL binary axis and an ACTUAL other axis of width d. Set F=G+d, z=P/F. Assume actual generic core ordinary independence at ceil(z+18). Suppose

   d≥32, 100d≤G≤d², z≥G−4d.

Then the literal full format has expected ordinary affine secant dimension min(r F, 2dP) for every ordinary rank r.

We use precisely the actual coordinate-block identity and generic pure increment facts in the prior binary source §2. At p=floor(2dP/F) and separately p=ceil(2dP/F), Ω=2dP−Fp, |Ω|<F, choose s_j=floor(p/d) or ceil(p/d) with exact sum p across actual columns j. Put q=p mod d. If q>0, there are q high columns of population s+ and m=d−q low columns s−=s+−1. Each row i=0,1 has population t_i,j, column sum s_j; set N_i=sum_j t_i,j. Original block raw width is K t_i,j+s_j+N_i. Use x_j=s_j/2, u_j=t_0,j−x_j, η=Σu_j=N_0−p/2; individual signed room

   E_0,j=e_j/2−K u_j−η,   E_1,j=e_j/2+K u_j+η,
   e_j=Ω/d−G(s_j−p/d).

Here |x_j−z|<(1+1/d)/2≤33/64, and |e_j|≤G+F/d≤(33/32)F. For q>0, e_s=Ω/d−G(1−q/d) on all high columns, e_t=Ω/d+G q/d on all low columns; e_t−e_s=G. If q=0 all signs equal. Whenever both signs occur sources are high columns e_s<0, targets low e_t>0.

## 2. Exact aggregate flows, easy and difficult regimes

Choose desired aggregate nonnegative integer shipments h_j out of each source and aggregate incoming h'_j for targets as follows. If all e_j same sign there is no horizontal shipment. If Ω≥0, each source sends all −e_s, total S=q(−e_s)≤m e_t, and allocate incoming ≤e_t among targets. If Ω≤0, all targets receive e_t, total S=m e_t≤q(−e_s); distribute h_j evenly floor or ceil S/q among the q high sources, each ≤−e_s. In all cases each h_j≤G(1−q/d)+1, using −e_s≤G(1−q/d) in the lower case or S/q=m(e_t)/q≤G(1−q/d) in the upper case. Also S≤dG/4. The h_j differ by at most one among sources. These are exact integer quotas and all per-column adjusted room signs are the common sign of Ω.

If no mixed signs, or all h_j≤z−18, use the prior binary source's §3–5 exact simple population bias ±4, with source donor row0 and target donor row1. The available horizontal opposite-row original owner pool ≥z−6≥h_j, and the true donor/recipient room margin >|e_j| follows just as there since d≤G/100≤K/10. Choose horizontal distinct labels physically moving in columns as in that source. Global movers ≤dG/4. Core populations within ceil(z+6)≤ceil(z+18). Use the vertical estimate in §6 below. This proves the easy case without the old unconditional horizontal capacity guard.

Henceforth suppose some h_j>z−18. By balanced quotas every source h_j>z−19. Then

   G q/d < G−z+19≤4d+19≤5d,

so q/d<1/20. In particular m>0.95d≥30.4 and q≥1, both signs occur. Moreover

   0<e_t ≤ F/d+G q/d < (G/d+1)+5d ≤6d+1≤7d,

using G≤d². Total S=Σ h_j>q(z−19)≥q(G−4d−19)>0.95qG (G≥100d and d≥32). Since S≤m e_t,

   e_t>0.95qG/m.

We now engineer a horizontal layout in this genuine hard regime.

## 3. Source double donors, target two receiver types, and exact integer balancing

At every high source set u_s=0 if s+ even, u_s=1/2 if s+ odd. Thus both binary populations are as equal as integral s+ permits. At each low target choose type A or B. Type A uses u_t=−V, hence intended recipient row0; type B uses u_t=+V, hence intended recipient row1, with V=16 if s− even and V=33/2 if s− odd. All t_0=x+u,t_1=x−u are integers. They are positive and within [z−18,ceil(z+18)], since |x−z|≤33/64, |u|≤16.5, z≥0.96G≥3072. This is the exact actual owner roster for any number b of type B targets, m−b of type A. We will choose b in [1,m−1].

The row imbalance is

   η(b)=q u_s+V(2b−m).

In a source both rows will be donors; their candidate kernel sizes from the exact room expression are

   K1(b)=−e_s/2−K u_s−η(b), 
   K0(b)=−e_s/2+K u_s+η(b),    K0+K1=−e_s.

Every such candidate is an integer (it is minus the raw room at the actual integer populations). Define S1(b)=qK1(b). We choose the **smallest integer b≥0 with b e_t≥S1(b)**, restricted to a range proving all desired source signs below. Since S1 decreases by 2Vq each time b increases by one, the crossing mismatch

   Y=b e_t−S1(b)

will satisfy 0≤Y<e_t+2Vq≤7d+33q<9d whenever b≥1.

### Case (a): s+ odd

Then s− even, u_s=1/2,V=16. Since e_s=e_t−G and K=G−2,

   K1=1−e_t/2−η, 
   K0=G−1−e_t/2+η.

Restrict b to 0≤b≤b0=floor(m/4). For that range, −16d≤η≤q/2−8m<−7.575d. Therefore K1>1+4.075d>0, K1≤16d+1, and K0≥G−1−19.5d>0 while K0≤G−1−7.575d<z−3. Also K1≤16d+1<z−3 because z≥G−4d≥96d. Thus these really are two strictly overfull source rows with kernels individually below their opposite-row original owner pool (both source row counts ≥z−2).

At b=0, S1>0. At b=b0,
   b0 e_t >(.25−1/m)·0.95 qG >0.205 qG,
because m>30.4. On the other hand S1(b0)≤q(16d+1)≤0.161qG. Hence the smallest crossing has 1≤b≤b0<m, lies entirely in the stated range, and the mismatch bound above holds.

### Case (b): s+ even

Then s− odd, u_s=0,V=33/2; |η|≤16.5d, and
   K0=(G−e_t)/2+η, K1=(G−e_t)/2−η.
Consequently K0,K1≥0.5G−20d≥0.3G>0, and K0,K1≤0.5G+16.5d≤0.665G<z−3. Both source rows are again genuine donors with kernels individually below the opposite-row pools, for all b.

At b=0 S1>0. At b=m−1,
   (m−1)e_t>0.95(1−1/m)qG>0.918qG,
while S1≤0.665qG. So the smallest crossing has 1≤b≤m−1, giving the same mismatch bound.

In both cases S1≤0.665qG and every h_j>0.95G>K1. Choose to send **all** K1 units from row1 of every source and h_j−K1 units from row0. The latter is nonnegative, ≤K0 since h_j≤−e_s. Total row1 shipment is S1, row0 shipment S−S1. These counts fit the genuine opposite-row owner pools (z−2 per source row at least), which is the crucial repair of the prior small-column-remainder shortage.

Each low target is strictly mixed with one intended recipient and one donor: for u=−V, E_0 positive/E_1 negative; for u=+V the reverse. The magnitude of either room sign is at least

   K V−|η|−e_t/2≥16(G−2)−17d−3.5d>15G,

because the possible global |η| is bounded by 17d in both cases. The magnitude is at most K V+|η|+e_t/2≤16.5G+20.5d<17G<18F. Thus each target has huge genuine source/receiver slack relative to e_t≤7d and Y<9d. The core ordinary lower input and actual rank/open provider give these exact room dimensions.

## 4. Scalar relay correcting the exact row totals

Let H_B=b e_t, H_A=S−H_B. Then H_B=S1+Y≤0.665qG+9d≤0.755qG<S, since q≥1, G≥100d. Hence H_A≥0, and H_A≤(m−b)e_t because S≤m e_t. Allocate desired aggregate net incoming H_A among type A columns each at most e_t (integers); every B is desired to receive net e_t. This is compatible with both Ω signs and totals S.

Choose one actual type A column as relay sender (m−b≥1). Set a relay from its donor row1 to type B recipient row1 of total Y, using any integer quotas y_j∈[0,e_t] among B with sum Y (feasible since Y≤b e_t). Its individual sender source and receiver target room bounds hold by §3, since Y<9d. Send the original high-source row1 supplies to B columns with complementary demands e_t−y_j, nonnegative total H_B−Y=S1. Send high-source row0 supplies to A columns with demands equal to their desired net incoming, plus extra Y in the relay sender's column. Total H_A+Y=S−S1. Complete integer bipartite allocations exist in each row as every pair of differing width-d coordinate columns is a literal one-axis move. These flows have no shared impossible demand: all high-source outgoing units were chosen in §3, the relay sender receives H_A part+Y and sends Y, all B get their exact e_t. Every column's net repair is precisely the desired amount with common signed residual. All gross A/B receiver counts ≤ e_t+Y<16d ≪ their 15G room. Relay sender's extra outgoing count fits actual donor kernel by its 15G lower bound.

## 5. Why these are real physical scalar maps even from a double-donor source

For each outgoing unit from row i of an actual sender column, choose a distinct ORIGINAL owner in the opposite binary row 1−i of that same sender column, and tilt its actual width-d coordinate into the assigned receiving column. Owners from the two source rows are disjoint; source quotas individually fit corresponding opposite-row pools by §3. The relay sender is a separate low target column, and it moves only its original opposite-row (row0) owners toward B, count ≤9d while its pool≥z−18≥0.95G≥95d. Thus all physical moving labels globally distinct, without copies or fictitious directions.

The actual tangent chart is the usual full core affine frame at own coordinates plus constant-direction scalar replacement columns for both extra factors. For the moving owner, the width-d scalar arms are constant under this same-axis motion, so have zero derivative. The binary scalar arm into row i of its source column moves precisely to row i of the target column, where it is a new pure probe absent from original roster (both physical coordinates differ from the original owner). This is the intended kernel-coefficient outer product.

**The owner's own core tangent can also move, because the source may be double-donor. However it lands in row 1−i of the receiving column, which is ALWAYS a designated strictly overfull target donor row. Its projection to the original cokernel is therefore exactly zero.** All incoming targets, including the relay receiver targets and the relay sender as row0 recipient, have exactly one recipient type as required in §3. This is the physical protection that permits the new double-donor source without any unproved own-core relative projection. No horizontal shipment enters a source column.

Hence the entire projected horizontal derivative consists exactly of the intended individual scalar maps, without unknown own-tangent spill. All original source coefficients within a word are distinct and at most its true kernel size; all added target pure probes within a word distinct, genuinely fresh, and within its true room. Section 1's actual common-label deletion/insertion opens guarantee the selected coefficients jointly onto and probes independent, so horizontal rank equals total units (including relay). Its kernel and cokernel split by actual coordinate word as the deleted coefficient conditions and added probe quotients. After horizontal, word signs have not reversed (only decreases of existing donor surplus/receiver room); column net room has the correct global sign. Global selected horizontal labels ≤S+Y≤dG/4+9d.

## 6. Actual vertical completion and both adjacent ranks

Every remaining individual donor kernel has size <18F, by §3 (or easy-case <6F). Within each column match all donor or receiver units on the smaller side; if both original rows were donors and one or both remain donors, a column already has the correct nonpositive net room and needs no receiver match. A row with zero size contributes nothing. Actual needed scalar transfers are between the two designated binary rows.

For each fixed column choose distinct original incoming scalar labels at its donor row from other width-d columns, excluding **ALL globally selected horizontal owners**, not just those assigned to this column. Available count at least

  (d−1)(z−18)−dG/4−9d.

Since z−18≥G−4d−18>0.95G and 9d≤0.09G, this is >G(0.70d−1.04)≥21.36G>18F for d≥32, F≤1.01G. No shortfall. The same actual vertical rank-open proof as prior binary source §5 now applies to these true residual kernel/coker spaces: each outside owner contributes only its one original scalar width-d arm in a fixed column, its actual binary-axis tilt sends that label into the matched row, genuinely fresh and distinct also from horizontal probes. The original deletion/insertion union fits original rooms. The binary-axis derivative preserves column index for all original columns, so horizontal projection leaves true block diagonal by column. Nonempty local rank opens on the SAME actual vertical rate space intersect; global horizontal owners excluded altogether. Hence projected vertical rank after horizontal is maximal globally with the common sign of Ω. The two nested actual Schur arguments of the prior binary source yield min(pF,2dP) on the true ordinary tangent matrix under genuine physical owner motions, then generic rank by openness for both p. Delete/append to conclude every ordinary rank.

## 7. Explicit unconditional high-aspect five-factor free intervals at large auxiliary width

Choose integers B≥A≥100000 arbitrarily, N=AB, L=A+B−2. Independently choose any integers

   L≤d≤2L,      N−L≤C≤N−L+2d.

Then the actual format (2,d,A,B,C), unordered if d>A (the theorem only designates genuine axes, no sorted requirement), has expected ordinary affine secant dimension at every rank. All integer widths in these intervals, no congruence. Here δ=C−(N−L)∈[0,2d], core ordinary lower from genuine elementary (A,B,C) independent last-coordinate construction holds for t≤min(C,N−L), as detailed in original Gray and preceding binary §6.

Indeed G=C+L=N+δ≥N, P=NC, F=N+δ+d, z=P/F. We have 100d≤200L≤N because N/L≥A/2≥50000; and G≤N+4L≤L²≤d², since N≤(L+2)²/4 and L≥A≫10. Also d≥32. The precise lower deficit

   N−z=N(L+d)/(N+δ+d)

is ≥L+18 because it is equivalent to N(d−18)≥(L+18)(δ+d), and d≥L≥100000, N/L≥50000, δ+d≤3d make the left ≥Nd/2 and right ≤3d(L+18)<Nd/2. Thus ceil(z+18)≤N−L≤C, the actual elementary core lower proves the needed input. Finally G−z=δ+(N−z)≤2d+L+d≤4d, so z≥G−4d. All guards hold.

This reaches the formerly excluded H=1 regime d comparable to L for this entire free C interval, with arbitrary B/A, independent integer C choices, and actual five physical factors. The cubic criterion cannot supply these intervals as A grows: Q/F³=2dNC/F³≤2dN/F²≤4L/N→0. Nor the old CP1877 binary gate 2z≥256K, since z≤N≤G and K=G−2. The larger general H=1 shapes violating the displayed new density/dimension or core lower guards are not settled. The contribution is the genuine two-donor-source, actual protected-derivative relay and exact small-remainder arithmetic.
