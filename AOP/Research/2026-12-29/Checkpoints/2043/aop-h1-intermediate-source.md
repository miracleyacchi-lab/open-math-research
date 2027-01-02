# Variable bias for the actual binary complete-column two-donor relay: intermediate auxiliary width

Paper-level extension of source 7237abd8f610bf3387f9dd41f911d5fd999a82b80ecb647bdcc18772360c7f42 (actual double-donor relay). Preserves exactly its physical source/target and relay geometry, proves complete new capacity arithmetic with a variable population bias, and removes G≤d². It covers genuinely intermediate auxiliary widths d/L tending to zero in the explicit family. No Lean, no numerical ranks; independent audit required.

## 1. Exact enlarged theorem

For an actual core with ambient P and affine tangent width G, adjoin an actual binary axis and one width-d axis as in the prior relay theorem. Put K=G−2, F=G+d, z=P/F. Let V≥16 be an integer parameter. Suppose

   d≥4V, G≥(25/4)Vd, z≥G−Vd/4,
   actual generic ordinary core independence at ceil(z+V+2).

Then every ordinary rank in the actual full format has dimension min(rF,2dP). No G≤d² hypothesis. All notations, integer column allocations, exact local rank provider, aggregate source and target quotas are those of source 7237... §§1–2: at adjacent p and Ω, q high columns, m=d−q low, e_s/e_t as there, source h_j balanced with h_j≤G(1−q/d)+1 and S=Σ h_j≤dG/4. These statements are independent of the population bias and require only actual complete width-d adjacency.

Since V≥16, d≥64, G≥100d, F≤1.01G, Vd≤(4/25)G, and z≥0.96G. All populations below are in [z−(V+2),ceil(z+V+2)] because |x_j−z|<(1+1/d)/2, all |u|≤V+1/2. Thus the true ordinary core rank input applies locally.

## 2. Easy and hard flow regimes; automatic new density bound in hard regime

Call the horizontal regime easy if all e_j same sign, or each h_j≤z−V−2. Use the original source's simple ±4 binary populations/one-swapped-row scalar geometry there; the opposite-row pool≥z−6≥h_j, margins and actual labels as before (d≤K/10). The vertical bound of §5 below suffices. Otherwise, the balanced quotas imply every h_j>z−V−3. Since V+3≤0.01G, every h_j>0.95G.

In this difficult regime the horizontal source bound implies

   G q/d < G−z+V+3 ≤Vd/4+V+3 <0.27 Vd.

The last inequality uses d≥64,V≥16, so (V+3)/(Vd)≤1.1875/64. Hence q/d<0.27·4/25=0.0432<1/20, m>0.95d≥60.8. Since q≥1 it ALSO implies G/d<0.27Vd; no need to assume G≤d². As |Ω|<F,

   0<e_t≤F/d+Gq/d<0.54 Vd+1≤0.55 Vd.

The last step uses Vd≥1024. Total S>0.95 qG and S≤m e_t give e_t>0.95 qG/m. Both signs really occur (otherwise easy).

## 3. Exact source double donors and target population choice

Use exactly the original double-donor pattern: u_s=1/2 if s+ odd, u_s=0 if even. Low target types A and B use u_t=−W and +W respectively, where W=V if s− even and W=V+1/2 if odd. For b type B targets, η(b)=q u_s+W(2b−m). Define K1=−e_s/2−K u_s−η, K0=−e_s−K1. These exact integer kernel candidates are computed from actual integer populations. Choose smallest b with b e_t≥qK1(b), in the following ranges.

If s+ odd, then W=V,K1=1−e_t/2−η,K0=G−1−e_t/2+η. On 0≤b≤floor(m/4), we have −Vd≤η≤q/2−Vm/2<−0.47Vd. Thus

   K1>1+(0.47−0.275)Vd>0,
   K1≤Vd+1≤0.16G+1<0.161G,
   K0≥G−1−1.275Vd>0,
   K0<G−1−0.47Vd≤z−3.

K1<z−3 also. At b=0, qK1>0. At b0=floor(m/4), b0 e_t>0.95(1/4−1/m)qG>0.205 qG>qK1(b0). The smallest crossing satisfies 1≤b≤b0<m, and all preceding source bounds apply.

If s+ even, W=V+1/2, |η|≤W d≤(33/32)Vd≤0.165G. Since e_t/2≤0.275Vd≤0.044G,

   K0,K1≥0.5G−0.044G−0.165G>0.29G,
   K0,K1≤0.665G<z−3.

At b=0, qK1>0; at b=m−1, (m−1)e_t>0.95(1−1/m)qG>0.918 qG>qK1. Hence smallest crossing 1≤b≤m−1.

In both cases source rows are truly overfull, each opposite-row original owner pool≥z−2 exceeds each candidate K_i; h_j>0.95G>K1. Send all K1 row1 units and h_j−K1 row0 from every source, within both actual kernels and both opposite owner pools. Exact total source row1 supply S1=qK1. The crossing mismatch is

   Y=b e_t−S1,     0≤Y< e_t+2Wq
      ≤0.55 Vd+2(33/32)V·(d/20)< (2/3)Vd.

Each target has genuine recipient and donor signs: its sign magnitude is at least

   K W−|η|−e_t/2 ≥V(G−2)−(33/32)Vd−0.275Vd
        > (V−1)G,

because |η|≤(33/32)Vd in both parities, Vd≤0.16G and 2V≤G/200 (G≥(25/4)V·64). The upper magnitude bound is

   K W+|η|+e_t/2 ≤(V+1/2)G+(33/32+0.275)Vd < (V+1)G.

Type A receives row0, sends row1; type B receives row1, sends row0.

## 4. Exact relay and literal physical protection

Exactly as original relay source §§4–5, set H_B=b e_t and H_A=S−H_B. Since H_B=S1+Y≤0.665qG+(2/3)Vd≤0.772qG<S, both nonnegative, H_A≤(m−b)e_t. Allocate H_A net incoming among A within e_t each, every B net e_t. Relay Y from ONE type A sender donor row1, to B receivers row1, integer quotas y_j≤e_t, sum Y (since Y≤b e_t). Send high-source row1 supplies to B with demands e_t−y_j (total S1), high-source row0 supplies to A with desired net incoming +Y in the relay sender (total S−S1). All gross target receipts ≤e_t+Y<(0.55+2/3)Vd<(V−1)G, relay source also has surplus > (V−1)G. Its needed Y<(2/3)Vd≤(8/75)G while opposite-row owner pool≥z−V−2>0.95G, so all source physical labels can be chosen distinct. High-source rows independently fit their opposite-row original pools from §3. Relay sender is a separate low column.

Consume the exact actual derivative analysis of 7237... §5, crucial even from a double-donor source. Move each selected original opposite-row owner physically only in its actual width-d coordinate toward the assigned recipient column. Its binary scalar arm from source donor row travels to the same row of target recipient (fresh original label absent from target because both coordinates differ). The width-d arms are constant under motion along that axis. Its own core tangent may be from a donor, BUT lands in the OTHER row of the receiving column, which is always that column's strictly full donor row and hence yields zero cokernel. All targets, including relay sender when receiving and relay receivers, have the designated one-recipient type. Thus exact projected horizontal map is ONLY the stated scalar maps, ranks and residual splitting by actual word from shared generic label deletion/insertion opens. No fake own-core rank. Net residual per column has the correct global sign, and horizontal word magnitudes only decrease. Global physical horizontal owner count≤dG/4+(2/3)Vd.

## 5. Vertical capacity, exact final rank

Every residual donor kernel <(V+1)F by the above target upper bound and source/easy-case bounds. Vertical matching works inside each column (two physical binary states), all residual column imbalances with common sign, source columns with both rows donors either have no needed match or a zero row. For fixed column choose original same-row incoming labels from all different columns, excluding all globally selected horizontal owners. Available count at least

  (d−1)(z−V−2)−dG/4−(2/3)Vd
    >G(0.70d−0.95−8/75)> (V+1)F,

since z−V−2>0.95G, Vd≤4G/25, d≥4V,V≥16 and F≤1.01G (indeed 0.70·4V−1.057>1.01(V+1)). The true vertical original scalar labels/projections and same actual shared-rate opens exactly as in preceding source §6 now apply; designated binary tilt preserves off-axis columns. No horizontal-used label can duplicate a new target probe. Every residual column has maximal vertical projected rank. Both nested Schur stages on the actual owner motions give both adjacent exact ordinary ranks, then every rank by deletion/append.

## 6. Explicit unconditional family of genuinely intermediate auxiliary widths

Let integers B≥A≥100000 be arbitrary, N=AB,L=A+B−2. Independently choose any integers d,C with

   d²≥256 L,  d≤2L,       N−L≤C≤N−L+2d.

In particular d can be as small as ceil(16 sqrt L), while B/A is unrestricted. Set δ=C−(N−L), and choose integer V=max(16,ceil(4L/d+12)). Then Vd≤max(16d,4L+13d)≤32L, d≥4V (since 4V≤max(64,16L/d+52)≤max(64,d/16+52)≤d), and G=C+L=N+δ≥N≥50000L≥(25/4)Vd. Widths are literal (2,d,A,B,C), no sorting assumption on d.

With z=NC/(N+δ+d), we have G−z≤δ+L+d≤L+3d≤Vd/4. Also

   N−z=N(L+d)/(N+δ+d) ≥L+V+2

because equivalently N(d−V−2)≥(L+V+2)(δ+d); left≥0.7Nd using d≥4V,d≥64; right≤6Ld from V≤d/4≤L/2, L≥100000, δ≤2d. Thus ceil(z+V+2)≤N−L≤C. The already-proven genuine elementary (A,B,C) independence at all t≤min(C,N−L) applies. All assumptions are met, so **every ordinary rank** of each freely chosen actual five-factor format has expected dimension.

Unlike the earlier fixed V=16 theorem with d≥L and G≤d², the present family works when d/L→0 (e.g. d≈16 sqrt L) and arbitrary B/A. Existing symmetric cubic and the old binary CP1877 density guard do not imply it: total Q/F³≤2d/N≤4L/N→0, and 2z≤2N while K≥N−2. No statement is made when the displayed new variable-bias or core rank gates fail.
