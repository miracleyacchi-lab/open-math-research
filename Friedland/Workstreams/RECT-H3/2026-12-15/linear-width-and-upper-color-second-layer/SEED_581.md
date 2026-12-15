## Exact arithmetic only: linear-width seed bridge 581≤a<1018

**M+C:** Uses the archived rank input only at b≤3a and the three fixed-active mixed-Hessian caps for b≥17a. Every critical short-third target with 581≤a<1018 and b≥17a has a same-parity independent seed in b≤3a or an already-full member of its own critical plateau, with adequate constant-J chart. No new finite tangent rank checks. With canonical positive/equality for b≤17a, this extends full short-third to a≥581.

Fix a, δ, parity. Unsaturated target residues meet J Smax<P (otherwise the known bmax≤3a is already a critical point on that target plateau by J-4<P/Starget≤P/Smax). They also meet J-4<P/S_target≤P/Smin, where Smin is the first parity width ≥17a, together with J≤C2 (the high-chart bound for b≥17a) and J≤aδ/2 (same single-sector check as in the general proof). Thus it suffices to test the largest positive same-residue J_max satisfying these four numerical inequalities; positivity and integrality follow by the residue filter, and if no such J exists the unsaturated case is empty. At each potential b_*≤3a, use the strongest of the explicitly audited chart caps available by x=b+c: C2 if x≥6a−1, C1 if x≥(24/5)a+1, C0 otherwise. Here K0=floor(221a/1250)+1,p0=floor(a/16); K1=floor(69a/200)+1,p1=floor(a/10); K2=floor(3a/8)+1,p2=floor(27a/250); g=K−p, C=(p+1)g. The same chart remains valid at later widths. The low α=.1768 curve margin (1341/1562500)a²−a/2+2 is already positive at a=581, increasing; all middle/high curve and small ordinary slice margins are stronger. If J_max≤C_chart and σ_*≤R_*−r_0(J_max,b_*), exact deletion from known critical full span gives independence at J_max. Every smaller residue J has r_0(J,b_*)≤r_0(J_max,b_*), so its tangent tuple is independent by discarding labels, and J≤C_chart. Hence checking a single successful chart/seed for J_max suffices for all valid residues, irrespective of how the general dimension proof splits them into tiers.

The arithmetic uses JS exact integers well below 2^53. For this finite scope abc≤(1017)(3051)(4066)<2^44 and S<2^14, so the division producing a ceiling is safe (nonzero distance to an integer is ≥1/S and much larger than quotient ULP). All computed witness arithmetic belongs to M+C only because of this finite exact bridge, not new rank assertions.

Output:



The already-full plateau case starts at \(b_{\max}\), where \(b_{\max}+c_{\max}\ge6a-1\), so tier 2 is available with adequate cap. For \(b\le17a\), the argument in SHORT_LINEAR.md §4 uses only
\(\lfloor a/4\rfloor(\lfloor a/4\rfloor+1)>18a\), which holds at \(a\ge581\). The analytic \(a\ge1018\) proof and this finite arithmetic bridge jointly give the whole short-third regime for \(a\ge581\).
