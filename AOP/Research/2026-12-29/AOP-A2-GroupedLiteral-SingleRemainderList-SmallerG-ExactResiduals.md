# A=2 grouped literal: exact balanced mixed remainder schedule and smaller residual G

30 December 2026. Exact arithmetic/actual schedule strengthening of accepted AOP-2-A2-ConstantD0-Literal-GroupedBaseAndDisjointResidualRepair.md §§2–4 and strongest boundary Hall with G cycles. Same actual physical donor rank, low/moment and literal degree-zero coefficients. ROW and COLUMN signs explicitly distinguished; floor compiler consumes row. No numeric B_a claim.

## 1. True base incidence balance with a single running remainder list

Retain t>P ordinary donors, s=n+1, total effective dimensions D'=sum D_j+e', ordinary D_j integers differing by <=1, active effective e'∈[0,E], h_used=ceil(D'/(sP)), h0=h_used-G. Choose
      a0=floor(e'/s)
active-containing base groups (instead of max(0,floor(e'/s)-2)), others ordinary-only. This is feasible under the prior ordinary count gates below: when e'=0 clearly a0=0; when e'>0 every D_j=E so h_used>=tE/(sP), a0<=E/s, giving h0-a0 >=(t-P)E/(sP)-G. Width gates ensure nonnegative plus enough full ordinary cycles. The active residual r_A=e'-s a0 is now in [0,s-1]; allowing it to be zero is harmless in the exact original residual support and Hall rank proof (no step required positive r_A).

For ordinary-only groups use full t-rotation cycles of support length P; for active-containing groups full t cycles of support length P-1 plus active. After all such complete cycles of both kinds, handle the two remainder counts (each <t) on ONE continuous periodic list of the t ordinary labels: a group uses next P or P-1 consecutive positions, and advance pointer by its support length, do not restart the second kind. All selected labels in a group distinct since each length<t. Total cumulative incidence from remainder groups differs by at most 1 across ordinary donors (consecutive positions in a single periodic list). All complete cycles contribute constant degrees per type. Thus total ordinary group degrees b_j differ by <=1 (not <=2), so each |b_j-bbar|<1, including exact constant case. No change to existence or pair-separation of their full cycles.

## 2. Smaller exact residual G

Set r_j=D_j-s b_j as usual. Write total residual Rtot=D'-sP(h_used-G)=GsP-eps, where eps=sP h_used-D' is integer 0<=eps<=sP-1. On ROW sign D'=h sP, eps=0. On COLUMN sign same definition, possibly eps>0. Let
      Rbar=(Rtot-r_A)/t
average ordinary residual. From |D_j-Dbar|<1 (balanced integer capacities) and |b_j-bbar|<1, obtain STRICT Rbar-(s+1)<r_j<Rbar+s+1. Thus if s<=Rbar<=sG-s, integer r_j satisfies 0<=r_j<=sG (lower >-1; upper <sG+1). Active residual 0<=r_A<s<=Gs.

For ROW sign choose
      G >= max(1, ceil((t+1)/P), ceil(t/(t-P))).
Indeed Rtot-r_A>=GsP-(s-1)>=s t by GP>=t+1. Upper Rbar<=GsP/t<=sG-s iff G(t-P)>=t. Both exact, no asymptotic integer estimate.
For COLUMN sign one may instead choose
      G >= max(1, ceil((P+t+1)/P), ceil(t/(t-P))).
Because Rtot-r_A>=GsP-(sP-1)-(s-1)=(G-1)sP-s+2>=s t by GP>=P+t+1. The same upper bound holds. This is a conservative sufficient integer gate, not optimal. In both cases total Rtot<=GsP, each r_j,r_A nonnegative <=Gs, so original residual injection between donor basis labels and Gs high label slots applies verbatim; no loss.

## 3. Existing exact actual Hall rank with fewer cycles

Use strongest preceding boundary Hall M=G complete ordinary cycles, and M=G active cycles when available; its proof required only actual rotating supports and per-color residual<=Gs, true total residual<=GsP. Both hold here. If a0<tG, choose active working base complement outside all S_j by E>=GsP+s tG (since s a0<s tG), same accepted small-active bulk argument. For ordinary-only complete cycles require
      h_used-G>=tG,     (t-P)E/(sP)-G>=tG.
These ensure enough cycles as in old proof (first if e'=0, second if e'>0). Thus actual shared X base rank opens and residual rank exactly as prior, with same finite conditions as strongest Hall but much smaller G given above. For row sign h_used=h. All old physical M and literal polynomials and generic high X joint data gates unchanged. No numeric B_a promotion or full problem conclusion.