# Explicit uniform bounded-h threshold after sharpened tail and reserve-flow lemmas (candidate arithmetic)

Conditional on independent acceptance of AOP-2-BoundedInteger-Tail-MultipleLiteralColors-DFReduced-ExactHall.md and AOP-2-BoundedInteger-ReserveFlow-AllTailPacketsExcluded-NoPREExpansion.md. The latter alone also improves threshold using original tail T0,Ntail. This is a deterministic scalar threshold formula, not a tangent scan or new exact rank assertion.

Fix n,A≥2,a≥7,P=a−2,d=A−2,F=(n+1)P,g=nP; 1≤h≤H0 and physical oriented ratio s=c/b∈[s_min,s_plus] with s_min=n/(2A), s_plus<n−1. Let Emax=ceil[(H0+1)(s_plus+1)+1], Kmax=Emax+g as old planner (b≥P), then 1≤E≤Emax and exact E≥h c/b≥h n/(2A). Thus h/E≤2A/n. Set
    L_star=ceil(P/(d+1)), M_res=g−d−1>0.
New literal quota ell=min(E,d+1), L=ceil(P/ell), N_ded=h(n+1)L. Tail choose integer T0=max((n+1)L,1+ceil(E/M_res)).
Conservative exact constants:
    T0max=max(F,1+ceil(Emax/M_res)).
    H_Lmax=max(H0+ceil(2A P/n), H0 L_star).
    HTmax=max((n+1) H_Lmax, H0(1+ceil(Emax/M_res))).
    Nmax=HTmax+H0+ceil(2A F/n)+1.
    WTmax=Emax+max((n+1)max(P+d+1,Emax L_star),
                               Emax(1+ceil(Emax/M_res))).
Proof:
- if E<d+1, h L≤h(P/E+1)≤H0+2A P/n; if E≥d+1, h L=hL_star≤H0L_star. Thus h T0≤HTmax.
- w_tail<(T0+1)E and N_tail=ceil[h(w_tail+F)/E]≤hT0+h+ceil(hF/E)+1≤Nmax.
- if E<d+1, E L≤P+E≤P+d+1; else E L≤Emax L_star. Hence w_tail≤WTmax, taking max of two T0 clauses and +Emax.
- All integer constants explicit; no optimization needed.

Packet size L0=ceil((n−1)/(d+1)), M0=L0+1, Mmax=2M0−1. Cmax=(n−1)Mmax, B*=Mmax+Cmax. With all tail packets excluded from regular flow, T_spec≤(n−1)Nmax. Sufficient:
    Q_req=max(Mmax,(Mmax+n−1)Nmax),
    P_req=Nmax+max(WTmax,B*(H0+Emax)+1).
Require q≥Q_req and total packet count p_count≥P_req; since q≥floor((s_min b−Kmax)/Emax)−T0max and p_count≥floor((b−H0)/Mmax), enough
    b≥ceil[(Kmax+Emax(Q_req+T0max+1))/s_min],
    b≥H0+Mmax(P_req+1).
Physical reserve total capacity safe if
    (n−1−s_plus)b≥(n−1)(H0+Mmax Nmax),
suffices (n−1)(z−Mmax Ntail)≥w. Right quotient reserve independence r−w≥(2d+2)K follows b≥ceil[(2d+2)Kmax/(n−s_plus)]. Add b≥a+H0+Mmax and c≥2K; latter follows b≥ceil(2Kmax/s_min) (important explicit low short-module gate, automatically much smaller than q bound but retain). These are all linear integer ceilings in fixed constants. h q+Ntail≤z from exact true floor, holds regardless linear Δ. Tail dedicated private-pole literal and genuine low packet ranks as source.

If multi-literal color lemma not yet accepted, use old T0max=max(Emax,F), Nmax=ceil[H0(T0max+1+F)+1], WTmax=(T0max+1)Emax in SAME improved flow Q_req/P_req formulas; gives independently stronger threshold without new literal quota assumption.

For integer-side uniform global bound choose H0=ceil(E0/s_min), E0 as prior (max4g,(n+1)(d+1); n2 max8P,3(d+1)) and s_plus=min(2n/A,(n/A+n−1)/2), choose small rational density windows ensuring s in [s_min,s_plus]. This H0 ensures h≥H0 use prior rounded typed full regime. New explicit b threshold here replaces old PRE/S0 threshold for remainder h<H0. Also applies even near-square fixed q≤25 with n=A≥4,H0=ceil(25a/4)+1,s_min=1/2,s_plus=2<n−1. No all-a evaluation until parent audit.
