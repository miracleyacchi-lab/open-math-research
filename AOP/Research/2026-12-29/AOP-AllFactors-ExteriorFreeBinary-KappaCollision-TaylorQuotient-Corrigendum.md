# Clarification of Taylor quotient in κ-collision proof (immutable supplement)

Source: AOP-AllFactors-ExteriorFreeBinary-KappaCollision-AllSigns-ActualHessianPairs.md §5. Main proof independently audited PASS by parent; this supplement makes literal actual quotient at ε≠0 explicit and does not change theorem or gates.

Let D_L fixed old low span at collision ε=0 and C0=W/D_L, π fixed. For sufficiently small ε≠0 put F_j(ε)=ε⁻² π p_j(ε), analytic with F_j(0)=π Q_j; they are independent for ε near 0 by selected Hessian pivots. Choose one analytic quotient-coordinate map A(ε):C0→C^e whose kernel is span_j F_j(ε) and whose limit has kernel span_j π Q_j (e.g. fixed independent pivot row minors and ordinary analytic elimination). Then ρ(ε)=A(ε)π is the ACTUAL low quotient-killing map, including all P0(ε) radial vectors and all fixed low tangents. In particular ρ(ε)p_j(ε)=0 exactly, though π p_j(ε) need not be zero.

The component operator M_c(ε) is defined modulo P0(ε); choose any analytic lift to W from the true constant-rank high direct decomposition. Taylor identity q_j=p_j−εp_j′+ε²Q_j+O(ε³) gives EXACTLY after applying ρ(ε):
  ρ(ε) M_c(ε) q_j
  = −ε c_j ρ(ε) p_j′(ε) + ε² ρ(ε) M_c(ε) Q_j + O(ε³).
No bare-π quotient congruence asserted at ε≠0. As π B_j=0 and p_j′=B_j+2εQ_j+O(ε²), the scaled first term tends to −2c_j A(0)π Q_j=0. Scaled second term tends to A(0)π M_c(0)Q_j=A(0) M Q_j. All errors controlled by analytic finite maps. This limit is independent of lift because ρ(ε) kills P0(ε) for every ε, and ρ(0) kills P0(0). Thus actual scaled transfer matrices have the claimed independent limiting columns modulo all π Q radial fillers. The root's independent all-sign audit applies with this literal interpretation; unchanged actual Schur rank repair. No new multi-target claim.