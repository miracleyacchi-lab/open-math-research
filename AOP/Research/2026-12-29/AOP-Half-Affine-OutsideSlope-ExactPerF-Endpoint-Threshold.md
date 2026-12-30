# Exact per-f nearest-endpoint exclusion in separated half compiler

30 December 2026. Pure arithmetic refinement of AOP-Half-Affine-Finite-Gate-Exact-Rational-Compiler-V2.js exterior bound; implemented V3 together with independently audited n1 small finite direct-line inequality. No geometric branch changes, no numerical global B_a promotion.

Use small-n oriented separated half with v0=2n+1, rho=(2A-1)/v0>2, positive K and fixed integers f,d0=z-h. Exact c=2K+f, h=rho K+Hc, Hc=(A f-n d0)/v0, E=K-g, T=f+F+g. Then exact
 Delta=(d0-rho T)K -d0 g-Hc T,
 Dtan=2(rho+1)K+(2A f+d0)/v0+f+P.
True floor 0<=Delta<Dtan. Earlier exact offset rectangle [flo,fhi]×[dlo,dhi] unchanged. For a FIXED f, Delta as function of integer d0 has slope K-g+nT/v0; Delta-Dtan slope K-g+nT/v0-1/v0. At K>=floor(g-nT/v0+1/v0)+1 both positive.

Eventual strip in d0 is rho T<=d0<=rho T+2(rho+1). To exclude all integers BELOW it in prescribed rectangle, need only largest available dL=min(dhi,ceil(rho T)-1), provided dL>=dlo. At this dL affine-in-K Delta=qL*K+cL with qL=dL-rho T<0 and cL=-dL*g-((Af-n dL)/v0)*T. For K>=floor(cL/(-qL))+1, Delta(dL)<0, hence all lower d0 impossible by monotonicity. Above strip use smallest dH=max(dlo,floor(rho T+2(rho+1))+1), provided dH<=dhi. At dH Delta-Dtan=qH*K+cH-cD with qH=dH-rho T-2(rho+1)>0, cH=-dH*g-((Af-n dH)/v0)*T, cD=(2Af+dH)/v0+f+P. For K>=ceil((cD-cH)/qH), Delta-Dtan>=0, hence all larger d0 impossible. These are exact signed rational inequalities incl equality upper violation, no loose absolute constant estimate.

Take K_f max of the applicable thresholds and 1, then sorted smaller c=2K+f>=2K_f+f implies outside strip impossible for this f. Max over already finite f range; no enumeration of d0 outside strip. Existing in-strip enumeration and affine gate compiler unchanged except separate n1 finite bound. Uses original proved offset rectangle and true floor sign; no claims at wrong orientation/half ratio. Implementation AOP-Half-Affine-Finite-Gate-Exact-Rational-Compiler-V3-N1DirectNoSqrt-ExactOuterEndpoint.js. Exact internal a7 arithmetic smoke shows much smaller outside bound, not promoted. 
