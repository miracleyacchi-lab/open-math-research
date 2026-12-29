# Swapped affine-ray propagation for the opposite integer-Gale a3 seeds

30 December 2026 JST. Separate corollary of the exact integer-opposite-Gale Fourier theorem `AOP-2-A3-Integer-Opposite-Gale-Degree-FixedRoot-Fourier-Joint-Transfer.md` and the already established universal variable two-slot packet and affine rational seed bridge. Requires the Fourier theorem to pass its independent review. This validates the slope <1 use explicitly, not by dropping a hypothesis silently.

Take integer P≥2, let ρ=(2P+1)/(P+2)>1, σ=1/ρ=(P+2)/(2P+1)∈(1/2,1). The target original dimensions are (3,b,c) with c+1=ρ b, equivalently b=σ(c+1). Split the original larger factor c into blocks, and regard b as the other target width. In the affine-seed-bridge notation replace its b by n=c and its c by m=b, so m=σ(n+d), d=1, M=3. Its ratio parameter is
    ell=(1+σ)/(2-σ)=(P+1)/P=A/B,
    A=P+1, B=P, gcd(A,B)=1, A>B.
Thus the universal variable packet requires local n_i≥H_i, which follows exactly as before (strict A>B), and uses the actual three-axis graph (no grouped purity issue).

The perfect local seeds along this swapped affine ray are
    n0=(P+1)t, H0=P t, r0=(P+2)t,
    m0=(P+2)((P+1)t+1)/(2P+1).
These are the original (3,m0,n0;r0) shapes of the opposite-Gale theorem. Indeed q=r0-n0=t, v=2n0-r0=P t=Pq. The other Gale dimension u=2m0-r0=(P+2)(t+2)/(2P+1), and because the shape is exactly perfect the identity p=P u-(P+2) holds. Hence with k=P-1,h=u-(P+2), p=k u+h, 0<h<u once t>2P-1; also q=t≥2P+1=2k+3 eventually. All required dimensions are in the gate m0,n0≤r0≤2m0,2n0 for such t (r0-n0=t≥0, r0-m0=p≥0, u>0, v>0). Thus every sufficiently large compatible t is an actual full/independent perfect seed by the Fourier theorem.

To check the swapped arithmetic thoroughly, write σ=J/K reduced. Then K divides 2P+1 and gcd(A,K)=1 since gcd(P+1,2P+1)=1. The local width m0=σ(A t+1) is integer iff A t+1≡0 mod K, so compatible t form one nonempty progression mod K. Two consecutive sufficiently large compatible t0,t0+K are actual perfect seeds. For perfect target n=A t, H=B t and compatible t, divide by g=gcd(t0,K)=gcd(t,K); standard two-generator semigroup argument gives every sufficiently large such t as nonnegative combination of t0,t0+K. The exact same seed block proof applies.

Nonperfect case also does not require σ>1. We record each place its magnitude enters, following the original affine seed bridge. For target m=σ(n+1), expected rank R*=3σ n/(1+σ). For either adjacent integer R let H=2n-R and s=A H-B n. Lower floor gives s∈{1,...,A-1}, upper ceil gives s∈{-A+1,...,-1}. For a regular block width n_i/H_i=A/B, r_i=2n_i-H_i, its total true mixed room is
    H_i(m+1)-n_i[R-m+2] = n_i(R*-R)
by σ=(2A-B)/(A+B). This is independent of whether σ is above or below1. Its pure old seed width m0 is fixed while target m=σ(n+1) grows because σ>0; outside count R-r_i nonnegative eventually.

Choose one fixed exceptional n_e≡n mod n0, in a sufficiently large fixed interval of length n0, put H_e=(B n_e+s)/A (integer) and r_e=2n_e-H_e. As A>B, arrange 1≤H_e≤n_e and r_e≥3 for all finitely many residues, and H_e≥d=1 for lower. The same exceptional true independent seed with one point per last coordinate C0=r_e works for lower (ordinary pure-radial quotient argument); full seed C0=1 with ≥3 first-axis basis marks works for upper. Both fixed C0 are less than target m eventually, regardless σ<1.

The new packet room is (m-C0)(n_e+H_e)-(R-r_e)n_e. Its leading coefficient in n is
    σ H_e - (R*/n-σ)n_e
    = (R*/n-σ)(ell H_e - n_e),
where R*/n-σ=σ(2-σ)/(1+σ)>0 because 0<σ<2. Thus its sign is strictly the sign of s and agrees with old seed sign for all sufficiently large n. The universal variable packet therefore gives actual local full/independent as appropriate; no required side ordering of the two non-core widths occurs in its statement. The parent direct-sum argument for A blocks and simultaneous actual rank opens is identical. All thresholds are finite for each fixed P.

Accordingly once the opposite Fourier perfect seeds are accepted, the swapped bridge proves every sufficiently large integer pair on the opposite affine ray c+1=ρ b has expected BOTH critical ranks and hence every rank. The earlier integer p/u theorem already supplied the other affine ray c=ρ(b+1). These are two exact affine rays per fixed integer P, not an interval or proportional-ray extrapolation. All changes are just swapping two genuine tensor factors and checking the seed arithmetic/algebra at σ<1.
