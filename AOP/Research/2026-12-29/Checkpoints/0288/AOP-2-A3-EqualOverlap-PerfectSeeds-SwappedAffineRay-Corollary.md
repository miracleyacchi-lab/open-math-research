# Perfect seeds and swapped affine rays from both-noninteger equal-overlap Gale theorem

30 December 2026 JST. Direct corollary of the independently approved `AOP-2-A3-Both-Noninteger-Gale-EqualLength-FourierOverlap-Chains-Joint-Transfer.md` and approved swapped affine-ray variable packet proof `AOP-2-A3-Opposite-Integer-Gale-Swapped-AffineRay-Propagation.md`. No new rank/conic construction, no interval claim.

Fix integers k≥1,N≥2 and put
    A=(k+1)N+1, B=kN+1, C=2A-B=(k+2)N+1,
    σ=C/(A+B), ρ=1/σ=(A+B)/C.
Then A-B=N, gcd(A,B)=gcd(B,N)=1, A>B, 1/2<σ<1, and (1+σ)/(2-σ)=A/B. (Indeed 2-σ=3B/(A+B), 1+σ=3A/(A+B).) For integer Δ sufficiently large, take the ORIGINAL (3,b,c) shape and rank
    c=n=AΔ, b=m=σ(n+1)=C(AΔ+1)/(A+B), r=CΔ.
Require integer b. Then r(b+c+1)=3bc by direct substitution (r=3σ n/(1+σ)=Cn/A), i.e. true perfect. Also q=r-c=(C-A)Δ=NΔ, v=2c-r=BΔ. Hence kq<v<(k+1)q and v-kq=Δ, exactly the equal-overlap parameter.

The other Gale values are
    u=2b-r=C(NΔ+2)/(A+B),
    p=r-b=C(BΔ-1)/(A+B).
Thus p/u=(BΔ-1)/(NΔ+2). Subtract k: numerator BΔ-1-k(NΔ+2)=Δ-(2k+1)>0 for Δ≥2k+3; subtract from k+1: numerator (k+1)(NΔ+2)-(BΔ-1)=(N-1)Δ+2k+3>0. Hence p=k u+h with integer 0<h<u. All other hypotheses b,c≤r≤2b,2c (p,q,u,v nonnegative) hold for these Δ. The equal-overlap theorem applies and gives full + independent at every such literal perfect rank. Thus true perfect seeds for all sufficiently large compatible Δ.

For complete swapped affine ray, take n=c and m=b in the variable packet bridge, first core dimension M=3,d=1. Its ratio ell=A/B>1 matches above; σ>0,σ<2, so the previously approved slope<1 extension applies. Let K be denominator of reduced σ; K divides A+B and gcd(A,K)=1. Compatibility m0=σ(AΔ+1) integer is unique Δ≡τ mod K, with infinitely many large Δ; choose two consecutive compatible Δ0,Δ0+K above threshold. They give actual perfect local seeds, and perfect parent points along same progression assemble by the two-generator argument (after dividing gcd). For ANY sufficiently large nonperfect integer pair m=σ(n+1), the same affine bridge using one compatible perfect seed and one fixed residue exceptional block gives both true adjacent critical ranks, with strict-sign exceptional estimates valid at σ<1. Thus both floor/ceil, all ranks at every sufficiently large integer pair on the original opposite affine ray
    c+1 = ρ b,    ρ=((2k+1)N+2)/((k+2)N+1).
This is a family of rational slopes indexed by k,N and uses the genuinely nonintegral Gale overlap degree. It does not establish any continuous aspect interval or all other rational slopes. No Lean or literature novelty assertion.
