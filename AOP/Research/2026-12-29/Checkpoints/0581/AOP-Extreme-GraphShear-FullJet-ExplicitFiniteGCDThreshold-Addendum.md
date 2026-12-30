# Explicit finite reduced-period gcd threshold for the actual graph-shear theorem

30 December 2026 JST. Standalone quantitative strengthening of independently accepted AOP-Extreme-ExactCritical-BothSigns-ReducedPeriod-oB-FullJet-StrengthenedIncidence-Addendum.md (SHA256 5e5184e36bfa6eb5b269b2acffdbf3643c9a359508e6d204f05e32b6dde4d6a0). The earlier proof needs merely a sufficiently small literal local d'/m, not its convergence to zero. We supply explicit constants. Covers some genuinely bounded gcd values (all above an explicit fixed threshold), but not gcd below that threshold. No H3 Lean.

## 1. Exact finite marker lemma
Let M fixed, ξ in compact closed interval [u,v]⊂(1,M/2) with inf ξ(1−ξ/M)>1. Put
 A0=min_{ξ∈[u,v]} [M(ξ−1)/ξ²−1] >0,
 C0=min_{ξ∈[u,v]} [1−ξ²/(M(ξ−1))] >0,
 Cθ=(v+1) M/(4u),
 Cj=M(v+2) Cθ/A0,
 η=min((u−1)/2, C0 M(u−1)²/(16v)).
Take any fixed K>0. Choose real ε>0 satisfying strictly
 ε<min(1, 1/K, (u−1)/(2K), η/[K(1+1/A0)+Cj], C0/[4(v+1)], C0/(4K)).
Parameters: actual marker ambient dim m, M equal mode dimensions L with ξ=M L/m, width d'≥1, n owners, surplus δ=mn−M L d' between 0 and K d'. Assume d'/m≤ε (with actual integer dimensions, and n≥d', m≥n automatically eventually / indeed from ξ≥u>1, n/d'=ξ+B/d'≤v+1, m/d'≥1/ε>(v+1)). Then in the same Cauchy specialization as previous, every nonzero marker relation numerator polynomial G of degree<n has coefficient rank n, hence every actual pre-restriction jet Xα has full last rank d'. Generic independent actual scalar chart open follows as previous uniform projective incidence.

Proof exact estimates. B=δ/m≤K ε, h0=ξ d', n=h0+B, n/d'≤v+1. If rank r=n−j with integer j≥1, previous necessary Wronski row and generic image inequalities hold:
 M d'(1−L/m−θ)≤r A(θ)+B−Ω,
 M L θ−m≤r A(θ)−Ω,
 A(θ)=M θ(1−θ)−1, Ω≥0.
Since A≤M/4, set θ0=1/ξ; second inequality gives θ≤θ0+Cθ(d'/m). For f(θ)=M d'(1−L/m−θ)−r A(θ), derivative negative for θ≤θ0: if θ0≤1/2 immediate; otherwise d'−n(2/ξ−1)=(ξ−1)d'−B(2/ξ−1)≥(u−1)d'−B>0. Throughout θ∈[0,1], |f'|≤M(d'+n)≤M(v+2)d'. At θ0, f(θ0)=(j−B) A(θ0), A(θ0)≥A0. As j≥1 and B<1, (j−B)>0. The row inequality f≤B therefore implies
 j≤B(1+1/A0)+Cj d'^2/m,
 hence j/d'≤[K(1+1/A0)+Cj] ε<η.
Therefore r/d'=ξ+B/d'−j/d'≥ξ−η>1, and r/m≤(v+1)ε.

Set ellα=d'−actual jet rank uα≥0, ell=Σellα. Exact Wronski condition yields ell≤r j/(r−d'). The previous joint full polynomial incidence excess is
 F=j(m−r)−δ+(r−d'−L)ell+Σellα²
 ≥j m [1−r/m−(ξ/M) (r/d')/(r/d'−1)]−δ.
Now t/(t−1) decreasing for t>1. At t≥ξ−η,
 (ξ/M) t/(t−1) ≤ ξ²/[M(ξ−1)] + (ξ/M) η/[(ξ−1−η)(ξ−1)]
 ≤1−C0 + (4v/M) η/(u−1)²
 ≤1−3 C0/4.
Thus bracket ≥3 C0/4−(v+1)ε>C0/2. Since δ/m≤Kε<C0/4, F>0 for every j≥1. The prior same-vector projective incidence exclusion of all rank/jet-rank strata proves full coefficient rank n. No approximate error term or asymptotic replacement remains in this lemma. Constants intentionally generous.

## 2. Exact finite gcd threshold in physical extreme source
Take same actual physical base Y≥2 nontrivial factors, D≥M fixed ordinary projected lower theorem, D=o(b), S=D+b−1,N=W b,p=N−q. Ratio x=q/S lies in a fixed compact range [x0,x1] with x0>1, x1<M/2 and inf strict gate >1. Choose γ>0 such that expanded [u,v]=[x0−2γ,x1+2γ] still within those strict gates. Use §1 with K=6M and its explicit ε.

Define G0 any integer strictly larger than
 max(8, 2M/γ, 8 x1/γ, 4+2/ε).
Assume gcd(q,S)=g≥G0 and reduced d0=S/g→∞; g need NOT tend to infinity. As in prior exact period partition, each local width d'∈[d0,2d0], n/d'−x→0 uniformly. Projected reserve n+ell0 with M≤ell0<2M congruent −q mod M, b1=ceil[p1(d'+M−2)/(M d'−p1)] satisfies b1≤d' and d'≥M eventually by x1<M/2 and d0→∞. Then S1=M+b1−2≤2d', m=S−S1≥S(1−4/g)>0, d'/m≤2/(g−4)<ε. Actual b1≤b−1 since d'≤2S/g and D=o b. Other physical R/core dimension and actual projected lower gates are identical to prior source, checked there via b1/d'→x/(M−x)<1 and >1/(M−1).

q1=M b1−p1≥0, q1≤M d'. Thus original ξ=q0/m=(q−q1)/m lies between x−2M/g and x/(1−4/g), so within [x0−γ,x1+γ] by choice G0 (g≥8 gives upper increase ≤8x1/g). In particular q0 positive and L=q0/M integer <m. Reserve conormal deficit δ_res=ordinary ceil slack+ell0 S1 < M d'+4M d'=5M d'. If local marker surplus positive and global local surplus Δ≤0, then marker δ≤δ_res<5M d'. If Δ≥0, use prior analytical nested extension with mode dim L+j, j=floor(Δ/(M d')), to keep δ' in [δ_res,δ_res+M d')≤6M d'. New ξ increases by Mj/m≤Δ/(d'm)≤q/(d'm)=O(1/d')→0 (since d0→∞, m≍S). So expanded [u,v] still covers it, all finite §1 gates. This is the actual retained subkernel; physical graph bank unchanged.

Everything else is the independently accepted actual graph shear: projected reserve H nonzero restricts nontrivially to some free R mode because active projected a_i⊗c_i span M×M; each retained nonzero marker relation Xα now full last rank by §1, so 1-generic physical shear and both signs. True period partition with one merged tail and common actual generic marks, projection/embedding all fixed-p widths, unchanged. Thus explicit finite threshold G0 yields exact both adjacent and every actual appended width for such p even when gcd is FIXED ≥G0. This result includes earlier g→∞ case but does not claim smaller constant gcd or bounded reduced width. Constants are sufficient, not optimal. Independent mathematical audit requested of literal inequalities.
