# Uniform two-dimensional curvature comparison (2026-12-08 JST)

Paper mathematics; original H2 OPEN. Exact target saved blob b9ea54b770ec502f2dc5884bfa3e4178546b9985, both parities and all filters retained. Starting ledger f48bd562cebe6c1b6541b43cf280ca31146b50de. This condensed remote manuscript records the proof; the expanded proof, exact scripts, outputs and SHA256 manifest are supplied in the local bundle. Targeted review, not archive-wide reproof or priority claim.

## 1. Setup and derivatives

Genuine complete ordinary forest S, distinct prime labels p outside {2,5}, unique parent supply, p+1=2^h_p 5^w_p prod_child q, h>=1,w>=0. Define P_p(z,u)=z^h_p u^w_p prod_child P_q-1. On z>=2,u>=5 all P_p>=p>0. Use s=ln z,t=ln u, c_p=(h_p,w_p), alpha_p=1+1/P_p, D_p=grad ln P_p, K_p=-Hess ln P_p. Exact differentiation gives D_p=alpha_p(c_p+sum_child D_q), K_p=alpha_p sum_child K_q+D_p D_p^T/(P_p+1). For total inverse-abundance log B=H_S s+W_S t-ln prod_root P_p=sum_p ln(1+1/P_p), K=Hess B=sum_p A_p D_p D_p^T/(P_p+1), A_p=prod_strict_ancestor alpha_q>=1. For F(S)=prod_p(1+1/p)<2 every A_p<2. Actual exact E has F(P)=2/[(1+2^-a)(1+5^-e)]<2.

## 2. New two-sided matrix comparison

Set M=sum_p c_p c_p^T/(P_p+1). For every such genuine forest K >= (25/81) M in Loewner order; if F(S)<2 also K <=128 M. No restriction on branching, depth, charge, exponent or size. Kernels of K and M agree even without F<2.

For arbitrary real direction v let d_p=(v dot D_p)/sqrt(P_p+1), b_p=(v dot c_p)/sqrt(P_p+1). Define (Td)_p=sum_child sqrt((P_q+1)/(P_p+1)) d_q. Distinct T rows have disjoint child supports. Row squared norm <=4/7: unary q=3 requires multiplier>=4 (ordinary p=5 excluded), ratio<=1/3; unary q>=7 ratio<=(P_q+1)/(2P_q)<=4/7; for >=2 children sum(P_q+1)<=prod P_q since P_q>=3, by induction, so ratio<=1/2. Thus ||T||<=sqrt(4/7)<4/5. Set A=diag(alpha_p). Then d=A(b+Td), ||b||<=(9/5)||d|| by triangle inequality. K>=||d||^2 directionally gives lower bound. Nonleaf label>=11, so ||AT||^2<= (12/11)^2*(4/7)=576/847<25/36. As ||A||<=4/3, ||d||<=8||b||. If F(S)<2, K directionally <=2||d||^2<=128||b||^2. Contraction also proves kernel equality. Mixed signs of v are allowed.

Trace upper bound on F(S)<2: 2^H_p 5^W_p=p F(subtree)<2p. In shell [2^j,2^(j+1)), H_p+W_p<=j+2, ||D_p||_2<=||D_p||_1<=2(j+2). Select one child per nonleaf to partition into distinct leaf-start paths, each at most one vertex per dyadic shell by odd labels and p_next>=2p-1. Leaf charge pairs h+2w<=j+1 give <=(j+2)^2 paths per shell. Therefore tr K<=8 sum_(j>=1)(j+2)^4/2^j=4656, using geometric moments from j=0 of orders0..4:2,2,6,26,150.

## 3. Bounded witnesses (inherited cap independently replayed)

The pure forest cap C*=1180591620717411303424/600933325557896522919<1.965 is from zero-charge-quotient-rigidity-20261207/PROOF.md blob1688297e2e37cb7c242ff30cb8b10e3c79ff975f. Reproduce via smallest-child path partition, U(p)=(p+1)/(p-1), branching successor>=2p(p+2)-1; for p<10000 maximize remaining path over termination, branching U, unary ordinary-prime 2^h p-1 below threshold, and first unary candidate beyond threshold; use U for p>=10000. The five envelopes at 3,7,31,127,8191 are 1440/967,8192/6583,8192/7791,8192/8127,4096/4095; other pure leaves have odd prime exponents>=17, tail product <=49152/49151. Finite recursion plus unbounded path envelopes, not a size assumption.

For R=2048,J=20, F(S_{>R})<=1/(1-B_R), B_R=2 sum_(ordinary prime smooth leaves ell<=2^J) 1/max(R,ell-1)+[(J+2)^2+2(J+2)+3]/2^J. Along each selected path, p_next-1>=2(p-1) telescopes to U of first high label; distinct leaves give the sum bound and high leaf shell counts <=(j+2)^2/4 give geometric tail. Exact trial-prime and independent sieve agree on 25 leaves and B_R<13/1000. C*/(1-B_R)<2/[(1+2^-10)(1+5^-41)]. If actual a>=10,e>=41 and every row p<=2048 pure, its downward-closed prefix is pure and yields contradiction. This is an independent rederivation of the low charged witness in charge-footprint-20261207/PROOF.md blob a587debed554c85a897d5a1895c0d93f71fedfc1, not a novelty claim.

## 4. New uniform full-rank bound

For actual a>=10,e>=41,8 not dividing e: odd e forces pure leaf3, e=2 mod4 forces13->7 (pure leaf7), and e=4 mod8 forces313->157->79, with raw charges (1,0) at157 and (4,1) at79. In first two cases take distinct charged row p<=2048 from section3; in last use79,157. All via true ordinary supply. For pure q, let A=h_q^2/(P_q+1), B0=1/(P_p+1), and charged (h,w), w>=1. Pair matrix G=[[A+B0 h^2,B0 hw],[B0 hw,B0 w^2]]. tr(G)G-det(G)I=G^2 gives G>=det(G)/tr(G) I, and tr/det=(P_p+1)/w^2+(h^2+w^2)/(A w^2).

At (2,5) first two cases have A>=1,p+1<=2048,h+w<=11: tr/det<=2169. Last case <=80+17*158=2766. K>=(25/81)G gives K>=(1/9000)I. On rectangle 2<=z<=3,5<=u<=6 first two cases A>=1/3 and 2^H_p 5^W_p<2p<4096 imply H_p+2W_p<=11; P_p+1<=z^H_p u^W_p<=3^11. Thus tr/det<=177510. Last case P79+1<=486, P157+1<=1455, ratio<=25221. 81*177510<25*600000. Hence on entire rectangle
(1/600000)I <= Hess B <=4656 I.
Both e parities and both X regimes, no unproved uniform parameter assumption. Small a<10 is already bounded.

## 5. Limit obstruction, not H2 proof

Every sequence admits diagonal subsequence with membership at each finite prime cutoff stabilized. Each label fixes its subtree polynomial. The individual terms ln(1+1/P_p) of B have value <=1/p, gradient norm<=2(j+2)/(p+1), Hessian K_p/(P_p+1)+P_p D_pD_p^T/(P_p+1)^2, norm <=(4656+4(j+2)^2)/(p+1). Shell counts above give uniform C^2 convergence on rectangle along subsequence, with same curvature constants in limit. In log coordinates a segment of half-length r=1/20 about rectangle midpoint fits in any direction. Central difference >=r^2/600000. Any affine-plus-ridge function L(s,t)+g(alpha s+beta t) has zero central difference in a perpendicular direction. Uniform approximation error therefore >=1/960000000. Transfer-neutral direction proportional to (X,Y) when nonzero is included. This excludes collapse of the whole varying analytic profile to one coordinate plus affine, not rational value at one point.

For a->infinity with bounded e the limiting abundance log at (2,5) is ln(2/(1+5^-e0)) after thinning; with e->infinity ln2. Neither is contradicted by strict convexity. No absolute a,e,X bound, derivative numerator bound or H2 proof; both general X regimes remain open. Next priority genuine arithmetic constraint on limit profile or coupled source equations, not merely scalar norm refinements.

## 6. Checks and provenance

Primary exact Python Fraction/trial division/recurrence vs ancestor and local sums, independent sieve/literal polynomial Euler derivatives: 1321 local trees in both, 3637 primary forests/7274 curvature checks/5344 rank checks, 2280 independent polynomial cases/6840 checks/4560 rank checks. Both twice identical outputs; pure cap and B_R agree. Initial incorrect expected geometric sum17920 corrected to4656, final tests only. Three known E controls e<41, no H2 witnesses. Finite checks supplement all-size proof. Prior scalar derivative/curvature/source-jacobian, pure cap, footprint, bivariate log profiles, latest marked-norm budget barrier compared, not archive-wide independent reproof. Lean helpers arithmetic only, local Lean/Lake exit127, success unconfirmed until CI. No official submission, old repo, role/lease change. Public #1052 and Formal Conjectures index OPEN as retrieved; not a new resolution.
