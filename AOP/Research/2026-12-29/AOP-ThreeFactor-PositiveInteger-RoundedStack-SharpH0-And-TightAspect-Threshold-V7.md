# Sharper explicit positive-integer approach threshold: actual rounded stack with K/E<=A-1/4

30 December 2026. Pure arithmetic improvement consuming the previously independently accepted rounded typed-base exact theorem (n>=3 and n2 extensions), bounded-h bulk/tail actual theorem and its new literal-color/regular-flow gates. Does not change any geometric proof or promote a numerical global B_a. Source AOP-ThreeFactor-Global-Explicit-Candidate-B-Compiler-V7-SharpIntegerStack.js, prepend half compiler V2 and compact interval V4. Other V6 terminal components byte-identical arithmetic.

## 1. Exact aspect and much smaller large-h gate

Fix a>=7,n,A>=2,n+A=a,P=a-2,d=A-2,g=nP,F=(n+1)P,C=aP+1. In actual positive integer orientation r=n b+h with h>=0, nominal sigma=a c/(b+c)=n+alpha, actual floor gives 0<=alpha<=eps=1/(128a) inside selected integer window. Necessarily alpha>=0 (floor less than continuous rank). Thus actual ratio s=c/b=(n+alpha)/(A-alpha) in
    s_min=n/A <= s <= s_plus=(n+eps)/(A-eps)<n-1.
Last inequality strict uniformly under n,A>=2,a>=7: n-1-n/A>=1/2 in all cases (n2 A>=5, or A2 n>=5, remaining n,A>=3), and eps perturbation <<1/2. Code also directly checks. Previous coarser lower n/(2A) and upper min(2n/A,(n/A+n-1)/2) unnecessary for positive deviation orientation.

For sorted smaller width >=64aC and >=16AF, exact K/c=alpha+epsilon_floor*b/c<=eps+C/c<=3/(128a), F/c<=1/(16A). Therefore c>=2K. Let
    E0=max(ceil(4g/(4A-5)), (n+1)(d+1)),
    H0=ceil(E0/s_min).
Exact b E=h(c+P)+Delta>=h c from true floor. Hence h>=H0 guarantees E>=E0. In particular K/E=1+g/E<=A-1/4. Put x=Q/E,y=z/h, Q=c-K+F. Then
  (x+2)K = (c+K+F-2g)*(K/E)
           <= (A-1/4)*(c+K+F).
Subtract from Af=A(c-2K): difference >=
   c/4 - (3A-1/4) K - (A-1/4) F
   > c*(1/4 - 9/128 - 1/16) >0,
using A<a. This is the exact full raw stack sufficient gate (x+2)K<=Af. Also x>=c/K-1>=128a/3-1 and y>=128a-1 for h>0, so both exceed k_*+1 with k_*=ceil(P/(d+1))<=a (n2 k_*=2). z>ceil((n-1)/(d+1)) from b>=2(ceil((n-1)/(d+1))+1), h/b<=eps. E>= (n+1)(d+1) exact typed literal fill. In n2 accepted source AOP-2-N2-TypedPole-BaseLiteralFill-DenseResidual-RoundedIntegerSeam.md §1 specifically needs E>=3(d+1), not E>=3P (that latter is raw cyclic literal theorem, not typed fill). Therefore all exact rounded gate hypotheses proven at this SMALLER h threshold, no independent width-L N assumption. Previously used E0>=4g, H0>=2A E0/n; both dramatically reduced. h=0 exact coefficient theorem unchanged, sorted width>=A(g+a+1) suffices.

## 2. Sharper bounded-h constants

For h<=H0, impose b>=(H0+1)P. Exact E=(h c+hP+Delta)/b, Delta<b+c+P gives
    1<=E < (h+1)s+1+(h+1)P/b
             <= (H0+1)s_plus+2.
Thus choose E_max=ceil((H0+1)s_plus+2), K_max=E_max+g. Also h/E<=1/s_min=A/n. Use actual previous multiple literal color and all-tail-excluded flow gates:
 L_star=ceil(P/(d+1)), M_res=g-d-1, S=1+ceil(E_max/M_res).
 T0_max=max(F,S),
 HL_max=max(H0+ceil(P/s_min), H0 L_star),
 HT_max=max((n+1) HL_max,H0 S),
 N_max=HT_max+H0+ceil(F/s_min)+1,
 WT_max=E_max+max((n+1)max(P+d+1,E_max L_star), E_max S).
Same proof as previous AOP-2-BoundedInteger-SharpTail-Flow-ExplicitUniformThreshold-Arithmetic.md: if E<d+1, h ceil(P/E)<=H0+P/s_min and E ceil(P/E)<=P+d+1; otherwise exact L_star. These bound h T0, w_tail and N_tail, with hF/E<=F/s_min. No new geometric assumption. 
M0/Mmax/Cmax/Bstar, Qreq/Preq and linear width formula remain exactly same, but use tighter s_min,s_plus and new constants. Add b>=(H0+1)P to explicit max. All inequalities from prior finite Hall proof checked by same algebraic substitution (q lower, packet count, reserve capacity, r-w, c>=2K). No PRE expansion. 

Even near-square fixed positive q<=25 (a even>=8), orientation n=A=a/2, h<=ceil(25a/4)+1, c/b=1+(P+q)/b. At b>=400a ratio in [1,51/50], so consume bounded-h formula with s_min=1,s_plus=51/50; add same b>=(H0+1)P. True floor h positive as prior exact plateau arithmetic. No near-square new proof required.

## 3. Custody and scope

V7 changes only positive integer stack threshold and bounded-h constants/near-square aspect bound; no other dispatcher branches. Internal a7 arithmetic smoke succeeds with 68 compact certified intervals and positive-integer component now much smaller; numeric global B_a is not promoted, pending independent full arithmetic DAG and source checks. General monotone/Pareto theorem and finite (7,7,c),(7,8,c), square a7 exact classifications remain separate. No new finite tensor sweep. This is an exact sufficient threshold improvement, not optimal or necessary condition.
