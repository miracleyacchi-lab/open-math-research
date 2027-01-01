# Explicit shape corridor and orientation-aware exact raw dispatcher (accepted previous geometry)

2027-01-01 JST. Immutable addendum to finite high-q raw-I/II dispatcher4da574f7e7cc03387979ba15267720faa9c0e7937c792f6e186dd6cbf36f0b9b and strict caseIII dispatcher dc43d0d3124027540451f0d81d47795cb7b7dc9868eb8b8b576c08ab91d67469. Uses only old independently accepted actual CP0445/0452/0454/0455 source gates and their physical rank proof, no old computation. Independent audit of new shape arithmetic/dispatcher requested. Source readbacks: CP0455 actual t>=P root PASS blob1aae20902c324394bd00878056298574f37be193 and proof61524853908cee31603b2ea4c6bb2e09d87fb2a4, commitde5877bd2a7fe9cf0d5bc90458eec5e1c627594a. All earlier exact receipts in prior dispatcher. No Lean, PAPER or universal AOP.

## 1. Shape-only finite corridor for q>=8, including raw I/II and III

Fix any odd a=2n+1>=7,A=n+1,P=a−2,g=nP,F=A P, sorted b0>=a,c0=b0+P+q. Suppose
     q>=8,
     b0>=32 a²,
     (50a−21) q <=42 b0.
Then for BOTH true critical r separately, expected actual tangent rank follows from accepted finite three-pole/pseudo-spare raw cases. This extends previous strict K>Af linear strip well into K<=Af without needing to assume which regime is entered by the literal r. All following exact inequalities checked using actual true r.

Continuous f*=a b0 q/(2b0+2P+q). Last shape bound gives 50a q<=21(2b0+q), hence f*/b0<21/50 (strict positive P). True f=2r−a b0 satisfies |f−f*|<2, so f< (21/50) b0+2. Also f>=2P positive: b0>2g and q>=4 as previously exact low-f lemma. K=(b0−f)/2>0, E=K−g. Since g<a²/2<=b0/64,
    E>(29/100−1/64)b0−1 > (13/48)b0
(the coefficient difference 17/4800 times b0>=32·49 exceeds1). Thus E>F, indeed (13/48)32 a²=(26/3)a²>F. This explicit bound eliminates the small-E guard inside corridor.

C=g+f. Show C/E<=8/5 using exact rearrangement:
    C/E<=8/5 iff 13g+9f<=4b0.
Here 13g+9f < (13/64+189/50)b0+18=(4−27/1600)b0+18 <4b0, since b0>=1568. Thus ratio strictly below1.6. Further q/b0<=42/(50a−21)<1/7 and <1/(2n) (a=2n+1). Also 2P/b0<1/(16a)<1/(32n). Therefore 2+2P/b0+q/b0<2+1/n=a/n, giving f*>nq. For BOTH signs h=E+f−nq>E−2>100 (true floor f>f*−2; ceil at least). Let s=ceil(h C/E). Then
     s/h <=C/E+1/h < 8/5+1/100=161/100,
so s²−h s−h²<0 (161²−100·161−100²=−179<0). All three actual moment width-three gates via prior exact s-reformulation (convexity on [0,s/h]), no generic stack independence assumption. This eliminates the s-gate even when actual n3 pseudo-spare is used.

Signed room actual |Δ|<2b0+2P+q. With q/b0<1/7 and 2P/b0<=1/112 (since a>=7), E>(13/48)b0,
    |Δ|/E < (2+1/7+1/112)/(13/48)
           = (241/112)*(48/13) <8.
Original t=floor((hF+Δ)/E) (true sign) consequently
    t >= F−10 >= P
since h/E>1−2/E, E>=F, |Δ|/E<8, F=A P>=4P and P>=5. Thus third t-gate and z>=z_A>0, true h in (0,b oriented), n actual floor r/b. Note floor t integer no artificial extra inequality at exact division. All actual low/chunk and cyclic spacing E>=F gates satisfied.

Now split per true literal r:
* K>Af: strict linked case III. Since q>=8,E>0, exact previous dispatcher guarantees f>=ceil(3g/(n−1)), all old actual finite conditions automatic. No need s/t bounds above for this branch (but compatible).
* K<=Af: exact raw I or II. q>=6,E>=F implies f>=3P by prior actual inequality (both critical ranks). Thus case II raw reserve incidence (A−1)f>=3g; its high-label cap automatic under s-gate/E>=F as previous dispatcher. Case I Af>=2K true raw stack independent and no additional cap. CP0445 n>=4 cubic or CP0454 n3 pseudo-spare + CP0455 t>=P use ALL exact gates proved above. Actual physical tangent rank expected.

Both signs independently (literal r differs by1 nonperfect), can combine lower independence and upper full ambient. This gives all ranks on explicit variable-q corridor approximately q/b<=0.84/a with b>=32a², rather than earlier strict K>Af strip of order1/a². q=1..7 with same b bound separately handled by actual uniform-small-gap proof d0dffa… if independently accepted; no inference from this q>=8 proof alone to those. Outside corridor not defect, exact tests §2 may still pass and use existing proofs. b<32a² finite per a but not uniformly globally. No computational width scans.

## 2. Generic orientation-aware exact old theorem predicate outside fixed near-half n

Use any prescribed 3-factor shape (a,b,c) with a>=7, choose either actual orientation of the last two axes b,c. For literal critical r compute ACTUAL
 n=floor(r/b), A=a−n, d=A−2,P=a−2,g=nP,
 h=r−nb,z=b−h,K=Ac−r,f=c−2K,E=K−g,w=c−K,C=g+f,F=(n+1)P,
 Δ=abc−r(a+b+c+P).
If n,A>=3,h>0,f>=0,E>=F, then K>0,w>=E,C>0, z>0 by h<b, and true paired identities exact: r=(2A−1)K+A f (algebra from K=Ac−r,c=2K+f); and zE−hw=hF+Δ follows zE−hw=bK−bnP−hc+hnP=abc−r(b+c+P)+(n+1)hP. No fixed n=(a−1)/2 assumption. Compute integer s=ceil(hC/E)>0. Exact generic moment/path tests:
     s²<=h(s+h),
     h F+Δ>=P E.
First entails all three width-three inequalities exactly via convexity as previous dispatcher, z_A=h+s, e_A=z_A E−h w∈[0,E), h<=z_A−1; second equivalent t=z−z_A=floor((hF+Δ)/E)>=P, so z_A<=z and z>ceil((n−1)/(d+1)) because t>=P>=n−1 for A>=3. Low rank, E>=F cyclic distinct-target condition retained. 
Use EXACT one of accepted raw gates:
  I: A f>=2K (actual independent raw stack);
  II: K<=A f<2K, (A−1)f>=3g, (n+1)h<=(2A−2)E (actual one-short reserve incidence and high polynomial row count);
  III: 0<A f<K, (A−2)f>=3g, (n+1)h<=(2A−3)E (actual two-linked short incidence and high coord bound; second (A−1)f>=3g automatic).
These are verbatim finite CP0452 case predicates in integer algebra, not guessed substitutes. Raw I actual CP0445 paired independent stack, raw II/III true normalized evaluation-module relations and joint low roots/projective pole arrays; CP0455 extends d>=1,t>=P with same actual literal rank, n>=4 cubic and n=3,A>=4 pseudo-spare (a>=7 ensures if n3 then A4, and if A3 then n>=4). If one orientation passes ALL these exact checks, the prescribed rank r has expected tangent dimension at actual original shape (axis permutation invariant). Test other orientation if first fails; lower and upper may pass different actual orientations. Only when both criticals verified claim all ranks; perfect r one gives independence+ambient by square rank. No arbitrary n or clause h=0, n/A<=2, f<0 forced into this theorem. Other known exact marked/induction/unbalanced/typed-overlap results can be invoked on their own true guards; failure of this predicate is an unresolved route, not an AOP defect. 
This explicit finite predicate can reduce high-relative-q cases where fixed n=(a−1)/2 no longer true; do not retain n if r/b crosses an integer. Existing CP0458 compact aspect result separately known, no duplicate proof or asymptotic interpolation. This document does not claim every shape in those residual categories passes the predicate.

Independent audit of receipt-conditioned arithmetic only, no new actual rank computation. No whole AOP.

