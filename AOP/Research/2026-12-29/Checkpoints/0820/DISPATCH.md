# Near-balanced intermediate three-factor residual: explicit certified dispatch complement

2027-01-01 JST. Planning/dispatch checkpoint, NOT a new whole-domain proof and NOT an enumeration of the finite formats. Domain sorted vector dimensions 7<=a<=160, a<=b<=c<2b. The independently accepted CP0787 base envelope is preserved; even pooled/odd bridge and new common double-pole proof may be added only under their separate acceptance records. The exact membership test below is a complement of explicitly named verified theorem gates, not a claim every remaining format is mathematically defective or unknown to the literature. The very large containing box is NOT used as residual count. All conclusions using strict/even square PAPER upper state that dependency; no Lean or official closure.

## 1. Critical ranks, separate upper and lower

P=a-2, L=b+P, D=L+c, N=abc, m=floor(N/D), r=ceil(N/D), sigma=rD-N. All formats in wedge are strictly balanced: (a-1)(b-1)>2b-1 for b>=a>=7. For b<c the pinned previous strict paper supplies actual ceiling at r; inherited paper dependency, not freshly independently full-chain or Lean. For c=b and even a the separate even-square paper gives ceiling. NEVER use the strict rectangular source at c=b. A proved true floor and true ceiling suffice for every rank by deleting/appending marks. At perfect m=r, either full-rank ceiling or independent floor suffices for both.

Upper of odd square a=2s+1,b=c: exact existing independent paired-poly donors use minimal receiver b0=s or s+1 with the SAME parity as b. Let b=2u+p, p=b mod 2. Baseline floor mark index
    m0=a*u-s^2              (p=0),
    m0=a*u-(s^2-s)          (p=1).
Independence at m0 for b>=b0 from actual floor donor sources. Upper at m0+1 if (b-b0)/2>=a b0^2, from true special pure-core donor upper; a7 odd-width uses separately audited special certificate in same gate (63 donors). These lower and upper gates can be applied using literal m=m0 and r=m0+1, respectively, never just approximate dimensional plateaus. This sharper exact per-parity decision avoids treating a square's b>=CP0787 uniform threshold as the only known gate. At perfectness and lower independence also get upper directly. For even square a=2s, existing unconditional lower at m0=s(b-s+1), so test literal m=m0.

## 2. Known all-rank cubes/quasi-cubes and short strict strip

Lickteig (1985) primary pp.108,110, §2 "good" definition, independently audited:
- cube (a,a,a), a>=7: Thm4.4.
- sorted (n,n,n+2), n not congruent 2 mod3: Prop4.2 exact perfect rank n(n+2)/3.
- sorted (n-1,n,n), n congruent 0 mod3: Prop4.2 exact perfect rank n^2/3.
These are prior literature, not our new proof. In all three cases remove format from this residual. The latter two are perfect and may overlap the prior paper upper; no doubled credit.

For c<=L, tau=L-c in [0,P], actual V3 gives independent r0=floor(a(2b-tau)/4). Do NOT assume r0=m for small b. There is an exact simpler condition, with j=4-[a(2b-tau) mod4] in {1,2,3,4}:
    m=r0  iff  a*tau*(2P-tau) < j D.
Indeed exact R*-a(2b-tau)/4 = a*tau*(2P-tau)/(4D); j/4 is the positive distance to the NEXT integer, including residue0. Thus the entire c=L seam independently covered, and for each fixed a,tau and parity of b the V3 uncovered interval has an explicit finite upper width
    2j b <= a*tau*(2P-tau)-j(2P-tau).
This is exact arithmetic membership, stronger than using only the cubic uniform threshold. For squares tau=P this only gives lower; use §1 upper or literature separately.

## 3. Explicit remaining width intervals before local gates

Use the immutable CP0787 thresholds.tsv and details.tsv (their actual source proofs audited). Let B_near(a) the old bound; b>=B_near means all ranks in this near wedge (inherited upper where stated). Even new pooled and odd bridge threshold candidates remain separate and may each replace ONLY their own accepted gap/parity gates, never alter the other parity table or earlier source proofs.

For c=b: classify lower and upper separately by §§1-2; odd finite residual may need BOTH. If b<c:
- Short c<=L: beyond the exact inequality of §2, all passed points closed. Remaining widths per a,tau and parity bounded as shown.
- Tiny gaps t=c-L in 1..25: remove b>=B_floor_gate(a,t,b mod2) from CP0787 details (even axis parity stored as 'both'). For a>=88 all t>=10 in this strip independently removed by earlier signed Hall gate a>=88,b>=a,10<=t<=sqrt(ab), since sqrt(ab)>=a>=88. Thus a>=88 tiny gap residual is only t=1..9 before local gates.
- Wide t>=26,c<2b: old exact lower gate b>=400a, so possible residual only a<=b<400a. For a>=88 remove t<=floor(sqrt(ab)) by the earlier signed Hall proof. Keep t>floor(sqrt(ab)), where needed, up to c<=2b-1. No claim c=2b.

The old high-side f1/charged/FOLDED and new high-density multipole family gates cannot be applied wholesale inside this wedge. In fact for c<2b,
    m<2ab/3, E_old=ab-m>ab/3.
For a,b>=7, (a-1)(b-1)>=36ab/49>2ab/3, so m cannot equal (a-1)(b-1) (f1). Also 2(E_old-b)> (2a/3-2)b>=8b/3>b+a-4, excluding charged high gate. If b>=a^2, then E_old/L>ab/[3(b+a-2)]>a/4, excluding FOLDED high-side gate. The newer CP0757/0762/0766/0773/0780/0789 high-density domain r>(a-2)b has no intersection because 2a/3<a-2 for a>=7. We do not extrapolate those geometries to near-balanced.

## 4. Exact fast conditional primitive arithmetic filter

Consume independently accepted primitive bounded multidegree filter from old exact dispatch §4 (audit commits eafe5f4096e77a48accf366e5955a9ec28f60356 and b6c9ca34e9371b714357dc881f4e88d12a25fbb6). Only when an actual ceiling at r=m+1 is supplied. A positive floor defect e must satisfy G|e, e+nu(e)+1<=sigma, and for each d_i in {a,b,c} there exists 0<=u_i<=D-d_i with m u_i congruent e mod d_i; G=lcm(gcd(m,a),gcd(m,b),gcd(m,c)), nu(e)=min j such that j(j+1)/2>=e. This is a NECESSARY defect test, not proof of defect when candidates exist.

In this exact near wedge, once G|e, congruences for a,b automatically admit nonnegative representatives <=D-a or D-b: each least representative is <d_i/gcd(m,d_i)<=d_i, and D-d_i>=d_i-1. For c, if gcd(m,c)>=2 then least representative <c/2<b<=L, so also automatic. If c<=L+1 then every least representative <c<=L+1, again automatic. Only case requiring extra check is gcd(m,c)=1 and c>=L+2. There u_c=(m^{-1} e mod c) in [0,c-1], requiring u_c<=L.

Let T=max e>=1 with e+nu(e)+1<=sigma, T=0 if no e. Monotone, exact integer binary search, and nu via exact triangular bound. Let H=floor(T/G). If H=0 filter closes. If H>=1 in automatic cases, candidate set nonempty. Otherwise write A=(m^{-1}G mod c) and e=Gk, k=1..H. Exact count of possible candidates is
    H - sum_{k=1}^H( floor((A k+c-1-L)/c)-floor(A k/c)).
Difference is 1 iff residue>=L+1, exactly disallowed c condition. The two sums computable via Euclidean floor-sum algorithm in O(log c) divisions, no enumeration of e or formats. Zero count supplies independence when ceiling known; nonzero count means only this filter fails. This is a new arithmetic simplification of the prior correct filter, no new rank geometry or claim that all passing candidates are defects.

## 5. Additional accepted finite orientation gates: narrow conditions, not extrapolation

At either orientation use the SAME literal floor m and n=floor(m/b_oriented), h=m-n b, A=a-n, K=A c-m, E=K-nP,w=c-K,F=(n+1)P,z=b-h, f=c-2K. The following direct predicates are exact accepted-source sufficient gates (old finite dispatch §§3-5; not all points failing them unproved).
- Integer-left h=0, 1<=n<=a-2, b>=n, b,c<=m, c>=A K, exact earlier coefficient-space theorem. No rounded density substitution.
- Rounded typed-base (n>=3,A>=2): h>0,z>ceil((n-1)/(A-1)), K,E>0,f>=0,E>=(n+1)(A-1), x=(w+F)/E, y=z/h, min(x,y)>=k_*+1 with k_*=ceil(P/(A-1)). Exact k=max valid rounded choice as old dispatch: if x integral k=x-1; else k0=floor x, choose k0 if y>=k0+1 else k0-1. Require k>=k_*, z-kh>0,w+F-kE>0 and (k+2)K<=Af; root0468/0480 rounded typed-base actual residual width3 or direct sign cone. This note implements a conservative residual shape check too: both residual ratios strictly contract (<1) or both strictly in (1,2); endpoint equality is left for the original source's separate direct gate instead of guessed here. Since actual floor gives y>=x, opposite case not assumed.
- Other exact old typed/direct moment/overspill gates in the existing dispatch §5+ and independently archived finite local witnesses should be consumed when their actual exact hypotheses verified. Don't mark points removed just by compact/asymptotic labels whose finite size conditions not verified. In this wedge A>=3 in both orientations since m/b<2a/3<a-2, so d=0/A=2 grouped branch not needed here. n=1,2 may occur at small widths, so do not extrapolate n>=3 source.

The separate current common double-private-pole theorem is a candidate until its independent audit passes; then its exact finite gate §1 can be added directly, without uniform threshold or finite-width sweep. Its fresh physical roster sample (8,129,136;m517) demonstrates the actual gate; no assertion that all previously existing narrow local witnesses missed it.

## 6. Precise meaning of remaining and replay

Define the explicitly certified near-wedge dispatch complement as tuples not covered by the prior literature all-rank gates, satisfying the relevant layer inequalities in §3, and not obtaining BOTH floor+ceiling from union of §§1-5 and applicable independently verified local sources. Our compact point checker reports lower and upper source strings separately, old threshold components, primitive candidate count and optionally new double-pole CANDIDATE. A point rejected by this finite listed union is a proof target for audit, not a proof of unresolved truth, and may still have an earlier archived local witness or other literature. We deliberately neither enumerate all points nor assert a complete union of every past narrow parameterized construction, and never count these remaining points as newly solved. The outstanding genuine task is to close the complement by general rank argument or exact finite certificate inside true gates. Outside c<2b CP0586 eventual proof stays non-effective in this note; no extension claimed.

Inputs and source locks: thresholds.tsv and details.tsv copied byte-exact from independently audited CP0787 at c324582d402e3fdeb1e1a1fc5bd0d7812fe7fc08 (AOP/Research/2026-12-29/Checkpoints/0787). Preserve original source files and checksums. Main old dispatch AOP-ThreeFactor-Min4To160-Scope-ProvenDispatch-AndActualResiduals.md immutable 4eea452d770d5cd52fc29847ee5d939fe6123307, blob 46cf0e724d6c3b7da3ab2a973a431b349241aa5b, and same HEAD AOP-ThreeFactor-Min7To160-FiniteDispatch-Thresholds-And-RemainingAffineOffsets-20261230.md. Wide signed long-third independent checkpoint0105 (9be49c3d8b67abdd13312263b151df1b52055cf6); early Hall exact gate as stated in the old dispatch. Square source names, blobs and independent acceptance records in CP0787 §2; same distinct strict upper paper bc1d81d8fc7d682cf829aa767a37f898dbeffad2 blob c417bef05942554261e183926dcbf85f7bf0e59d and even square upper blob 5a81d4f1c6a49d73b5668778cf39a07e58fdc14a. Lickteig primary https://people.tamu.edu/~jml/lickteig.pdf, Thm4.4 p110 and Prop4.2 p108, independently audited as prior-known family, not novel. 
No H3 changes and no Lean claim.
