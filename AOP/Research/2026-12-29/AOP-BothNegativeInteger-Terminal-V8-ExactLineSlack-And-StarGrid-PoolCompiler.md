# Exact finite integer terminal threshold V8: actual star Grid D, D+2 pool, and true-floor base slack

30 December 2026. Arithmetic integration of independently accepted physical improvements:
 AOP-BothNegativeIntegerOffsets-Actual-MixedSourceCell-Stars-SmallerDGrid.md;
 AOP-ZeroLeadingExtremeIntegerOffsets-Actual-StarHoleReplacement-SmallerDGrid-AllT.md;
 AOP-ZeroLeadingIntegerOffsets-DPlusTwo-CornerPool-ComplementPair-WidthGate.md;
 AOP-ZeroLeadingExtremeIntegerOffsets-Exact-HoleFlow-And-D4-A7-Allocation.md (literal t2,A5,s'=2 D4 independently validated).
Executable AOP-ThreeFactor-Global-Explicit-Candidate-B-Compiler-V8-StarGrid-Pool-ExactLineSlack.js. No numerical global B_a accepted. Strict PAPER ceiling used explicitly as initial defect bound, not fresh Lean.

## 1. Exact outside-sign exclusion and valid line enumeration

Same notation a=t+A>=7,t,A>=2,P=a-2,r=tb-s=Ac-s', s,s'>0 fixed bounded offsets. At true fixed-integer-neighborhood floor both offsets <=C=aP+a+1 as previous proof. Exact
 At Delta=M r+a ss',  M=t s+A s'-AtP,
 At D_tan=a r+A s+t s'+AtP,
 Gupper=A s+t s'+AtP-a ss',
 At(D_tan-Delta)=(a-M)r+Gupper.
For M<0, ts+As'<AtP implies ss'<AtP²/4<=a²P²/16, r<=a ss'. Since r>=max(t,A)min(b,c)-C>=a min(b,c)/2-C, such true floor min(b,c)<=a²P²/8+2C/a. For M>a, true Delta<D_tan implies r<A s+t s'+AtP<=aC+a²P/4, min(b,c)<=2C+aP/2+2C/a. Both strictly below B_ex=C(C+aP)+1. Thus only M=0..a enumerated for widths beyond B_ex; compatible s-s' divisible gcd(t,A), exact square t=A,s=s' excluded. If M=a and Gupper<=0, r cannot be true floor (Delta>=D_tan for ALL widths), prune entire line. If M<a require starting r>=max(1,floor(-Gupper/(a-M))+1); then Delta>0 and D_tan-Delta>0 exactly (nonperfect true floor). If M=a and Gupper>0 it is true floor automatically.

## 2. Exact smaller grid and base gates

Orient by transposition if s<C0=A(t-1), so s>=C0 and deficient side s'<B0=t(A-1) if any; M>=0 guarantees at most one deficient. If nondeficient D=1 except inherited protected A2 extra spanning gate. In deficient strict M>0 choose minimum of old 1+ceil(e/t), e=A(B0-s'), and new 1+ceil(A/t). For zero-leading non-extreme s'>=A-1, choose min old and ceil(A/t)+2; retain D(t-2)>=a if A=2. For extreme s'<A-1 (A>=3), choose minimum of old exact D bounds and new
 max(ceil(A/t)+2, min(2+ceil(J/s'),ceil(A/t)+2h+2)), h=A-1-s',J=A h.
At t2,A5,s'=2 use validated literal D4 schedule if smaller. Each selected D consumes its own proven actual allocation, not a universal D claim. Set p=AD,q=tD. Zero-leading combined coefficient-map pool uses D+2 blocks, strict M>0 uses D. Hence starting inequalities b>=s[t² pool+1], c>=s'[A² pool+1] plus b,c>=a. Exact earlier generic opens and ordinary condition preserved.

For a valid line, NO need impose large B_ex on starting b0 and c0. Choose both >=Bbase=C+a+1, plus source widths and rmin above. Then strict balanced automatically: if c>=b, c/b=t/A+(s'-s)/(A b) <=(a-2)/2+C/(2b)<(a-1)/2; if b>c transpose. Since smaller width>=2, larger strictly below (a-1)(smaller-1). Equality b=c with t!=A would force |s-s'|>=b>C; remaining square t=A,s=s' already excluded. So actual base in exact strict PAPER upper domain and true floor by §1.

## 3. Exact defect and smaller sorted-width bound

Given compatible residue mod primitive increment, initial b0<base+p, c0=(t b0+s'-s)/A, where base=max(b_min,ceil((A c_min+s-s')/t),ceil((s+rmin)/t)). Thus b0<=bu=base+p, c0<=cu=ceil((t bu+s'-s)/A), r0<=ru=t bu-s. Since actual base nonperfect true floor, actual prior PAPER ceiling at r0+1 implies tangent defect at r0 at most D_tan-Delta: adding one tangent column block raises dimension by at most D_tan. Exact upper bound over residues
 E0=ceil(((a-M)ru+Gupper)/(At))
(nonnegative, because a-M>=0 and true floor). This tightens old full D_tan-1, not a new proof of old base independence. Defect decreases by at least1 every increment, original actual one-step theorem. After E0 increments actual smaller sorted width is <=min(bu+E0 p,cu+E0 q). Along every affine residue BOTH widths and hence their minimum strictly increase each step. Thus any compatible shape with smaller width >= min(bu+E0 p,cu+E0 q)+1 certainly comes at >=E0 increments beyond its first base. Earlier max of both widths/max increments unnecessary. Global max B_ex and these per-line bounds gives sufficient finite integer terminal cutoff; no full numeric output accepted.

The V8 executable implements this exact arithmetic, preserves V7 positive-integer and outer components, consumes compact V5 grouped Hall and half compiler version as separately pinned. Internal a7 arithmetic result shows substantial reduction in integer component; no rank computation or broad dimension scan. The square and (7,7,c),(7,8,c) independent mathematical classifications remain separately archived; no strict upper dependency upgrade or Lean.
