# Zero-leading integer offsets: sharpen starting defect via concavity and the shifted strict line

30 December 2026. Pure rank inequality plus independently accepted strict-leading multiple-spare descent. Does not claim multiple defect drop on zero-leading lines. Gives exact optional improvement of their conservative initial defect bound within existing width gates. No new tensor rank computation or numeric B_a.

## 1. Generic tangent rank is discretely concave

For a fixed actual format let T_j denote generic dimension of tangent span at j pure marks. Choose one sufficiently generic tuple of j+1 marks so every relevant subset has generic span rank (finite common opens). For its last mark, dimension gain against the span of first j marks is <= dimension gain against the span of first j-1 marks, by ordinary linear-subspace inclusion. Both gains are true generic differences T_(j+1)-T_j and T_j-T_(j-1). Therefore T_(j+1)-T_j <= T_j-T_(j-1). More generally averaged increments nonincreasing.

Let an actual critical floor rank r have expected conormal deficit Delta=N-rDtan with 0<Delta<Dtan, and assume inherited strict PAPER-level actual ceiling full rank T_(r+1)=N. Write e_r=rDtan-T_r, e_(r-1)=(r-1)Dtan-T_(r-1). Concavity at r gives
     Delta+e_r <= Dtan-e_r+e_(r-1),
 i.e.   2 e_r <= Dtan-Delta+e_(r-1).
Hence e_r <= floor[(Dtan-Delta+e_(r-1))/2]. Also e_r and e_(r-1) individually <=Dtan-Delta by full r+1 image and bound of Dtan per added true tangent. In particular computing/proving a smaller defect bound at r-1 improves the r starting defect. No presumption of r-1 independence.

## 2. Same physical widths, shifted genuinely strict line

On a zero-leading compatible line r=t b-s=A c-s', t,A>=2, M=t s+A s'-AtP=0, expected deficit Delta0=a s s'/(At)>0 is constant. The rank r-1 at the SAME widths is
      r'=t b-(s+1)=A c-(s'+1).
Its leading room M'=t(s+1)+A(s'+1)-AtP=a>0. Thus all accepted actual strict-leading recurrence and new simultaneous spare-column decrement apply on THIS shifted affine line (its rank need not be floor). Choose D' by any accepted original or smaller star strict schedule, orient/transposition as needed. Define p'=A D',q'=t D' in ORIGINAL width order after undoing any transpose. Let mu' be its accepted spare-target count (strict source AOP-StrictLeadingIntegerOffsets-SimultaneousSpareColumnDefectDescent.md). Since shift offsets increase by 1 each, b,c compatibility unchanged. 

Choose any conservative lower bound B' for starting original b on shifted line satisfying BOTH shifted actual width gates and prior original strict rectangular ceiling format, r-1>0 and Dtan>Delta0. These elementary linear conditions are jointly sufficient and persist along positive width shifts; no actual rank seed. In each compatible residue class modulo (p',q'), let b',c' be first compatible widths with b'>=B'. They have b'<B'+p', c'<=(t(B'+p')+s'-s)/A. At this start r is true floor (Delta0 in (0,Dtan)) and true ceiling r+1; hence shifted defect e_{r-1}<=Dtan(b',c')-Delta0 from §1's full ceiling. If target old zero-leading seed widths b0,c0 are compatible with b0>=B'+p', they have some such b',c' in their shifted residue class, and j=(b0-b')/p'>=0 integer. Thus actual shifted generic defect at b0,c0 obeys
      e_(r-1)(b0,c0) <= max(0, Dtan(b',c')-Delta0-j mu').
All increments actual strict theorem, valid even though shifted rank not floor.

## 3. Uniform threshold certificate without identifying each residue

Suppose original zero-leading seed b0>=B and b0<B+p (p=AD original grid step), c0=(t b0+s'-s)/A. Define conservative upper values U=B+p, V=ceil[(t U+s'-s)/A], U'=B'+p', V'=ceil[(t U'+s'-s)/A]. For B>=U', each actual shifted predecessor has b'<=U',c'<=V', j>=floor[(B-U')/p']>=0. Thus set
      Eprev=max(0, P+U'+V'-Delta0 -
                     floor[(B-U')/p'] mu'),
      Enew=floor((P+U+V-Delta0+Eprev)/2).
Eprev is a uniform true shifted defect bound, Enew true original starting defect bound by concavity §1. It may be replaced by min with original proven bound; if B<U', simply retain old bound. Every original zero-leading recurrence step still decreases at least ONE, so use this Enew at most in place of E0. The alternative choosing a later seed base B is permissible if exact all its original gates hold; compare sufficient resulting cutoff, not potential optimality. All arithmetic integer/rational, with floor safe since defects integers and inequalities exact. 

This is a rigorous conservative starting-defect sharpening consuming accepted actual strict multiple-spare rank and previously inherited strict PAPER ceiling; no assertion of zero-leading multiple physical decrement or numeric global cutoff.