# Actual alternate split avoids the infinite reverse-Koszul marked defect gate

Paper-level mathematical result, not Lean. Consumes prior immutable reverse-family strict upper PROOF SHA 9b67f4493e9887bf151b7627c8231b4c77fce5dd63d04d038ff8d48ce6bdd2ab (package 5cb4e632a36087327c5db334c9981310eff4722f167351b0f5dcf58861737343), CP0883 exact binary marked all-count formulas PROOF SHA 1e2cce34be76a0473a3f3c1537dd5f3e328c7527169106454a60dd15405c143a, and the true label-compatible split theorem in dispatcher README SHA ca2b86948e6b68e800fabc206173cb5b0880374673cddc235d111e0174d19138.

## Theorem: full actual rank via a different split in an infinite two-variable family
Take odd b=2m+1≥5, integers j≥1, l≥0 and j+l≤floor(m/2). Define w=b−2j, v=b−2l, s=3m+1−3j−3l. By the preceding reverse theorem the marked child
  T=(3,w,v;s;0,3j,3l)
has expected ambient rank but actual rank ≤3wv−1.

Consider instead the prescribed parent
  P=(3,w+1,v;s+2;0,3j−2,3l).
Its exact generic marked rank is full 3(w+1)v. The natural arithmetic-loss-zero split with widths w,1 and ordinary counts s,2 is obstructed by T, but a different common-label multislit achieves full ambient. This is a proved full-rank family, not a claim that the preceding defective child itself becomes nondefective.

### 1. The bad split is a genuine compatible actual defect obstruction
Split the second axis B of P into width w and width1. Put s ordinary labels and *all* 3l C-aux labels into the width-w side, and two ordinary labels plus no C-aux into width1. All 3j−2 original B-fibers are shared. Exactly the marked child T results on the w side, with B-fiber count (3j−2)+2=3j. The other child has, after collapse of B=1, matrix format (3,v), two ordinary tangent points and 3j−2+s=r'−2 independent pure padding points, where
  r'=s+3j=(3v−1)/2.
Its actual matrix tangent rank prior to padding is 2(3+v−2)=2v+2, and pure padding yields full 3v because 2v+2+r'−2≥3v for v≥3. The pure-padded points are actual separate labels; their B-own coordinates are irrelevant.

Both children have nominal expected ambient rank: T by its reverse theorem and width1 because its actual rank already fills. Thus arithmetic loss is zero. Nevertheless the actual generic rank **of this split specialization** is at most (3wv−1)+3v=3(w+1)v−1. It does not certify P. This is not an upper bound on P under arbitrary unsplit configurations; a rank increase may happen upon changing marks or choosing another split.

### 2. Alternative common pure split
Let n=(w+1)/2=m−j+1. Divide the second factor of dimension 2n into n width2 summands. We have
  s+2=3n−3l,
  3l≤2n,
since m≥2(j+l) gives 2n−3l≥2j+l+2>0. Therefore choose integers x_i∈{0,1,2}, i=1..n, with sum3l (e.g., use as many twos as possible, then at most one one, remaining zeros). For each block allocate exactly p_i=3−x_i ordinary labels and exactly x_i C-aux labels. The sums are precisely s+2 and 3l, so every label is placed once, with no new labels. All original B-auxiliary fibers are shared across every summand. Every other-block ordinary point contributes an actual radial core point to the B-fiber count. For each block the true sorted marked profile is
  (2,3,v; p_i; r'−p_i,0,x_i),
because B-fiber count=(3j−2)+(s+2−p_i)=r'−p_i. Since v=b−2l≥3, all counts including r'−p_i are nonnegative; for v=3, r'=4≥p_i.

### 3. Actual full binary ranks, including the singleton strip
For D=2,B=3,C=v, t=p_i, u=r'−p_i, aux_B=0, aux_C=x_i, the CP0883 variables are m_owner=t+aux_C=3, n_owner=t+aux_B=p_i. If x_i=0 or1 then p_i=3 or2; both owners are in range and neither singleton. The paired-strip formula yields
  rank=min(6v, p_i(3+v)+x_i v+2(r'−p_i))
      =min(6v,6v+2−x_i)=6v.
If x_i=2 then p_i=1, n_owner=1. Swap the core B,C in the singleton formula to B'=v,C'=3, m'=1,n'=3,t=1,u=r'−1. In CP0883 notation p=B'−1=v−1,q=C'−n'=0,F=0,A=q+t p=v−1,P=(n'−t)p=2(v−1),D0=2F+A+P=3(v−1). Here 2u=3v−3=D0 and u+F+P=(7/2)(v−1)≥D0. Thus exact rank=C'+n' B'+min(2u,D0,u+F+P)=3+3v+3(v−1)=6v. This uses the genuine singleton strip, not raw expected rank in a regime where it would be unsafe.

### 4. Same labels and actual conclusion
Every block's effective label marks arise from one configuration of the original labels: B-fibers and ordinary sister core points are shared, while only split-factor marks of assigned labels lie in particular width2 summands. For any given block the projection from this full shared parameter product onto all its own effective mark data is surjective. The full-rank open from each of the finitely many actual binary leaves thus pulls back to a nonempty open in the same irreducible product. Their intersection is nonempty. At that common configuration the tangent and auxiliary sums lie in disjoint width2 tensor summands, hence have full direct sum rank n*6v=3(w+1)v. The ambient upper matches; this proves P exactly full, independently of all other unknown marked profiles. If j=0,l>0 use the same assertion after swapping B,C and their auxiliary counts. No finite case enumeration or probabilistic rank test is involved.

## Second alternate split example: a subabundant exact parent
This example illustrates that merely trying another balanced cut is not enough; chosen actual child types must be verified. Parent (3,4,5;5;0,2,0) raw expected58. Its B3+1/ordinary4+1 split has true T=(3,3,5;4;0,3,0) rank44 (the earlier dispatcher exact reverse upper+lower), and collapsed matrix (3,5) with ordinary1 and pure padding6 (7+6=13). Both nominally on the sub/equibundant side, so arithmetic loss0 but actual split rank57.

Alternative third-axis width2+3, ordinary2+3, B-aux allocation1+1, with shared original C-aux zero, gives sorted children:
  (2,3,4;2;3,0,1), actual rank24 (CP0883 paired-strip, m_owner=3,n_owner=2);
  (3,3,4;3;0,2,1), required rank34.
For the latter split width4 into2+2, ordinary1+2, both B-aux assigned to first, original C-aux1 shared. The actual sorted children:
  (2,3,3;1;3,0,2), exact rank18 by the singleton-strip CP0883;
  (2,3,3;2;2,0,0), exact rank16 by paired-strip CP0883.
Consequently rank≥18+16=34 at a common configuration, equal its raw upper34. The parent rank≥24+34=58, equal raw expected58. Both parent examples are rigorous actual marked ranks via alternate splits, not numerical experiments, and neither implies all marked defects can be avoided.

This artifact supplies actual split trees and a closed symbolic region for use by the marked dispatcher. It does not modify the preceding dispatcher archive or its stored records.
