import FBAutoHallRows
open scoped BigOperators
open RectangularH3.DotFBWeighted
example {I:Type*} [Fintype I] [DecidableEq I] (a j E:ℕ) (o:I) (q p:I→ℕ)
    (hm:1≤a-(j+1)) (hd:2≤q o) (pos:∀i,0<q i) (top:∀i,q i≤q o)
    (po:p o=0) (total:(∑i,q i)=E+j+1) (count:j*j≤∑i,p i)
    (pbound:∀i,i≠o→p i≤j)
    (rowRoom:∀i,i≠o→p i+1+(q o-1)*(j+1)≤a+(q o-1)*q i)
    (rowFit:∀i,i≠o→p i+scoreV a (q o) j o q p i≤q i ∧
      q o*scoreV a (q o) j o q p i≤scoreWeight a (q o) j (q i) (p i))
    (hall:balancedHallTest (a-(j+1)) (q o) j (scoreU a (q o) j o q p) (scoreV a (q o) j o q p)) :
    HallRows a j E o q p (scoreU a (q o) j o q p) (scoreV a (q o) j o q p) :=
    hallRows_of_score_bounds a j E o q p hm hd pos top po total count pbound rowRoom rowFit hall
example {I:Type*} [Fintype I] (m d j:ℕ) (u v:I→ℕ) :
    finiteBalancedHallTest m d j u v ↔ balancedHallTest m d j u v := finiteBalancedHallTest_iff m d j u v
example (a n E j:ℕ) (hit:autoHallRowsTest a n E j) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := autoHallRowsTest_sound a n E j hit
example (a n E j:ℕ) (hit:autoHallRowsCheck a n E j=true) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := autoHallRowsCheck_sound a n E j hit
#check @hallRows_of_score_bounds
#check @finiteBalancedHallTest_iff
#check @autoHallRowsTest_sound
#check @autoHallRowsCheck_sound
#print axioms hallRows_of_score_bounds
#print axioms finiteBalancedHallTest_iff
#print axioms autoHallRowsTest_sound
#print axioms autoHallRowsCheck_sound
