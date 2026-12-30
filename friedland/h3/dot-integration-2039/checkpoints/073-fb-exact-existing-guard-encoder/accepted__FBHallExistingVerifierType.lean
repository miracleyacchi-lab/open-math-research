import FBHallExistingVerifier
open Finset RectangularH3.DotFBWeighted
open scoped BigOperators
example (n:ℕ) (f:ℕ→ℕ) : RectangularH3.Upper.Move.V24Integer.sum f n=∑ i:Fin n,f i.val := original_sum n f
example (n:ℕ) (f:ℕ→Bool) :
    (univ.filter fun i:Fin n=>f i.val=true).card=RectangularH3.Upper.Move.V24Integer.count n f := original_count n f
example {a b E j:ℕ} {o:Fin b} {q p:Fin b→ℕ}
    {U V:Fin b→Finset (Fin (a-(j+1)))} {Q P:ℕ→ℕ} {C D:ℕ→ℕ→Bool}
    (o0:o.val=0) (first:RectangularH3.Upper.Move.V24Integer.firstPlan a b j o q p U V)
    (positive:∀i,0<q i) (total:(∑i,q i)=E+j+1)
    (qread:∀i:Fin b,Q i.val=q i) (pread:∀i:Fin b,P i.val=p i)
    (Uread:∀(i:Fin b)(t:Fin (a-(j+1))),C i.val t.val=true↔t∈U i)
    (Vread:∀(i:Fin b)(t:Fin (a-(j+1))),D i.val t.val=true↔t∈V i) :
    RectangularH3.Upper.Move.V24Integer.verifies a b E j Q P C D=true :=
    verifies_of_decoded_firstPlan o0 first positive total qread pread Uread Vread
example {a b E j:ℕ} {o:Fin b} {q p:Fin b→ℕ}
    {U V:Fin b→Finset (Fin (a-(j+1)))}
    (hm:0<a-(j+1)) (o0:o.val=0) (first:RectangularH3.Upper.Move.V24Integer.firstPlan a b j o q p U V)
    (positive:∀i,0<q i) (total:(∑i,q i)=E+j+1)
    (qbyte:∀i,q i<256) (pbyte:∀i,p i<256) :
    ∃ Q P C D:ℕ, RectangularH3.Upper.Move.V24Integer.verifies a b E j
      (RectangularH3.AppendixV.Table.byte Q) (RectangularH3.AppendixV.Table.byte P)
      (RectangularH3.AppendixV.Table.flag (a-(j+1)) C) (RectangularH3.AppendixV.Table.flag (a-(j+1)) D)=true :=
    codes_of_firstPlan hm o0 first positive total qbyte pbyte
example {a b E j:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:HallRows a j E o q p u v) (o0:o.val=0) (qd:q o<256) (jd:j<256) :
    ∃ Q P C D:ℕ, RectangularH3.Upper.Move.V24Integer.verifies a b E j
      (RectangularH3.AppendixV.Table.byte Q) (RectangularH3.AppendixV.Table.byte P)
      (RectangularH3.AppendixV.Table.flag (a-(j+1)) C) (RectangularH3.AppendixV.Table.flag (a-(j+1)) D)=true := hallRows_verifies hit o0 qd jd
#check @verifies_of_decoded_firstPlan
#check @codes_of_firstPlan
#check @hallRows_verifies
#print axioms original_sum
#print axioms original_count
#print axioms verifies_of_decoded_firstPlan
#print axioms codes_of_firstPlan
#print axioms hallRows_verifies
