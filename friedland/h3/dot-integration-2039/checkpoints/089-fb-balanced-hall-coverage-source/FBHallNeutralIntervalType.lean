import FBHallNeutralInterval
open RectangularH3.DotFBWeighted
example {I J:Type*} [Fintype I] [Fintype J] (e:I≃J) {m d j:ℕ} {u v:I→ℕ}
    (hit:balancedHallTest m d j u v) : balancedHallTest m d j (u ∘ e.symm) (v ∘ e.symm) := balancedHallTest_reindex e hit
example {I J:Type*} [Fintype I] [Fintype J] (e:I≃J) {a j E:ℕ} {o:I} {q p u v:I→ℕ}
    (hit:HallRows a j E o q p u v) : HallRows a j E (e o) (q ∘ e.symm) (p ∘ e.symm) (u ∘ e.symm) (v ∘ e.symm) := hallRows_reindex e hit
example (a d j x:ℕ) (ha:1≤a) (hd:2≤d) :
    neutralLo a d j≤x ↔ 1≤x ∧ 1+(j+1-x)*(d-1)≤a := neutralLo_iff a d j x ha hd
example {a b j E k Δ lo:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:HallRows a j E o q p u v) (o0:o.val=0)
    (hk:0<k) (hlo:1≤lo) (ha:q o≤a) (base:1+(j+1-lo)*(q o-1)≤a)
    (paylo:k*lo≤Δ) (payhi:Δ≤k*q o) :
    ∃ (o':Fin (b+k)) (Q P U V:Fin (b+k)→ℕ), o'.val=0 ∧ HallRows a j (E+Δ) o' Q P U V :=
    hallRows_neutral_interval hit o0 hk hlo ha base paylo payhi
#check @balancedHallTest_reindex
#check @hallRows_reindex
#check @neutralLo_iff
#check @hallRows_neutral_interval
#print axioms balancedHallTest_reindex
#print axioms hallRows_reindex
#print axioms neutralLo_iff
#print axioms hallRows_neutral_interval
