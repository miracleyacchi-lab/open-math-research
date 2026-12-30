import FBBalancedRowCounts
open scoped BigOperators
open RectangularH3.DotFBWeighted
example (n S:ℕ) (hn:0<n) : (∑i,balancedSpread n S i)=S := balancedSpread_sum n S hn
example (n S cap:ℕ) (hn:0<n) (hS:S≤n*cap) (i:Fin n) : balancedSpread n S i≤cap := balancedSpread_le n S cap hn hS i
example (n S:ℕ) (hn:0<n) (hS:n≤S) (i:Fin n) : 0<balancedSpread n S i := balancedSpread_pos n S hn hS i
example (n S lo:ℕ) (hn:0<n) (hS:n*lo≤S) (i:Fin n) : lo≤balancedSpread n S i := balancedSpread_ge n S lo hn hS i
example (n S head:ℕ) (hn:0<n) : (∑i,balancedRest n S head i)=head+S := balancedRest_sum n S head hn
example (T b k:ℕ) (hb:0<b) (h:T≤b*k) : rowCeil T b≤k := rowCeil_le_from_mul T b k hb h
example (n T:ℕ) (hn:0<n) (hT:n+1≤T) :
    balancedHeightRows n T 0=rowCeil T (n+1) ∧ (∑i,balancedHeightRows n T i)=T ∧
    ∀i,0<balancedHeightRows n T i ∧ balancedHeightRows n T i≤balancedHeightRows n T 0 := balancedHeightRows_spec n T hn hT
example (n j:ℕ) (hn:0<n) (hj:j≤n) :
    balancedPaymentRows n j 0=0 ∧ (∑i,balancedPaymentRows n j i)=j*j ∧ ∀i,balancedPaymentRows n j i≤j := balancedPaymentRows_spec n j hn hj
#check @balancedSpread_sum
#check @balancedSpread_le
#check @balancedSpread_pos
#check @balancedSpread_ge
#check @balancedRest_sum
#check @rowCeil_le_from_mul
#check @balancedHeightRows_spec
#check @balancedPaymentRows_spec
#print axioms balancedSpread_sum
#print axioms balancedSpread_le
#print axioms balancedSpread_pos
#print axioms balancedSpread_ge
#print axioms balancedRest_sum
#print axioms rowCeil_le_from_mul
#print axioms balancedHeightRows_spec
#print axioms balancedPaymentRows_spec
