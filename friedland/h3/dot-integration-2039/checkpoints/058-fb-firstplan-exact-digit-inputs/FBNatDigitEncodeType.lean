import FBNatDigitEncode
open Finset RectangularH3.DotFBWeighted
example (B x tail:ℕ) (hB:0<B) (hx:x<B) : (x+B*tail)/B=tail := digit_head_div B x tail hB hx
example (B n:ℕ) (f:ℕ→ℕ) (hB:0<B) (bounds:∀i,i<n→f i<B) (i:ℕ) (hi:i<n) :
    (digitEncode B n f / B^i)%B=f i := digit_decode B n f hB bounds i hi
example (n:ℕ) (f:Fin n→ℕ) (bound:∀i,f i<256) (i:Fin n) :
    (encodeBytes n f / 2^(8*i.val))%256=f i := decode_bytes n f bound i
example (b m:ℕ) (hm:0<m) (i:Fin b) (t:Fin m) :
    m*i.val+t.val<b*m ∧ (m*i.val+t.val)/m=i.val ∧ (m*i.val+t.val)%m=t.val := flat_index b m hm i t
example (b m:ℕ) (U:Fin b→Finset (Fin m)) (hm:0<m) (i:Fin b) (t:Fin m) :
    (encodeBits b m U / 2^(m*i.val+t.val))%2=(if t∈U i then 1 else 0) := decode_bits b m U hm i t
#check @digit_head_div
#check @digit_decode
#check @decode_bytes
#check @flat_index
#check @decode_bits
#print axioms digit_head_div
#print axioms digit_decode
#print axioms decode_bytes
#print axioms flat_index
#print axioms decode_bits
