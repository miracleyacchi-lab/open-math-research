import BoxAStreamData131302
import BoxANumericBridge1302
namespace RectangularH3.Backwards107
theorem boxA13_hcheck1302 {b : Nat} (hb : 13≤b) (hB : b≤64) :
    boxAWidthCheck1225 13 b (boxAStreamCode131302 b)=true :=
  boxAWidth_of_num1302 (boxAStreamWidthAll13_sound1302 hb hB)
#print axioms boxA13_hcheck1302
end RectangularH3.Backwards107
