import ShortSeed10_12_18Cache
import PackedLabelsGrid
namespace RectangularH3.QuotientBinary
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
def Q10_12_18_xt1 : FastBinary.Tree := hex_tree% "b74e77842de990:67c18f7e858c2f:19cc721ba53ba75:17820a94a78b9f8:1f91397a435d5dc:11a15bb073558a3:19310567db4836d:1217b694e601b54:1a96876845e4d3d:197784bc09aaa0b"
def Q10_12_18_yt1 : FastBinary.Tree := hex_tree% "82aa7275521901:ccb1bc9455472f:6bae10003384:1594dc80fd62d1:5f03437bc273d6:284e3c7d04d771:1737281aac8f6ca:f9b30fdec9dde8:15d5e25133a00a0:1f90ebf1ddb6120:1594378fa58dd7f:9161e0b220b07"
theorem Q10_12_18_xlab : labelsCheck Q10_12_18.x Q10_12_18_xt1 10 57 = true := by kernel_bool_refl
theorem Q10_12_18_ylab : labelsCheck Q10_12_18.y Q10_12_18_yt1 12 57 = true := by kernel_bool_refl
#print axioms Q10_12_18_xlab
#print axioms Q10_12_18_ylab
end RectangularH3.QuotientBinary
