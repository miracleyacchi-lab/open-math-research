import ShortSeed10_10_17Cache
import PackedLabelsGrid
namespace RectangularH3.QuotientBinary
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
def Q10_10_17_xt1 : FastBinary.Tree := hex_tree% "2e6d8ff7a74:150c8c122f9b1:156d988ab642e:c541438850d3:190865def1851:2c7c5c418bf2:1ab8a982e6ef2:114656f7fba52:19ef21df95b2a:174aa176bf0e2"
def Q10_10_17_yt1 : FastBinary.Tree := hex_tree% "166f864a60f9d:df61865b9bb8:1683919b21be8:1b92a727a483d:8e3ac0dd3dc5:17ff82a69c583:1dbcada923e11:7a87748e5b9e:a08653841d81:16147535336ad"
theorem Q10_10_17_xlab : labelsCheck Q10_10_17.x Q10_10_17_xt1 10 49 = true := by kernel_bool_refl
theorem Q10_10_17_ylab : labelsCheck Q10_10_17.y Q10_10_17_yt1 10 49 = true := by kernel_bool_refl
#print axioms Q10_10_17_xlab
#print axioms Q10_10_17_ylab
end RectangularH3.QuotientBinary
