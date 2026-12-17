import ThirdFiniteRoutes102
import SplitFin26
import SplitGridBridge26
import SplitLeaf26

namespace RectangularH3
open Split26 SplitRoute26

theorem third10_grid102 : GridSpan 10 10 21 54 :=
  grid_of_realized (route_sound small_realized route_10_10_21)

theorem third11_grid102 : GridSpan 11 16 28 93 :=
  grid_of_realized (route_sound small_realized route_11_16_28)

theorem third12sq_grid102 : GridSpan 12 12 25 77 :=
  grid_of_realized (route_sound small_realized route_12_12_25)

theorem third12rect_grid102 : GridSpan 12 14 27 89 :=
  grid_of_realized (route_sound small_realized route_12_14_27)

#print axioms third10_grid102
#print axioms third11_grid102
#print axioms third12sq_grid102
#print axioms third12rect_grid102
end RectangularH3
