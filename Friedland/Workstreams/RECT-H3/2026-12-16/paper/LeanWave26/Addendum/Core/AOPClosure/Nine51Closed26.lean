import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import NineSplitRoute26

namespace RectangularH3.Split26

/-- The complete geometric realization of the exact 408-node split route. -/
theorem grid_9_51_52 : GridSpan 9 51 52 217 :=
  grid_of_realized (route_sound small_realized SplitRoute25.route_9_51_52)

/-- The same semantic foundation also checks the smaller 182-node route,
without importing the large original thin certificate. -/
theorem grid_9_25_29_route : GridSpan 9 25 29 107 :=
  grid_of_realized (route_sound small_realized SplitRoute26.route_9_25_29)

#print axioms grid_9_51_52
#print axioms grid_9_25_29_route
end RectangularH3.Split26
