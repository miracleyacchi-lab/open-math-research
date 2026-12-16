import NineSplitRoute25

namespace RectangularH3.Wide29.Pencil35
open SplitRoute25

private theorem base0 : Route 1 1 1 0 0 0 1 := Route.arm
private theorem base1 : Route 1 1 1 1 0 0 0 := Route.owner
private theorem base2 : Route 1 1 2 1 0 0 0 := Route.split 1 1 1 1 0 1 0 0 0 0 0 base0 base1
private theorem base3 : Route 1 2 1 1 0 0 0 := Route.bc base2
private theorem base4 : Route 1 1 1 0 0 1 0 := Route.bc base0
private theorem base5 : Route 1 1 1 0 1 0 0 := Route.ab base4
private theorem base6 : Route 1 1 2 0 1 1 0 := Route.split 1 1 1 1 0 0 0 1 1 0 0 base4 base5
private theorem base7 : Route 1 2 1 0 1 0 1 := Route.bc base6
private theorem base8 : Route 1 2 2 1 1 0 0 := Route.split 1 2 1 1 1 0 0 1 0 0 0 base3 base7
private theorem base9 : Route 2 1 2 1 0 1 0 := Route.ab base8
private theorem base10 : Route 2 2 1 1 0 0 1 := Route.bc base9
private theorem base11 : Route 1 2 2 0 2 0 1 := Route.split 1 2 1 1 0 0 1 1 0 0 1 base7 base7
private theorem base12 : Route 2 1 2 0 0 2 1 := Route.ab base11
private theorem base13 : Route 2 2 1 0 0 1 2 := Route.bc base12
private theorem base14 : Route 2 2 2 1 0 1 1 := Route.split 2 2 1 1 1 0 0 0 0 1 1 base10 base13
private theorem base15 : Route 2 2 2 1 1 0 1 := Route.ab base14
private theorem base16 : Route 2 2 4 2 1 1 0 := Route.split 2 2 2 2 1 1 1 0 0 1 0 base15 base14
private theorem base17 : Route 2 4 2 2 1 0 1 := Route.bc base16
theorem headSeed : Route 2 4 2 2 1 0 1 := base17
#print axioms headSeed
private theorem base18 : Route 2 2 2 1 1 1 0 := Route.bc base15
private theorem base19 : Route 2 2 1 0 1 0 2 := Route.ab base13
private theorem base20 : Route 2 2 2 0 1 1 2 := Route.split 2 2 1 1 0 0 0 1 1 0 2 base13 base19
private theorem base21 : Route 2 2 2 0 1 2 1 := Route.bc base20
private theorem base22 : Route 2 2 4 1 2 3 0 := Route.split 2 2 2 2 1 0 1 1 1 2 0 base18 base21
private theorem base23 : Route 2 2 4 1 3 2 0 := Route.ab base22
private theorem base24 : Route 2 4 2 1 3 0 2 := Route.bc base23
private theorem base25 : Route 2 4 4 3 4 0 0 := Route.split 2 4 2 2 2 1 1 3 0 0 0 base17 base24
private theorem base26 : Route 4 2 4 3 0 4 0 := Route.ab base25
theorem baseSeed : Route 4 2 4 3 0 4 0 := base26
#print axioms baseSeed
end RectangularH3.Wide29.Pencil35
