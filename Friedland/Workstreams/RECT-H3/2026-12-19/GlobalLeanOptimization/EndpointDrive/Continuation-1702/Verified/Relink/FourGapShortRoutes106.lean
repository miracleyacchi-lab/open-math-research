import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part2 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part3 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part4 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part3)
private theorem part5 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part4) (Route.bc part1))
private theorem part6 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part5)
private theorem part7 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part8 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part7 part1)
private theorem part9 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8))))
private theorem part10 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part6) (Route.bc part9))
private theorem part11 : Route 2 4 4 2 8 0 0 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 1 1 0 0 0 0 8 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10)))))
private theorem part12 : Route 4 4 4 4 0 0 6 :=
  (Route.split 4 4 2 2 2 2 0 0 0 0 6 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part11)))
private theorem part13 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part14 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part3 part13)
private theorem part15 : Route 1 2 2 1 2 0 0 :=
  (Route.split 1 2 1 1 1 0 1 1 0 0 0 (Route.bc (Route.ab part14)) (Route.bc part1))
private theorem part16 : Route 1 2 4 1 4 0 0 :=
  (Route.split 1 2 2 2 0 1 2 2 0 0 0 part2 part15)
private theorem part17 : Route 2 2 4 2 0 3 0 :=
  (Route.bc (Route.split 2 4 1 1 1 1 0 0 0 0 3 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16))))
private theorem part18 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part7) (Route.bc part7))
private theorem part19 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part20 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part18)) part19)
private theorem part21 : Route 2 3 4 1 3 4 0 :=
  (Route.bc (Route.split 2 4 1 2 1 0 0 3 0 0 4 (Route.bc (Route.ab part16)) (Route.bc part20)))
private theorem part22 : Route 2 4 5 3 3 0 2 :=
  (Route.split 2 4 2 3 2 1 0 3 0 0 2 (Route.bc part17) (Route.bc part21))
private theorem part23 : Route 4 4 5 6 0 0 4 :=
  (Route.bc (Route.split 4 5 2 2 3 3 0 0 2 2 0 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 4 4 9 10 0 0 0 :=
  (Route.split 4 4 4 5 4 6 0 0 0 0 0 part12 part23)
theorem four106_route_4_4_9 : Route 4 4 9 10 0 0 0 := part24
private theorem part25 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part8) (Route.bc part8)))
private theorem part26 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part27 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part26)
private theorem part28 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part13)
private theorem part29 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part28)
private theorem part30 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part27) (Route.bc (Route.ab part29))))
private theorem part31 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part32 : Route 1 3 4 0 4 3 0 :=
  (Route.split 1 3 2 2 0 0 1 3 2 1 0 (Route.bc part30) (Route.bc part31))
private theorem part33 : Route 1 4 5 0 6 0 3 :=
  (Route.split 1 4 2 3 0 0 2 4 0 0 3 (Route.bc part25) (Route.bc part32))
private theorem part34 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part5)
private theorem part35 : Route 2 2 3 2 0 1 0 :=
  (Route.bc (Route.split 2 3 1 1 1 1 0 0 0 0 1 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34))))
private theorem part36 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part34)) (Route.bc part19))
private theorem part37 : Route 2 3 5 3 3 0 0 :=
  (Route.split 2 3 2 3 2 1 0 3 0 0 0 (Route.bc part35) part36)
private theorem part38 : Route 3 4 5 6 0 0 0 :=
  (Route.bc (Route.split 3 5 2 2 3 3 0 0 0 0 0 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part37))))
private theorem part39 : Route 4 4 5 6 0 0 3 :=
  (Route.bc (Route.split 4 5 1 3 0 6 0 0 3 0 0 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part38))))
private theorem part40 : Route 4 5 5 6 0 0 6 :=
  (Route.bc (Route.split 4 5 1 4 0 6 0 0 3 3 0 (Route.bc (Route.ab part33)) (Route.bc part39)))
private theorem part41 : Route 4 5 10 12 0 0 0 :=
  (Route.split 4 5 5 5 6 6 0 0 0 0 0 part40 part40)
theorem four106_route_4_5_10 : Route 4 5 10 12 0 0 0 := part41
private theorem part42 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part43 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part2)))
private theorem part44 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part42 part43)
private theorem part45 : Route 2 2 4 2 1 1 0 :=
  (Route.split 2 2 2 2 1 1 1 0 0 1 0 (Route.ab part43) part43)
private theorem part46 : Route 2 4 4 3 2 0 1 :=
  (Route.bc (Route.split 2 4 2 2 1 2 1 1 1 0 0 (Route.bc part44) (Route.bc part45)))
private theorem part47 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20)))
private theorem part48 : Route 4 4 4 2 0 3 8 :=
  (Route.split 4 4 2 2 0 2 0 0 3 0 8 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part11)))
private theorem part49 : Route 4 4 6 5 0 9 0 :=
  (Route.split 4 4 2 4 3 2 0 0 1 8 0 (Route.bc (Route.ab part46)) (Route.bc part48))
private theorem part50 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part42)
private theorem part51 : Route 2 3 3 0 2 1 4 :=
  (Route.bc (Route.split 2 3 1 2 0 0 0 2 2 2 1 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part50))))
private theorem part52 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part34))))
private theorem part53 : Route 2 3 3 2 0 1 1 :=
  (Route.split 2 3 1 2 1 1 0 0 0 1 1 (Route.bc (Route.ab part34)) (Route.bc part52))
private theorem part54 : Route 3 3 4 2 2 5 0 :=
  (Route.split 3 3 2 2 0 2 1 1 4 1 0 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part53)))
private theorem part55 : Route 3 4 6 4 10 0 0 :=
  (Route.split 3 4 3 3 2 2 5 5 0 0 0 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part54)))
private theorem part56 : Route 4 6 7 9 0 0 5 :=
  (Route.split 4 6 3 4 4 5 0 0 0 0 5 (Route.bc (Route.ab part55)) (Route.bc part49))
private theorem part57 : Route 4 6 11 14 0 0 0 :=
  (Route.split 4 6 4 7 5 9 0 0 0 0 0 (Route.bc part49) part56)
theorem four106_route_4_6_11 : Route 4 6 11 14 0 0 0 := part57
private theorem part58 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part31)) (Route.bc part19))
private theorem part59 : Route 2 3 3 3 0 0 0 :=
  (Route.split 2 3 1 2 1 2 0 0 0 0 0 (Route.bc (Route.ab part34)) (Route.bc part35))
private theorem part60 : Route 3 3 4 3 1 3 0 :=
  (Route.split 3 3 2 2 0 3 1 0 3 0 0 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part59)))
private theorem part61 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part47)))))
private theorem part62 : Route 3 4 7 4 12 0 0 :=
  (Route.split 3 4 3 4 3 1 3 9 0 0 0 (Route.bc (Route.ab part60)) part61)
private theorem part63 : Route 4 6 7 8 0 8 0 :=
  (Route.bc (Route.split 4 7 3 3 4 4 0 0 0 0 8 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part62))))
private theorem part64 : Route 4 7 12 16 0 0 0 :=
  (Route.split 4 7 6 6 8 8 0 0 0 0 0 (Route.bc part63) (Route.bc part63))
theorem four106_route_4_7_12 : Route 4 7 12 16 0 0 0 := part64
private theorem part65 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part43))
private theorem part66 : Route 2 2 6 2 1 3 0 :=
  (Route.split 2 2 3 3 1 1 0 1 2 1 0 part52 part65)
private theorem part67 : Route 2 2 6 1 2 3 1 :=
  (Route.split 2 2 3 3 0 1 1 1 2 1 1 part50 part65)
private theorem part68 : Route 2 4 6 3 6 0 1 :=
  (Route.bc (Route.split 2 6 2 2 2 1 3 3 0 1 0 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part67))))
private theorem part69 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part13)))
private theorem part70 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part69)))
private theorem part71 : Route 1 2 4 0 5 2 0 :=
  (Route.split 1 2 2 2 0 0 3 2 1 1 0 (Route.bc part70) (Route.bc part2))
private theorem part72 : Route 2 3 4 0 5 5 0 :=
  (Route.bc (Route.split 2 4 1 2 0 0 2 3 0 0 5 (Route.bc (Route.ab part71)) (Route.bc part20)))
private theorem part73 : Route 2 4 6 1 8 0 4 :=
  (Route.split 2 4 3 3 0 1 5 3 0 0 4 (Route.bc part72) (Route.bc part21))
private theorem part74 : Route 4 4 6 4 0 5 5 :=
  (Route.bc (Route.split 4 6 2 2 3 1 0 0 1 4 5 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part73))))
private theorem part75 : Route 2 3 4 2 2 2 0 :=
  (Route.split 2 3 2 2 1 1 1 1 1 1 0 (Route.bc part65) (Route.bc part65))
private theorem part76 : Route 3 4 4 3 6 0 1 :=
  (Route.split 3 4 2 2 2 1 2 4 0 0 1 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part21)))
private theorem part77 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part42) (Route.bc (Route.ab part43)))
private theorem part78 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part77)))
private theorem part79 : Route 4 4 4 2 0 4 7 :=
  (Route.split 4 4 2 2 1 1 0 0 2 2 7 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part78)))
private theorem part80 : Route 4 4 7 5 0 5 4 :=
  (Route.split 4 4 3 4 3 2 0 0 1 4 4 (Route.bc (Route.ab part76)) part79)
private theorem part81 : Route 4 4 13 9 0 10 0 :=
  (Route.split 4 4 6 7 4 5 0 0 5 5 0 part74 part80)
private theorem part82 : Route 2 4 6 2 6 0 3 :=
  (Route.split 2 4 3 3 1 1 3 3 0 0 3 (Route.bc part21) (Route.bc part21))
private theorem part83 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 1 (Route.bc part69) (Route.bc part14))
private theorem part84 : Route 1 2 3 1 2 0 1 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 1 (Route.bc part69) part83)
private theorem part85 : Route 2 2 3 1 0 2 2 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 1 2 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part84))))
private theorem part86 : Route 2 2 2 1 0 1 2 :=
  (Route.bc (Route.split 2 2 1 1 1 0 0 0 1 1 1 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part2))))
private theorem part87 : Route 2 2 2 0 1 1 3 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 3 (Route.bc (Route.ab part70)) (Route.bc (Route.ab (Route.bc part70))))
private theorem part88 : Route 2 2 4 1 1 2 2 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 2 part86 part87)
private theorem part89 : Route 2 2 7 2 1 4 1 :=
  (Route.split 2 2 3 4 1 1 0 1 2 2 1 part85 part88)
private theorem part90 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part50 part44)
private theorem part91 : Route 2 4 7 3 8 0 2 :=
  (Route.bc (Route.split 2 7 2 2 2 1 4 4 1 1 0 (Route.bc (Route.ab part89)) (Route.bc (Route.ab part90))))
private theorem part92 : Route 2 4 13 5 14 0 0 :=
  (Route.split 2 4 6 7 2 3 6 8 0 0 0 part82 part91)
private theorem part93 : Route 4 4 13 10 0 9 0 :=
  (Route.bc (Route.split 4 13 2 2 5 5 0 0 0 0 9 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part92))))
private theorem part94 : Route 4 8 13 19 0 0 0 :=
  (Route.bc (Route.split 4 13 4 4 9 10 0 0 0 0 0 (Route.bc part81) (Route.bc part93)))
theorem four106_route_4_8_13 : Route 4 8 13 19 0 0 0 := part94
private theorem part95 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31))))
private theorem part96 : Route 2 3 4 1 0 4 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 2 2 (Route.bc part95) (Route.bc part85))
private theorem part97 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part98 : Route 2 2 4 1 0 4 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 2 1 part97 (Route.bc part86))
private theorem part99 : Route 2 4 4 1 3 1 4 :=
  (Route.split 2 4 2 2 0 1 3 0 0 1 4 (Route.bc part20) (Route.bc part98))
private theorem part100 : Route 2 4 7 2 3 3 3 :=
  (Route.split 2 4 3 4 1 1 0 3 2 1 3 (Route.bc part96) part99)
private theorem part101 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part97 part42)
private theorem part102 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part52 part101)
private theorem part103 : Route 2 2 7 2 1 4 0 :=
  (Route.split 2 2 3 4 1 1 0 1 2 2 0 part52 part44)
private theorem part104 : Route 2 4 7 3 2 3 1 :=
  (Route.bc (Route.split 2 7 2 2 1 2 1 1 1 0 3 (Route.bc part102) (Route.bc part103)))
private theorem part105 : Route 4 4 7 5 0 6 4 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 2 3 3 3 3 1 0 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part104)))))
private theorem part106 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part31)) (Route.bc part52))
private theorem part107 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part108 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part107) (Route.bc part107)))
private theorem part109 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part28))
private theorem part110 : Route 1 2 3 0 2 1 1 :=
  (Route.split 1 2 1 2 0 0 1 1 0 1 1 (Route.bc part1) part109)
private theorem part111 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 1 0 1 2 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part110)))))
private theorem part112 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 1 0 0 2 1 1 2 (Route.bc part52) (Route.bc part111))
private theorem part113 : Route 2 3 7 2 2 4 1 :=
  (Route.split 2 3 3 4 1 1 0 2 2 2 1 part106 part112)
private theorem part114 : Route 2 5 7 3 3 3 2 :=
  (Route.bc (Route.split 2 7 2 3 1 2 1 2 1 1 3 (Route.bc part102) (Route.bc part113)))
private theorem part115 : Route 2 3 3 1 0 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 1 0 0 1 2 2 (Route.bc (Route.ab part31)) (Route.bc part85)))
private theorem part116 : Route 2 3 5 2 0 5 1 :=
  (Route.split 2 3 2 3 1 1 0 0 2 3 1 (Route.bc part85) (Route.bc part115))
private theorem part117 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18))))
private theorem part118 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part117) part19)
private theorem part119 : Route 1 2 2 0 2 0 2 :=
  (Route.bc (Route.split 1 2 1 1 0 0 1 1 1 1 0 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part28))))
private theorem part120 : Route 2 2 2 1 0 1 3 :=
  (Route.bc (Route.split 2 2 1 1 0 1 0 0 2 1 1 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part83))))
private theorem part121 : Route 2 2 3 1 0 4 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 3 1 (Route.bc (Route.ab part2)) (Route.bc part120))
private theorem part122 : Route 2 2 5 1 0 6 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 4 1 part97 part121)
private theorem part123 : Route 2 4 5 1 3 6 1 :=
  (Route.bc (Route.split 2 5 2 2 0 1 3 0 0 1 6 (Route.bc part118) (Route.bc part122)))
private theorem part124 : Route 2 5 7 3 3 2 4 :=
  (Route.split 2 5 3 4 2 1 0 3 1 1 4 (Route.bc part116) (Route.bc part123))
private theorem part125 : Route 4 5 7 6 0 5 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 3 3 3 2 2 4 0 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part124)))))
private theorem part126 : Route 4 7 9 11 0 10 0 :=
  (Route.split 4 7 4 5 5 6 0 0 4 6 0 (Route.bc part105) (Route.bc part125))
private theorem part127 : Route 3 4 5 3 9 0 1 :=
  (Route.split 3 4 2 3 1 2 4 5 0 0 1 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part54)))
private theorem part128 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part107))))
private theorem part129 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part70)
private theorem part130 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part129))))
private theorem part131 : Route 2 3 4 1 6 2 0 :=
  (Route.split 2 3 2 2 0 1 4 2 1 1 0 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part52)))
private theorem part132 : Route 2 4 5 1 11 0 2 :=
  (Route.split 2 4 2 3 0 1 5 6 0 0 2 (Route.bc (Route.ab part20)) (Route.bc part131))
private theorem part133 : Route 4 4 5 2 0 10 4 :=
  (Route.bc (Route.split 4 5 2 2 1 1 0 0 2 2 10 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part132))))
private theorem part134 : Route 4 5 7 5 0 5 7 :=
  (Route.split 4 5 3 4 3 2 0 0 1 4 7 (Route.bc (Route.ab part127)) (Route.bc part133))
private theorem part135 : Route 4 7 9 10 0 11 0 :=
  (Route.split 4 7 4 5 5 5 0 0 4 7 0 (Route.bc part80) (Route.bc part134))
private theorem part136 : Route 4 9 14 21 0 0 0 :=
  (Route.split 4 9 7 7 11 10 0 0 0 0 0 (Route.bc part126) (Route.bc part135))
theorem four106_route_4_9_14 : Route 4 9 14 21 0 0 0 := part136
private theorem part137 : Route 2 2 4 1 2 4 0 :=
  (Route.split 2 2 2 2 1 0 1 1 2 2 0 (Route.bc (Route.ab part86)) (Route.bc part42))
private theorem part138 : Route 2 4 5 2 10 0 1 :=
  (Route.split 2 4 2 3 1 1 4 6 0 0 1 (Route.bc (Route.ab part137)) (Route.bc part131))
private theorem part139 : Route 4 4 5 3 0 9 3 :=
  (Route.bc (Route.split 4 5 2 2 1 2 0 0 2 1 9 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part138))))
private theorem part140 : Route 4 5 8 6 0 6 6 :=
  (Route.split 4 5 4 4 3 3 0 0 3 3 6 (Route.bc part139) (Route.bc part139))
private theorem part141 : Route 4 5 15 12 0 11 0 :=
  (Route.split 4 5 7 8 6 6 0 0 5 6 0 part125 part140)
private theorem part142 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part52)))
private theorem part143 : Route 2 3 3 0 1 2 4 :=
  (Route.split 2 3 1 2 0 0 0 1 1 1 4 (Route.bc (Route.ab part129)) (Route.bc part130))
private theorem part144 : Route 3 3 4 1 4 6 0 :=
  (Route.split 3 3 2 2 1 0 2 2 2 4 0 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part143)))
private theorem part145 : Route 3 4 5 2 9 0 3 :=
  (Route.split 3 4 2 3 1 1 3 6 0 0 3 (Route.bc (Route.ab part142)) (Route.bc (Route.ab part144)))
private theorem part146 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part20) (Route.bc part20))
private theorem part147 : Route 2 2 4 2 0 2 0 :=
  (Route.split 2 2 2 2 1 1 0 0 1 1 0 part43 part43)
private theorem part148 : Route 2 3 4 3 0 1 0 :=
  (Route.bc (Route.split 2 4 1 2 1 2 0 0 0 0 1 (Route.bc (Route.ab part6)) (Route.bc part147)))
private theorem part149 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part95) (Route.bc part19))
private theorem part150 : Route 3 4 4 3 3 0 3 :=
  (Route.bc (Route.split 3 4 2 2 3 0 1 2 0 3 0 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part149))))
private theorem part151 : Route 4 4 5 3 0 8 3 :=
  (Route.split 4 4 2 3 0 3 0 0 5 3 3 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part150)))
private theorem part152 : Route 4 5 7 5 0 6 6 :=
  (Route.split 4 5 3 4 2 3 0 0 3 3 6 (Route.bc (Route.ab part145)) (Route.bc part151))
private theorem part153 : Route 4 5 8 6 0 6 5 :=
  (Route.split 4 5 4 4 3 3 0 0 3 3 5 (Route.bc part151) (Route.bc part151))
private theorem part154 : Route 4 5 15 11 0 12 0 :=
  (Route.split 4 5 7 8 5 6 0 0 6 6 0 part152 part153)
private theorem part155 : Route 4 10 15 23 0 0 0 :=
  (Route.bc (Route.split 4 15 5 5 12 11 0 0 0 0 0 (Route.bc part141) (Route.bc part154)))
theorem four106_route_4_10_15 : Route 4 10 15 23 0 0 0 := part155
private theorem part156 : Route 2 4 6 2 11 0 1 :=
  (Route.split 2 4 2 4 1 1 3 8 0 0 1 (Route.bc (Route.ab part77)) part78)
private theorem part157 : Route 2 4 11 3 22 0 0 :=
  (Route.split 2 4 5 6 1 2 11 11 0 0 0 part132 part156)
private theorem part158 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part31)
private theorem part159 : Route 1 1 6 0 2 4 0 :=
  (Route.split 1 1 3 3 0 0 1 1 2 2 0 part107 part107)
private theorem part160 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part13 (Route.ab part14))
private theorem part161 : Route 1 1 6 1 1 2 0 :=
  (Route.split 1 1 3 3 1 0 1 0 1 1 0 part160 part29)
private theorem part162 : Route 1 2 6 1 6 1 0 :=
  (Route.bc (Route.split 1 6 1 1 0 1 4 2 0 0 1 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part161))))
private theorem part163 : Route 1 2 11 1 11 1 0 :=
  (Route.split 1 2 5 6 0 1 5 6 0 1 0 part158 part162)
private theorem part164 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part13 part28)
private theorem part165 : Route 1 1 6 1 1 3 0 :=
  (Route.split 1 1 3 3 1 0 1 0 1 2 0 part160 part164)
private theorem part166 : Route 1 2 6 1 7 1 0 :=
  (Route.bc (Route.split 1 6 1 1 0 1 4 3 0 0 1 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part165))))
private theorem part167 : Route 1 2 11 1 12 1 0 :=
  (Route.split 1 2 5 6 0 1 5 7 0 1 0 part158 part166)
private theorem part168 : Route 1 4 11 2 23 0 0 :=
  (Route.bc (Route.split 1 11 2 2 1 1 11 12 0 0 0 (Route.bc part163) (Route.bc part167)))
private theorem part169 : Route 2 4 11 4 21 0 0 :=
  (Route.ab (Route.bc (Route.split 4 11 1 1 2 2 0 0 0 0 21 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part168)))))
private theorem part170 : Route 4 4 11 7 0 18 0 :=
  (Route.bc (Route.split 4 11 2 2 3 4 0 0 0 0 18 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part169))))
private theorem part171 : Route 4 4 11 6 0 19 0 :=
  (Route.bc (Route.split 4 11 2 2 3 3 0 0 0 0 19 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part157))))
private theorem part172 : Route 4 8 11 13 0 12 0 :=
  (Route.bc (Route.split 4 11 4 4 7 6 0 0 0 0 12 (Route.bc part170) (Route.bc part171)))
private theorem part173 : Route 4 8 11 12 0 13 0 :=
  (Route.bc (Route.split 4 11 4 4 6 6 0 0 0 0 13 (Route.bc part171) (Route.bc part171)))
private theorem part174 : Route 4 11 16 25 0 0 0 :=
  (Route.split 4 11 8 8 13 12 0 0 0 0 0 (Route.bc part172) (Route.bc part173))
theorem four106_route_4_11_16 : Route 4 11 16 25 0 0 0 := part174
private theorem part175 : Route 3 4 5 2 6 0 5 :=
  (Route.split 3 4 2 3 1 1 2 4 0 0 5 (Route.bc (Route.ab part131)) (Route.bc part144))
private theorem part176 : Route 3 4 8 3 10 0 4 :=
  (Route.split 3 4 3 5 1 2 4 6 0 0 4 (Route.bc part144) part175)
private theorem part177 : Route 3 4 4 2 4 0 5 :=
  (Route.split 3 4 2 2 1 1 2 2 0 0 5 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part131)))
private theorem part178 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part14)
private theorem part179 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part178) (Route.bc part107)))
private theorem part180 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 1 1 1 0 1 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part179)))))
private theorem part181 : Route 2 3 4 1 1 3 2 :=
  (Route.split 2 3 2 2 0 1 0 1 2 1 2 (Route.bc part95) (Route.bc part180))
private theorem part182 : Route 2 2 3 1 0 3 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 2 1 (Route.bc (Route.ab part2)) (Route.bc part86))
private theorem part183 : Route 2 3 4 1 1 2 3 :=
  (Route.split 2 3 2 2 1 0 0 1 1 1 3 (Route.bc part182) (Route.bc part130))
private theorem part184 : Route 3 4 4 2 5 0 5 :=
  (Route.bc (Route.split 3 4 2 2 1 1 3 2 2 3 0 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part183))))
private theorem part185 : Route 3 4 8 4 9 0 3 :=
  (Route.split 3 4 4 4 2 2 4 5 0 0 3 part177 part184)
private theorem part186 : Route 4 6 8 7 0 6 7 :=
  (Route.bc (Route.split 4 8 3 3 3 4 0 0 4 3 6 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part185))))
private theorem part187 : Route 3 4 4 1 8 0 4 :=
  (Route.split 3 4 2 2 0 1 5 3 0 0 4 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part142)))
private theorem part188 : Route 3 4 6 2 11 0 3 :=
  (Route.split 3 4 2 4 1 1 3 8 0 0 3 (Route.bc (Route.ab part142)) part187)
private theorem part189 : Route 4 5 6 4 0 9 4 :=
  (Route.bc (Route.split 4 6 2 3 2 2 0 0 1 3 9 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part188))))
private theorem part190 : Route 4 6 8 6 0 7 7 :=
  (Route.split 4 6 3 5 2 4 0 0 3 4 7 (Route.bc (Route.ab part188)) (Route.bc part189))
private theorem part191 : Route 4 8 12 13 0 14 0 :=
  (Route.split 4 8 6 6 7 6 0 0 7 7 0 (Route.bc part186) (Route.bc part190))
private theorem part192 : Route 2 4 6 1 13 0 2 :=
  (Route.split 2 4 2 4 0 1 5 8 0 0 2 (Route.bc (Route.ab part20)) part78)
private theorem part193 : Route 2 4 12 3 24 0 0 :=
  (Route.split 2 4 6 6 1 2 13 11 0 0 0 part192 part156)
private theorem part194 : Route 4 4 12 6 0 21 0 :=
  (Route.bc (Route.split 4 12 2 2 3 3 0 0 0 0 21 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part193))))
private theorem part195 : Route 4 5 6 4 0 10 4 :=
  (Route.split 4 5 3 3 2 2 0 0 5 5 4 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part175)))
private theorem part196 : Route 4 5 12 8 0 19 0 :=
  (Route.split 4 5 6 6 4 4 0 0 10 9 0 part195 part189)
private theorem part197 : Route 4 9 12 14 0 13 0 :=
  (Route.bc (Route.split 4 12 4 5 6 8 0 0 0 0 13 (Route.bc part194) (Route.bc part196)))
private theorem part198 : Route 4 12 17 27 0 0 0 :=
  (Route.split 4 12 8 9 13 14 0 0 0 0 0 (Route.bc part191) (Route.bc part197))
theorem four106_route_4_12_17 : Route 4 12 17 27 0 0 0 := part198
private theorem part199 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part2) (Route.bc part2))
private theorem part200 : Route 1 2 4 1 2 1 0 :=
  (Route.split 1 2 2 2 1 0 1 1 0 1 0 part5 part109)
private theorem part201 : Route 1 4 4 1 6 0 1 :=
  (Route.split 1 4 2 2 0 1 4 2 0 0 1 (Route.bc part199) (Route.bc part200))
private theorem part202 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part97 part43)
private theorem part203 : Route 2 4 4 1 6 0 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 3 3 1 2 0 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part101))))
private theorem part204 : Route 3 4 4 2 5 0 4 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 1 0 0 1 3 5 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part203)))))
private theorem part205 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part95) (Route.bc part52))
private theorem part206 : Route 2 2 3 0 0 4 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part129))))
private theorem part207 : Route 2 3 4 0 1 3 4 :=
  (Route.split 2 3 2 2 0 0 0 1 2 1 4 (Route.bc part206) (Route.bc part130))
private theorem part208 : Route 3 4 4 1 6 0 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 3 3 2 4 0 (Route.bc (Route.ab part205)) (Route.bc (Route.ab part207))))
private theorem part209 : Route 4 4 6 3 0 10 4 :=
  (Route.split 4 4 3 3 2 1 0 0 4 6 4 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part208)))
private theorem part210 : Route 4 6 9 7 0 8 6 :=
  (Route.split 4 6 4 5 3 4 0 0 4 4 6 (Route.bc part209) (Route.bc part189))
private theorem part211 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part13 (Route.ab part13))
private theorem part212 : Route 1 2 2 1 2 0 1 :=
  (Route.bc (Route.split 1 2 1 1 1 0 1 1 0 1 0 (Route.bc (Route.ab part14)) (Route.bc part211)))
private theorem part213 : Route 1 2 2 0 1 0 2 :=
  (Route.split 1 2 1 1 0 0 1 0 0 0 2 (Route.bc part69) (Route.bc part7))
private theorem part214 : Route 1 2 4 1 3 0 1 :=
  (Route.split 1 2 2 2 1 0 2 1 0 0 1 part212 part213)
private theorem part215 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part216 : Route 2 2 4 1 0 3 2 :=
  (Route.bc (Route.split 2 4 1 1 1 0 0 0 1 1 3 (Route.bc (Route.ab part214)) (Route.bc (Route.ab part215))))
private theorem part217 : Route 2 4 4 1 6 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 1 3 3 2 2 0 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part216))))
private theorem part218 : Route 4 4 4 2 0 5 7 :=
  (Route.bc (Route.split 4 4 2 2 1 1 0 0 4 3 5 (Route.bc (Route.ab part217)) (Route.bc (Route.ab part203))))
private theorem part219 : Route 4 4 7 4 0 12 3 :=
  (Route.split 4 4 3 4 2 2 0 0 5 7 3 (Route.bc (Route.ab part184)) (Route.bc part218))
private theorem part220 : Route 4 4 5 2 0 6 7 :=
  (Route.split 4 4 2 3 1 1 0 0 2 4 7 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part187)))
private theorem part221 : Route 4 5 7 4 0 12 4 :=
  (Route.split 4 5 3 4 2 2 0 0 5 7 4 (Route.bc (Route.ab part175)) (Route.bc part220))
private theorem part222 : Route 4 7 9 8 0 7 8 :=
  (Route.split 4 7 4 5 4 4 0 0 3 4 8 (Route.bc part219) (Route.bc part221))
private theorem part223 : Route 4 9 13 15 0 14 0 :=
  (Route.split 4 9 6 7 7 8 0 0 6 8 0 (Route.bc part210) (Route.bc part222))
private theorem part224 : Route 4 4 6 4 0 9 2 :=
  (Route.bc (Route.split 4 6 2 2 2 2 0 0 1 1 9 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part156))))
private theorem part225 : Route 4 6 9 8 0 6 5 :=
  (Route.split 4 6 4 5 4 4 0 0 2 4 5 (Route.bc part224) (Route.bc part189))
private theorem part226 : Route 4 4 7 3 0 13 3 :=
  (Route.split 4 4 2 5 0 3 0 0 5 8 3 (Route.bc (Route.ab part146)) part151)
private theorem part227 : Route 2 4 5 0 8 0 5 :=
  (Route.split 2 4 2 3 0 0 3 5 0 0 5 (Route.bc part20) (Route.bc part72))
private theorem part228 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part95)))
private theorem part229 : Route 3 4 5 3 5 0 3 :=
  (Route.split 3 4 2 3 0 3 4 1 0 0 3 (Route.bc (Route.ab part228)) (Route.bc part60))
private theorem part230 : Route 4 5 5 3 0 5 8 :=
  (Route.bc (Route.split 4 5 2 3 0 3 0 0 5 3 5 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part229))))
private theorem part231 : Route 4 5 7 3 0 13 5 :=
  (Route.split 4 5 2 5 0 3 0 0 5 8 5 (Route.bc (Route.ab part227)) (Route.bc part230))
private theorem part232 : Route 4 7 9 6 0 8 10 :=
  (Route.split 4 7 4 5 3 3 0 0 3 5 10 (Route.bc part226) (Route.bc part231))
private theorem part233 : Route 4 9 13 14 0 15 0 :=
  (Route.split 4 9 6 7 8 6 0 0 5 10 0 (Route.bc part225) (Route.bc part232))
private theorem part234 : Route 4 13 18 29 0 0 0 :=
  (Route.split 4 13 9 9 15 14 0 0 0 0 0 (Route.bc part223) (Route.bc part233))
theorem four106_route_4_13_18 : Route 4 13 18 29 0 0 0 := part234
private theorem part235 : Route 4 4 7 3 0 13 4 :=
  (Route.split 4 4 3 4 1 2 0 0 6 7 4 (Route.bc (Route.ab part208)) (Route.bc part218))
private theorem part236 : Route 4 7 9 7 0 8 9 :=
  (Route.split 4 7 4 5 3 4 0 0 4 4 9 (Route.bc part235) (Route.bc part221))
private theorem part237 : Route 4 4 4 2 0 5 6 :=
  (Route.bc (Route.split 4 4 2 2 1 1 0 0 3 3 5 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part203))))
private theorem part238 : Route 4 4 7 3 0 12 4 :=
  (Route.split 4 4 3 4 1 2 0 0 6 6 4 (Route.bc (Route.ab part208)) (Route.bc part237))
private theorem part239 : Route 4 5 7 5 0 10 3 :=
  (Route.split 4 5 3 4 3 2 0 0 3 7 3 (Route.bc (Route.ab part229)) (Route.bc part220))
private theorem part240 : Route 4 7 9 8 0 7 7 :=
  (Route.split 4 7 4 5 3 5 0 0 4 3 7 (Route.bc part238) (Route.bc part239))
private theorem part241 : Route 4 9 14 15 0 16 0 :=
  (Route.split 4 9 7 7 7 8 0 0 9 7 0 (Route.bc part236) (Route.bc part240))
private theorem part242 : Route 4 5 14 8 0 23 0 :=
  (Route.split 4 5 7 7 5 3 0 0 10 13 0 part239 part231)
private theorem part243 : Route 4 10 14 16 0 15 0 :=
  (Route.bc (Route.split 4 14 5 5 8 8 0 0 0 0 15 (Route.bc part242) (Route.bc part242)))
private theorem part244 : Route 4 14 19 31 0 0 0 :=
  (Route.split 4 14 9 10 15 16 0 0 0 0 0 (Route.bc part241) (Route.bc part243))
theorem four106_route_4_14_19 : Route 4 14 19 31 0 0 0 := part244
private theorem part245 : Route 2 2 4 0 4 5 0 :=
  (Route.bc (Route.split 2 4 1 1 0 0 2 2 0 0 5 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part71))))
private theorem part246 : Route 2 4 4 0 7 0 5 :=
  (Route.split 2 4 2 2 0 0 3 4 0 0 5 (Route.bc part20) (Route.bc part245))
private theorem part247 : Route 4 4 4 1 0 6 8 :=
  (Route.bc (Route.split 4 4 2 2 1 0 0 0 3 5 6 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part246))))
private theorem part248 : Route 4 4 8 3 0 15 4 :=
  (Route.split 4 4 4 4 2 1 0 0 7 8 4 (Route.bc part218) (Route.bc part247))
private theorem part249 : Route 4 5 8 4 0 14 4 :=
  (Route.split 4 5 4 4 2 2 0 0 7 7 4 (Route.bc part220) (Route.bc part220))
private theorem part250 : Route 4 8 9 7 0 8 11 :=
  (Route.split 4 8 4 5 3 4 0 0 4 4 11 (Route.bc part248) (Route.bc part249))
private theorem part251 : Route 4 9 15 15 0 18 0 :=
  (Route.split 4 9 7 8 8 7 0 0 7 11 0 (Route.bc part240) (Route.bc part250))
private theorem part252 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part7)
private theorem part253 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part252) (Route.bc part252)))
private theorem part254 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part252) (Route.bc part253))
private theorem part255 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part254)) (Route.bc (Route.ab (Route.bc part254))))))
private theorem part256 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part255)))
private theorem part257 : Route 3 4 6 3 7 0 3 :=
  (Route.split 3 4 3 3 0 3 6 1 0 0 3 (Route.bc part256) (Route.bc part60))
private theorem part258 : Route 4 4 6 2 0 8 7 :=
  (Route.split 4 4 3 3 1 1 0 0 4 4 7 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part187)))
private theorem part259 : Route 4 6 7 5 0 10 5 :=
  (Route.split 4 6 3 4 3 2 0 0 3 7 5 (Route.bc (Route.ab part257)) (Route.bc part258))
private theorem part260 : Route 4 7 11 10 0 8 5 :=
  (Route.split 4 7 5 6 5 5 0 0 3 5 5 (Route.bc part239) (Route.bc part259))
private theorem part261 : Route 4 4 11 4 0 14 5 :=
  (Route.split 4 4 5 6 2 2 0 0 6 8 5 part220 part258)
private theorem part262 : Route 4 8 11 8 0 10 10 :=
  (Route.bc (Route.split 4 11 4 4 4 4 0 0 5 5 10 (Route.bc part261) (Route.bc part261)))
private theorem part263 : Route 4 11 15 18 0 15 0 :=
  (Route.split 4 11 7 8 10 8 0 0 5 10 0 (Route.bc part260) (Route.bc part262))
private theorem part264 : Route 4 15 20 33 0 0 0 :=
  (Route.split 4 15 9 11 15 18 0 0 0 0 0 (Route.bc part251) (Route.bc part263))
theorem four106_route_4_15_20 : Route 4 15 20 33 0 0 0 := part264
private theorem part265 : Route 4 4 9 3 0 12 6 :=
  (Route.split 4 4 4 5 1 2 0 0 6 6 6 part247 part220)
private theorem part266 : Route 4 8 9 6 0 9 12 :=
  (Route.bc (Route.split 4 9 4 4 3 3 0 0 6 6 9 (Route.bc part265) (Route.bc part265)))
private theorem part267 : Route 3 4 4 2 6 0 3 :=
  (Route.split 3 4 2 2 1 1 3 3 0 0 3 (Route.bc (Route.ab part142)) (Route.bc (Route.ab part142)))
private theorem part268 : Route 3 4 8 3 14 0 2 :=
  (Route.split 3 4 4 4 2 1 6 8 0 0 2 part267 part187)
private theorem part269 : Route 4 6 8 6 0 11 4 :=
  (Route.bc (Route.split 4 8 3 3 3 3 0 0 2 2 11 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part268))))
private theorem part270 : Route 4 8 9 9 0 6 8 :=
  (Route.split 4 8 3 6 3 6 0 0 2 4 8 (Route.bc (Route.ab part268)) (Route.bc part269))
private theorem part271 : Route 4 9 16 15 0 20 0 :=
  (Route.split 4 9 8 8 6 9 0 0 12 8 0 (Route.bc part266) (Route.bc part270))
private theorem part272 : Route 3 4 8 2 16 0 3 :=
  (Route.split 3 4 4 4 1 1 8 8 0 0 3 part187 part187)
private theorem part273 : Route 3 4 16 5 30 0 0 :=
  (Route.split 3 4 8 8 2 3 16 14 0 0 0 part272 part268)
private theorem part274 : Route 4 6 16 10 0 25 0 :=
  (Route.bc (Route.split 4 16 3 3 5 5 0 0 0 0 25 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part273))))
private theorem part275 : Route 4 12 16 20 0 15 0 :=
  (Route.bc (Route.split 4 16 6 6 10 10 0 0 0 0 15 (Route.bc part274) (Route.bc part274)))
private theorem part276 : Route 4 16 21 35 0 0 0 :=
  (Route.split 4 16 9 12 15 20 0 0 0 0 0 (Route.bc part271) (Route.bc part275))
theorem four106_route_4_16_21 : Route 4 16 21 35 0 0 0 := part276

end RectangularH3.SplitRoute26
