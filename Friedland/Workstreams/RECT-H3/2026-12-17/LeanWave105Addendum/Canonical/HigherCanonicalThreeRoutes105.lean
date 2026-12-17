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
private theorem part3 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part4 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part3) (Route.bc part3))
private theorem part5 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part6 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part7 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6))))
private theorem part8 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part9 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part8)
private theorem part10 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part9) (Route.bc part1))
private theorem part11 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part2)))
private theorem part12 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part11))
private theorem part13 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part7)) (Route.bc part12))
private theorem part14 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part13))))
private theorem part15 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part16 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 0 1 0 0 1 0 0 part15 part8)
private theorem part17 : Route 1 2 2 1 2 0 0 :=
  (Route.split 1 2 1 1 1 0 1 1 0 0 0 (Route.bc (Route.ab part16)) (Route.bc part1))
private theorem part18 : Route 1 2 4 1 4 0 0 :=
  (Route.split 1 2 2 2 0 1 2 2 0 0 0 part2 part17)
private theorem part19 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part20 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part19) (Route.bc part19))
private theorem part21 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part22 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part20)) part21)
private theorem part23 : Route 2 3 4 1 3 4 0 :=
  (Route.bc (Route.split 2 4 1 2 1 0 0 3 0 0 4 (Route.bc (Route.ab part18)) (Route.bc part22)))
private theorem part24 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part25 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part24)
private theorem part26 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25)))
private theorem part27 : Route 3 4 4 1 8 1 3 :=
  (Route.split 3 4 2 2 1 0 4 4 0 1 3 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part26)))
private theorem part28 : Route 3 4 7 2 13 2 2 :=
  (Route.split 3 4 3 4 1 1 5 8 1 1 2 (Route.bc (Route.ab part14)) part27)
private theorem part29 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part15)
private theorem part30 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part29)
private theorem part31 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part30) (Route.bc (Route.ab part5))))
private theorem part32 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part31)) (Route.bc part25)))
private theorem part33 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part16)
private theorem part34 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part33) (Route.bc part5)))
private theorem part35 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part5) (Route.bc part34))
private theorem part36 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part3)) (Route.bc part21))
private theorem part37 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 1 0 0 1 1 3 2 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part36))))
private theorem part38 : Route 3 3 5 1 4 7 1 :=
  (Route.split 3 3 2 3 0 1 2 2 3 4 1 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part37)))
private theorem part39 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part25) (Route.bc part25))
private theorem part40 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part5) (Route.bc part5)))
private theorem part41 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part5) (Route.bc part40))
private theorem part42 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 0 0 2 1 2 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part35)))))
private theorem part43 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 0 1 1 0 3 3 2 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part42)))
private theorem part44 : Route 3 4 5 1 10 4 1 :=
  (Route.split 3 4 2 3 0 1 4 6 2 2 1 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part43)))
private theorem part45 : Route 3 5 7 2 17 2 3 :=
  (Route.split 3 5 3 4 1 1 7 10 1 1 3 (Route.bc (Route.ab part38)) (Route.bc part44))
private theorem part46 : Route 3 7 9 4 30 5 0 :=
  (Route.split 3 7 4 5 2 2 13 17 2 3 0 (Route.bc part28) (Route.bc part45))
private theorem part47 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part19 part1)
private theorem part48 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part47) (Route.bc part47)))
private theorem part49 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part47) (Route.bc part48)))
private theorem part50 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part25) (Route.bc part12))
private theorem part51 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part50)))))
private theorem part52 : Route 3 3 9 2 6 13 0 :=
  (Route.split 3 3 4 5 1 1 2 4 6 7 0 part51 part38)
private theorem part53 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part31)))))
private theorem part54 : Route 2 3 4 1 3 3 1 :=
  (Route.split 2 3 2 2 0 1 1 2 2 1 1 (Route.bc part25) (Route.bc (Route.ab part53)))
private theorem part55 : Route 3 4 4 1 7 2 3 :=
  (Route.split 3 4 2 2 0 1 4 3 1 1 3 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part54)))
private theorem part56 : Route 3 4 5 2 9 2 1 :=
  (Route.split 3 4 2 3 1 1 3 6 1 1 1 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part51)))
private theorem part57 : Route 3 4 9 3 16 5 0 :=
  (Route.split 3 4 4 5 1 2 7 9 3 2 0 (Route.bc part55) part56)
private theorem part58 : Route 3 7 9 5 29 3 0 :=
  (Route.bc (Route.split 3 9 3 4 2 3 13 16 0 0 3 (Route.bc (Route.ab part52)) (Route.bc part57)))
private theorem part59 : Route 6 7 9 9 25 8 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 4 5 5 3 0 0 25 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part58)))))
private theorem part60 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part19)
private theorem part61 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part60) (Route.bc part60)))
private theorem part62 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part60) (Route.bc part61))
private theorem part63 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part62)) (Route.bc (Route.ab (Route.bc part62))))))
private theorem part64 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63)))
private theorem part65 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part5)) (Route.bc part6))
private theorem part66 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part3) (Route.bc part65))
private theorem part67 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part66)))))
private theorem part68 : Route 3 3 5 0 6 9 0 :=
  (Route.bc (Route.split 3 5 1 2 0 0 2 4 0 0 9 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part67))))
private theorem part69 : Route 3 3 9 0 12 15 0 :=
  (Route.split 3 3 4 5 0 0 6 6 6 9 0 part64 part68)
private theorem part70 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41)))))
private theorem part71 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part36)))
private theorem part72 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part0 part9)
private theorem part73 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part5)) (Route.bc part72)))
private theorem part74 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part5)) (Route.bc part73))
private theorem part75 : Route 2 3 3 2 3 0 0 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 1 0 0 0 0 3 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part74)))))
private theorem part76 : Route 3 3 3 3 0 0 2 :=
  (Route.split 3 3 1 2 1 2 0 0 0 0 2 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part75)))
private theorem part77 : Route 3 3 5 3 1 5 0 :=
  (Route.split 3 3 2 3 0 3 1 0 3 2 0 (Route.bc (Route.ab part36)) (Route.bc part76))
private theorem part78 : Route 3 3 9 3 2 12 0 :=
  (Route.split 3 3 4 5 0 3 1 1 7 5 0 part71 part77)
private theorem part79 : Route 3 6 9 3 14 12 0 :=
  (Route.bc (Route.split 3 9 3 3 0 3 12 2 0 0 12 (Route.bc part69) (Route.bc part78)))
private theorem part80 : Route 2 4 6 1 4 3 3 :=
  (Route.split 2 4 3 3 0 1 2 2 2 1 3 (Route.bc part39) (Route.bc part50))
private theorem part81 : Route 4 4 6 2 3 6 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 3 3 3 3 3 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part80)))))
private theorem part82 : Route 4 5 6 3 6 2 8 :=
  (Route.split 4 5 3 3 1 2 4 2 1 1 8 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part56)))
private theorem part83 : Route 4 6 9 5 12 14 0 :=
  (Route.split 4 6 4 5 2 3 6 6 6 8 0 (Route.bc (Route.ab part81)) (Route.bc part82))
private theorem part84 : Route 6 7 9 8 26 9 0 :=
  (Route.bc (Route.split 6 9 3 4 3 5 12 14 0 0 9 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part83))))
private theorem part85 : Route 7 9 12 17 17 0 17 :=
  (Route.split 7 9 6 6 9 8 8 9 0 0 17 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part84)))
private theorem part86 : Route 9 12 14 34 0 34 0 :=
  (Route.split 9 12 7 7 17 17 0 0 17 17 0 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part85)))
private theorem part87 : Route 9 14 24 68 0 0 0 :=
  (Route.split 9 14 12 12 34 34 0 0 0 0 0 (Route.bc part86) (Route.bc part86))
theorem route_9_14_24 : Route 9 14 24 68 0 0 0 := part87
private theorem part88 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part25 part25)
private theorem part89 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part73))))
private theorem part90 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 1 0 0 1 2 2 1 part89 part25)
private theorem part91 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 4 2 1 1 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part90))))
private theorem part92 : Route 4 4 6 2 2 7 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 1 1 3 3 7 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part91))))
private theorem part93 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part5)
private theorem part94 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part93))))
private theorem part95 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part94) (Route.bc part94)))
private theorem part96 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part11 part25)
private theorem part97 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part19 part5)
private theorem part98 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part97))))
private theorem part99 : Route 2 2 5 0 2 8 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 1 1 0 0 8 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part98))))
private theorem part100 : Route 2 4 5 1 11 1 1 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 8 1 0 1 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part99))))
private theorem part101 : Route 3 4 5 1 11 3 1 :=
  (Route.ab (Route.bc (Route.split 4 5 1 2 0 1 2 1 0 1 11 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part100)))))
private theorem part102 : Route 4 5 6 2 6 2 10 :=
  (Route.split 4 5 3 3 1 1 3 3 1 1 10 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part101)))
private theorem part103 : Route 4 6 9 4 13 16 0 :=
  (Route.split 4 6 4 5 2 2 7 6 6 10 0 (Route.bc (Route.ab part92)) (Route.bc part102))
private theorem part104 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part105 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part104 part24)
private theorem part106 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part89 part105)
private theorem part107 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part25 part105)
private theorem part108 : Route 2 4 7 1 10 1 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 5 5 1 2 1 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part107))))
private theorem part109 : Route 4 4 7 2 2 9 6 :=
  (Route.bc (Route.split 4 7 2 2 1 1 1 1 3 3 9 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part108))))
private theorem part110 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part24 part24)
private theorem part111 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part89) (Route.bc part21))
private theorem part112 : Route 2 4 5 1 5 4 1 :=
  (Route.split 2 4 2 3 0 1 2 3 2 2 1 (Route.bc part110) (Route.bc part111))
private theorem part113 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20))))
private theorem part114 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part113) part21)
private theorem part115 : Route 2 4 5 0 6 7 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 3 3 0 0 7 (Route.bc part114) (Route.bc part114)))
private theorem part116 : Route 4 4 5 1 5 11 1 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 0 4 7 1 0 5 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part115)))))
private theorem part117 : Route 4 5 7 2 8 2 10 :=
  (Route.split 4 5 3 4 1 1 3 5 1 1 10 (Route.bc (Route.ab part101)) (Route.bc part116))
private theorem part118 : Route 4 7 9 4 17 16 0 :=
  (Route.split 4 7 4 5 2 2 9 8 6 10 0 (Route.bc (Route.ab part109)) (Route.bc part117))
private theorem part119 : Route 4 9 13 8 30 0 12 :=
  (Route.split 4 9 6 7 4 4 13 17 0 0 12 (Route.bc part103) (Route.bc part118))
private theorem part120 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part24 part11)
private theorem part121 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc part120) (Route.bc part105)))
private theorem part122 : Route 2 4 7 1 4 4 3 :=
  (Route.split 2 4 3 4 0 1 2 2 2 2 3 (Route.bc part39) part121)
private theorem part123 : Route 4 4 7 2 3 8 6 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 4 4 3 3 3 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part122)))))
private theorem part124 : Route 2 3 4 0 4 0 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 0 4 (Route.bc part7) (Route.bc part7))
private theorem part125 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part124))))
private theorem part126 : Route 3 4 7 2 3 4 5 :=
  (Route.split 3 4 3 4 1 1 2 1 1 3 5 (Route.bc part51) part125)
private theorem part127 : Route 4 5 7 3 8 2 8 :=
  (Route.bc (Route.split 4 7 2 3 1 2 4 4 3 5 2 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part126))))
private theorem part128 : Route 4 7 9 5 16 14 0 :=
  (Route.split 4 7 4 5 2 3 8 8 6 8 0 (Route.bc (Route.ab part123)) (Route.bc part127))
private theorem part129 : Route 4 9 13 10 28 0 9 :=
  (Route.split 4 9 6 7 5 5 12 16 0 0 9 (Route.bc part83) (Route.bc part128))
private theorem part130 : Route 8 9 13 18 20 0 21 :=
  (Route.ab (Route.bc (Route.split 9 13 4 4 8 10 0 0 12 9 20 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part129)))))
private theorem part131 : Route 8 9 13 20 18 0 18 :=
  (Route.ab (Route.bc (Route.split 9 13 4 4 10 10 0 0 9 9 18 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part129)))))
private theorem part132 : Route 9 13 16 38 0 39 0 :=
  (Route.split 9 13 8 8 18 20 0 0 21 18 0 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part131)))
private theorem part133 : Route 4 4 6 2 2 6 7 :=
  (Route.split 4 4 3 3 1 1 1 1 3 3 7 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part27)))
private theorem part134 : Route 4 6 8 4 5 13 4 :=
  (Route.split 4 6 4 4 2 2 2 3 7 6 4 (Route.bc part133) (Route.bc part81))
private theorem part135 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part73)) (Route.bc part21))
private theorem part136 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part25)) (Route.bc part135))
private theorem part137 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part3) (Route.bc part41))
private theorem part138 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part137)))))
private theorem part139 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part138))))
private theorem part140 : Route 4 5 6 3 7 1 8 :=
  (Route.split 4 5 3 3 1 2 5 2 0 1 8 (Route.bc (Route.ab part139)) (Route.bc (Route.ab part56)))
private theorem part141 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part31)) (Route.bc part12)))
private theorem part142 : Route 3 3 4 1 2 5 2 :=
  (Route.split 3 3 2 2 1 0 1 1 2 3 2 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part36)))
private theorem part143 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part36)))
private theorem part144 : Route 3 4 6 1 4 5 5 :=
  (Route.split 3 4 3 3 1 0 2 2 2 3 5 (Route.bc part142) (Route.bc part143))
private theorem part145 : Route 4 5 6 2 8 3 8 :=
  (Route.bc (Route.split 4 6 2 3 1 1 3 5 3 5 3 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part144))))
private theorem part146 : Route 5 6 8 5 4 16 5 :=
  (Route.split 5 6 4 4 3 2 1 3 8 8 5 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part145)))
private theorem part147 : Route 6 8 9 9 29 9 0 :=
  (Route.split 6 8 4 5 4 5 13 16 4 5 0 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part146)))
private theorem part148 : Route 7 8 9 10 28 11 0 :=
  (Route.bc (Route.split 7 9 4 4 5 5 14 14 0 0 11 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part128))))
private theorem part149 : Route 8 9 13 19 20 0 19 :=
  (Route.split 8 9 6 7 9 10 9 11 0 0 19 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part148)))
private theorem part150 : Route 1 2 3 1 1 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 1 0 1 1 0 0 (Route.bc part30) (Route.bc (Route.ab part33))))
private theorem part151 : Route 2 2 3 1 1 1 2 :=
  (Route.bc (Route.split 2 3 1 1 0 1 1 0 1 1 1 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part150))))
private theorem part152 : Route 2 3 4 1 2 4 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 2 1 (Route.bc part25) (Route.bc part151))
private theorem part153 : Route 3 4 5 2 9 3 1 :=
  (Route.split 3 4 2 3 1 1 4 5 1 2 1 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part142)))
private theorem part154 : Route 4 5 6 3 7 2 8 :=
  (Route.split 4 5 3 3 2 1 3 4 1 1 8 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part44)))
private theorem part155 : Route 4 6 9 5 13 14 0 :=
  (Route.split 4 6 4 5 2 3 6 7 6 8 0 (Route.bc (Route.ab part81)) (Route.bc part154))
private theorem part156 : Route 4 9 13 10 29 0 9 :=
  (Route.split 4 9 6 7 5 5 13 16 0 0 9 (Route.bc part155) (Route.bc part128))
private theorem part157 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part25)) (Route.bc part36))
private theorem part158 : Route 2 3 9 1 8 9 0 :=
  (Route.split 2 3 4 5 1 0 3 5 4 5 0 part23 part157)
private theorem part159 : Route 2 6 9 2 16 8 0 :=
  (Route.bc (Route.split 2 9 3 3 1 1 8 8 0 0 8 (Route.bc part158) (Route.bc part158)))
private theorem part160 : Route 2 2 7 0 3 4 2 :=
  (Route.split 2 2 3 4 0 0 1 2 2 2 2 part25 part110)
private theorem part161 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part25 part120)
private theorem part162 : Route 2 4 7 1 8 2 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 4 4 2 1 2 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part161))))
private theorem part163 : Route 1 2 3 0 2 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 1 1 0 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30))))
private theorem part164 : Route 2 2 3 0 1 2 3 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 1 2 1 2 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part31))))
private theorem part165 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part29))
private theorem part166 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part165 part2)
private theorem part167 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part15)))
private theorem part168 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 1 (Route.bc part167) (Route.bc part16))
private theorem part169 : Route 1 2 2 0 1 0 2 :=
  (Route.split 1 2 1 1 0 0 1 0 0 0 2 (Route.bc part167) (Route.bc part19))
private theorem part170 : Route 1 2 4 1 2 0 1 :=
  (Route.split 1 2 2 2 1 0 1 1 0 0 1 part168 part169)
private theorem part171 : Route 2 2 4 1 1 2 2 :=
  (Route.bc (Route.split 2 4 1 1 0 1 1 0 1 1 2 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part170))))
private theorem part172 : Route 2 2 7 1 2 4 2 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 2 part164 part171)
private theorem part173 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part36 part111)
private theorem part174 : Route 2 5 7 2 10 1 4 :=
  (Route.bc (Route.split 2 7 2 3 1 1 4 6 2 2 1 (Route.bc (Route.ab part172)) (Route.bc part173)))
private theorem part175 : Route 2 7 9 3 18 7 0 :=
  (Route.split 2 7 4 5 1 2 8 10 3 4 0 (Route.bc part162) (Route.bc part174))
private theorem part176 : Route 2 9 13 5 34 0 5 :=
  (Route.split 2 9 6 7 2 3 16 18 0 0 5 (Route.bc part159) (Route.bc part175))
private theorem part177 : Route 4 9 13 10 29 0 10 :=
  (Route.ab (Route.bc (Route.split 9 13 2 2 5 5 0 0 5 5 29 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part176)))))
private theorem part178 : Route 8 9 13 20 19 0 19 :=
  (Route.ab (Route.bc (Route.split 9 13 4 4 10 10 0 0 9 10 19 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part177)))))
private theorem part179 : Route 9 13 16 39 0 38 0 :=
  (Route.split 9 13 8 8 19 20 0 0 19 19 0 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part178)))
private theorem part180 : Route 9 16 26 77 0 0 0 :=
  (Route.split 9 16 13 13 38 39 0 0 0 0 0 (Route.bc part132) (Route.bc part179))
theorem route_9_16_26 : Route 9 16 26 77 0 0 0 := part180
private theorem part181 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part182 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part181) part36)
private theorem part183 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part40) (Route.bc part40))
private theorem part184 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part111))))
private theorem part185 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part74)) part184)
private theorem part186 : Route 3 5 5 2 6 1 6 :=
  (Route.bc (Route.split 3 5 2 3 0 2 3 3 3 3 1 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part185))))
private theorem part187 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part40)) (Route.bc part12))
private theorem part188 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part7)) part187)
private theorem part189 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part65)) (Route.bc (Route.ab (Route.bc part65))))))
private theorem part190 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part25)) part189)
private theorem part191 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 3 1 1 7 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part190))))
private theorem part192 : Route 3 5 6 2 5 3 6 :=
  (Route.split 3 5 2 4 1 1 1 4 1 2 6 (Route.bc (Route.ab part188)) (Route.bc part191))
private theorem part193 : Route 3 5 11 4 11 4 4 :=
  (Route.split 3 5 5 6 2 2 6 5 1 3 4 part186 part192)
private theorem part194 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part3)) (Route.bc part89))
private theorem part195 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part36 part194)
private theorem part196 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part36))))
private theorem part197 : Route 3 3 6 1 3 4 4 :=
  (Route.split 3 3 3 3 0 1 1 2 3 1 4 part196 (Route.ab part37))
private theorem part198 : Route 3 5 6 2 7 2 6 :=
  (Route.bc (Route.split 3 6 2 3 1 1 3 4 2 4 2 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part197))))
private theorem part199 : Route 3 5 12 4 14 4 4 :=
  (Route.split 3 5 6 6 2 2 7 7 2 2 4 part198 part198)
private theorem part200 : Route 3 5 23 8 25 8 0 :=
  (Route.split 3 5 11 12 4 4 11 14 4 4 0 part193 part199)
private theorem part201 : Route 5 6 23 16 16 17 0 :=
  (Route.bc (Route.split 5 23 3 3 8 8 8 8 0 0 17 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part200))))
private theorem part202 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part89) part36)
private theorem part203 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part15) part15)
private theorem part204 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part203)
private theorem part205 : Route 1 3 3 0 3 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 0 1 2 1 1 1 (Route.bc part204) (Route.bc part31)))
private theorem part206 : Route 2 3 3 1 2 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 2 1 (Route.bc (Route.ab part31)) (Route.bc part151)))
private theorem part207 : Route 3 3 3 1 2 2 5 :=
  (Route.bc (Route.split 3 3 1 2 0 1 1 1 2 3 2 (Route.bc (Route.ab part205)) (Route.bc (Route.ab part206))))
private theorem part208 : Route 3 3 5 1 3 3 5 :=
  (Route.split 3 3 2 3 0 1 1 2 1 2 5 (Route.bc (Route.ab part189)) part207)
private theorem part209 : Route 3 5 5 2 5 2 7 :=
  (Route.bc (Route.split 3 5 2 3 1 1 2 3 2 5 2 (Route.bc (Route.ab part202)) (Route.bc part208)))
private theorem part210 : Route 1 2 3 0 4 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 3 1 0 1 0 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part30))))
private theorem part211 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part210))))
private theorem part212 : Route 2 3 3 0 2 1 4 :=
  (Route.split 2 3 1 2 0 0 1 1 0 1 4 (Route.bc (Route.ab part6)) (Route.bc part211))
private theorem part213 : Route 3 3 5 1 3 8 1 :=
  (Route.split 3 3 2 3 0 1 1 2 4 4 1 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part37)))
private theorem part214 : Route 3 5 6 2 6 2 7 :=
  (Route.split 3 5 3 3 1 1 3 3 1 1 7 (Route.bc part213) (Route.bc part213))
private theorem part215 : Route 3 5 11 4 11 4 5 :=
  (Route.split 3 5 5 6 2 2 5 6 2 2 5 part209 part214)
private theorem part216 : Route 2 3 3 1 2 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 2 0 1 1 2 (Route.bc (Route.ab (Route.bc part205))) (Route.bc (Route.ab part35)))))
private theorem part217 : Route 3 3 3 1 2 3 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 2 0 1 1 2 2 2 2 (Route.bc (Route.ab part205)) (Route.bc (Route.ab part216)))))
private theorem part218 : Route 3 3 5 2 4 7 1 :=
  (Route.split 3 3 2 3 1 1 1 3 3 4 1 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part217)))
private theorem part219 : Route 3 5 6 3 7 2 6 :=
  (Route.split 3 5 3 3 1 2 3 4 1 1 6 (Route.bc part213) (Route.bc part218))
private theorem part220 : Route 3 5 12 5 13 4 4 :=
  (Route.split 3 5 6 6 3 2 7 6 2 2 4 part219 part214)
private theorem part221 : Route 3 5 23 9 24 8 0 :=
  (Route.split 3 5 11 12 4 5 11 13 4 4 0 part215 part220)
private theorem part222 : Route 5 6 23 17 16 16 0 :=
  (Route.bc (Route.split 5 23 3 3 8 9 8 8 0 0 16 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part221))))
private theorem part223 : Route 5 12 23 33 32 0 0 :=
  (Route.bc (Route.split 5 23 6 6 16 17 16 16 0 0 0 (Route.bc part201) (Route.bc part222)))
private theorem part224 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part6) part74)
private theorem part225 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part66)))))
private theorem part226 : Route 2 5 6 1 16 1 2 :=
  (Route.split 2 5 3 3 0 1 8 8 1 0 2 (Route.bc part190) (Route.bc part225))
private theorem part227 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part25) part39)
private theorem part228 : Route 1 3 6 0 3 5 0 :=
  (Route.split 1 3 3 3 0 0 0 3 3 2 0 (Route.bc part62) (Route.bc part41))
private theorem part229 : Route 3 3 6 0 3 11 2 :=
  (Route.ab (Route.bc (Route.split 3 6 1 2 0 0 5 6 0 2 3 (Route.bc (Route.ab part228)) (Route.bc (Route.ab part227)))))
private theorem part230 : Route 3 5 6 0 17 3 4 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 11 2 2 3 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part229))))
private theorem part231 : Route 5 5 6 1 4 16 6 :=
  (Route.bc (Route.split 5 6 2 3 1 0 1 3 2 4 16 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part230))))
private theorem part232 : Route 3 5 5 3 4 1 5 :=
  (Route.split 3 5 2 3 0 3 3 1 1 0 5 (Route.bc (Route.ab part190)) (Route.bc part77))
private theorem part233 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part89) part135)
private theorem part234 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part41)) (Route.bc (Route.ab (Route.bc part41))))))
private theorem part235 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part234))))
private theorem part236 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part187)) part235)
private theorem part237 : Route 3 5 5 3 4 2 4 :=
  (Route.bc (Route.split 3 5 2 3 2 1 1 3 1 3 2 (Route.bc (Route.ab part233)) (Route.bc part236)))
private theorem part238 : Route 5 5 6 6 3 9 1 :=
  (Route.split 5 5 3 3 3 3 1 2 5 4 1 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part237)))
private theorem part239 : Route 5 5 12 7 7 25 0 :=
  (Route.split 5 5 6 6 1 6 4 3 16 9 0 part231 part238)
private theorem part240 : Route 5 10 12 14 14 18 0 :=
  (Route.bc (Route.split 5 12 5 5 7 7 7 7 0 0 18 (Route.bc part239) (Route.bc part239)))
private theorem part241 : Route 3 5 6 1 7 3 7 :=
  (Route.split 3 5 2 4 0 1 3 4 1 2 7 (Route.bc (Route.ab part190)) (Route.bc part191))
private theorem part242 : Route 3 3 5 1 5 7 0 :=
  (Route.split 3 3 2 3 1 0 2 3 2 5 0 (Route.bc (Route.ab part194)) (Route.bc (Route.ab part196)))
private theorem part243 : Route 3 4 5 2 2 6 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 1 1 1 1 6 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part188))))
private theorem part244 : Route 3 5 7 3 7 2 5 :=
  (Route.split 3 5 3 4 1 2 5 2 0 2 5 (Route.bc part242) (Route.bc part243))
private theorem part245 : Route 3 5 13 4 14 5 4 :=
  (Route.split 3 5 6 7 1 3 7 7 3 2 4 part241 part244)
private theorem part246 : Route 5 6 13 8 10 10 8 :=
  (Route.bc (Route.split 5 13 3 3 4 4 5 5 4 4 10 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part245))))
private theorem part247 : Route 2 3 6 2 3 2 1 :=
  (Route.split 2 3 3 3 1 1 3 0 0 2 1 part135 part194)
private theorem part248 : Route 3 5 6 3 5 2 5 :=
  (Route.bc (Route.split 3 6 2 3 2 1 2 3 1 4 2 (Route.bc (Route.ab part247)) (Route.bc part197)))
private theorem part249 : Route 3 5 13 6 12 4 2 :=
  (Route.split 3 5 6 7 3 3 5 7 2 2 2 part248 part244)
private theorem part250 : Route 5 6 13 10 9 8 6 :=
  (Route.bc (Route.split 5 13 3 3 4 6 5 4 4 2 8 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part249))))
private theorem part251 : Route 5 12 13 18 19 0 14 :=
  (Route.bc (Route.split 5 13 6 6 8 10 10 9 8 6 0 (Route.bc part246) (Route.bc part250)))
private theorem part252 : Route 5 12 23 32 33 0 0 :=
  (Route.split 5 12 10 13 14 18 14 19 0 0 0 (Route.bc part240) part251)
private theorem part253 : Route 10 12 23 65 0 0 0 :=
  (Route.ab (Route.bc (Route.split 12 23 5 5 33 32 0 0 0 0 0 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part252)))))
theorem route_10_12_23 : Route 10 12 23 65 0 0 0 := part253
private theorem part254 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part24 part25)
private theorem part255 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part254) (Route.bc part202)))
private theorem part256 : Route 2 5 6 2 6 4 1 :=
  (Route.split 2 5 3 3 1 1 3 3 2 2 1 (Route.bc part202) (Route.bc part202))
private theorem part257 : Route 2 5 11 3 11 8 0 :=
  (Route.split 2 5 5 6 1 2 5 6 4 4 0 (Route.bc part255) part256)
private theorem part258 : Route 2 3 6 0 12 2 1 :=
  (Route.split 2 3 3 3 0 0 6 6 1 1 1 part189 part189)
private theorem part259 : Route 2 3 11 1 20 4 0 :=
  (Route.split 2 3 5 6 1 0 8 12 2 2 0 part225 part258)
private theorem part260 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part225))))
private theorem part261 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part189)))
private theorem part262 : Route 3 3 6 0 4 12 1 :=
  (Route.split 3 3 3 3 0 0 2 2 6 6 1 (Route.bc (Route.ab part261)) (Route.bc (Route.ab part261)))
private theorem part263 : Route 3 3 11 1 8 20 0 :=
  (Route.split 3 3 5 6 1 0 4 4 8 12 0 part260 part262)
private theorem part264 : Route 3 5 11 2 12 19 0 :=
  (Route.bc (Route.split 3 11 2 3 1 1 4 8 0 0 19 (Route.bc (Route.ab part259)) (Route.bc part263)))
private theorem part265 : Route 5 5 11 5 9 27 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 3 3 2 8 19 0 0 9 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part264)))))
private theorem part266 : Route 4 5 11 6 8 16 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 3 3 8 8 0 0 8 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part257)))))
private theorem part267 : Route 5 6 11 9 24 5 0 :=
  (Route.bc (Route.split 5 11 2 4 3 6 8 16 0 0 5 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part266))))
private theorem part268 : Route 5 11 11 14 51 0 0 :=
  (Route.split 5 11 5 6 5 9 27 24 0 0 0 (Route.bc (Route.ab part265)) (Route.bc part267))
private theorem part269 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part25) part234)
private theorem part270 : Route 3 3 5 2 2 7 0 :=
  (Route.bc (Route.split 3 5 1 2 1 1 0 2 0 0 7 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part225))))
private theorem part271 : Route 3 5 5 2 11 2 2 :=
  (Route.split 3 5 2 3 0 2 4 7 2 0 2 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part270)))
private theorem part272 : Route 5 5 6 4 4 4 9 :=
  (Route.split 5 5 3 3 2 2 2 2 2 2 9 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part271)))
private theorem part273 : Route 5 6 6 4 5 4 12 :=
  (Route.bc (Route.split 5 6 3 3 1 3 3 2 7 5 4 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part248))))
private theorem part274 : Route 5 6 11 8 9 21 0 :=
  (Route.split 5 6 5 6 4 4 4 5 9 12 0 (Route.bc part272) (Route.bc part273))
private theorem part275 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part25) part50)
private theorem part276 : Route 3 4 6 2 12 2 1 :=
  (Route.split 3 4 3 3 1 1 6 6 1 1 1 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part51)))
private theorem part277 : Route 3 6 6 3 17 1 2 :=
  (Route.bc (Route.split 3 6 2 4 1 2 5 12 1 1 1 (Route.bc (Route.ab part275)) (Route.bc part276)))
private theorem part278 : Route 1 2 3 1 3 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 1 0 0 0 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part33))))
private theorem part279 : Route 1 3 3 1 5 0 0 :=
  (Route.split 1 3 1 2 0 1 2 3 0 0 0 (Route.bc (Route.ab part5)) (Route.bc part278))
private theorem part280 : Route 2 3 3 1 5 0 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 0 1 5 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part65)))))
private theorem part281 : Route 3 3 3 1 1 1 5 :=
  (Route.split 3 3 1 2 0 1 0 1 1 0 5 (Route.bc (Route.ab part65)) (Route.bc (Route.ab (Route.bc part280))))
private theorem part282 : Route 3 3 6 1 4 9 1 :=
  (Route.split 3 3 3 3 1 0 1 3 5 4 1 (Route.bc part281) (Route.bc (Route.ab part235)))
private theorem part283 : Route 3 6 6 2 18 2 3 :=
  (Route.split 3 6 3 3 1 1 9 9 1 1 3 (Route.bc (Route.ab part282)) (Route.bc (Route.ab part282)))
private theorem part284 : Route 6 6 6 5 4 4 15 :=
  (Route.split 6 6 3 3 3 2 2 2 1 3 15 (Route.bc (Route.ab (Route.bc part277))) (Route.bc (Route.ab part283)))
private theorem part285 : Route 6 6 11 9 8 27 0 :=
  (Route.split 6 6 5 6 4 5 4 4 12 15 0 (Route.bc (Route.ab part273)) (Route.bc part284))
private theorem part286 : Route 6 11 11 17 48 0 0 :=
  (Route.split 6 11 5 6 8 9 21 27 0 0 0 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part285)))
private theorem part287 : Route 11 11 11 31 0 0 34 :=
  (Route.split 11 11 5 6 14 17 0 0 0 0 34 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part286)))
private theorem part288 : Route 11 11 12 34 0 0 31 :=
  (Route.split 11 11 6 6 17 17 0 0 0 0 31 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part286)))
private theorem part289 : Route 11 11 23 65 0 0 0 :=
  (Route.split 11 11 11 12 31 34 0 0 0 0 0 part287 part288)
theorem route_11_11_23 : Route 11 11 23 65 0 0 0 := part289
private theorem part290 : Route 3 3 7 1 5 10 1 :=
  (Route.split 3 3 3 4 0 1 3 2 4 6 1 (Route.bc (Route.ab part235)) part51)
private theorem part291 : Route 3 3 11 2 7 16 0 :=
  (Route.split 3 3 4 7 1 1 2 5 6 10 0 part51 part290)
private theorem part292 : Route 3 6 11 4 32 5 0 :=
  (Route.bc (Route.split 3 11 3 3 2 2 16 16 0 0 5 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part291))))
private theorem part293 : Route 6 6 11 8 10 28 0 :=
  (Route.bc (Route.split 6 11 3 3 4 4 5 5 0 0 28 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part292))))
private theorem part294 : Route 6 11 12 17 18 0 19 :=
  (Route.split 6 11 6 6 9 8 8 10 0 0 19 (Route.bc part285) (Route.bc part293))
private theorem part295 : Route 3 3 6 0 6 10 1 :=
  (Route.split 3 3 3 3 0 0 3 3 5 5 1 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part196)))
private theorem part296 : Route 3 3 11 1 10 18 0 :=
  (Route.split 3 3 5 6 1 0 4 6 8 10 0 part260 part295)
private theorem part297 : Route 3 3 7 1 4 11 1 :=
  (Route.split 3 3 3 4 0 1 1 3 6 5 1 (Route.bc part261) part14)
private theorem part298 : Route 3 3 11 2 6 17 0 :=
  (Route.split 3 3 4 7 1 1 2 4 6 11 0 part51 part297)
private theorem part299 : Route 3 6 11 3 16 16 0 :=
  (Route.bc (Route.split 3 11 3 3 1 2 10 6 0 0 16 (Route.bc part296) (Route.bc part298)))
private theorem part300 : Route 3 3 6 0 5 5 4 :=
  (Route.split 3 3 3 3 0 0 2 3 3 2 4 part235 (Route.ab part235))
private theorem part301 : Route 3 5 6 2 7 3 5 :=
  (Route.bc (Route.split 3 6 2 3 2 0 2 5 1 4 3 (Route.bc (Route.ab part247)) (Route.bc part300)))
private theorem part302 : Route 3 4 6 1 5 4 5 :=
  (Route.split 3 4 3 3 0 1 2 3 3 1 5 (Route.bc part143) (Route.bc part14))
private theorem part303 : Route 3 6 6 3 7 2 6 :=
  (Route.bc (Route.split 3 6 2 4 2 1 2 5 1 5 2 (Route.bc (Route.ab part247)) (Route.bc part302)))
private theorem part304 : Route 3 6 11 5 14 11 0 :=
  (Route.split 3 6 5 6 2 3 7 7 5 6 0 (Route.bc part301) (Route.bc part303))
private theorem part305 : Route 6 6 11 8 11 27 0 :=
  (Route.ab (Route.bc (Route.split 6 11 3 3 3 5 16 11 0 0 11 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part304)))))
private theorem part306 : Route 3 3 5 3 2 4 0 :=
  (Route.split 3 3 2 3 0 3 2 0 2 2 0 (Route.bc (Route.ab part234)) (Route.bc part76))
private theorem part307 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 1 2 5 4 3 (Route.bc part196) (Route.bc part235))
private theorem part308 : Route 3 3 11 3 5 13 0 :=
  (Route.split 3 3 5 6 3 0 2 3 4 9 0 part306 part307)
private theorem part309 : Route 3 6 11 5 30 3 0 :=
  (Route.bc (Route.split 3 11 3 3 2 3 17 13 0 0 3 (Route.bc (Route.ab part298)) (Route.bc (Route.ab part308))))
private theorem part310 : Route 6 6 11 10 6 25 0 :=
  (Route.bc (Route.split 6 11 3 3 5 5 3 3 0 0 25 (Route.bc (Route.ab part309)) (Route.bc (Route.ab part309))))
private theorem part311 : Route 6 11 12 18 17 0 17 :=
  (Route.split 6 11 6 6 8 10 11 6 0 0 17 (Route.bc part305) (Route.bc part310))
private theorem part312 : Route 11 12 12 35 0 0 36 :=
  (Route.bc (Route.split 11 12 6 6 17 18 0 0 19 17 0 (Route.bc (Route.ab part294)) (Route.bc (Route.ab part311))))
private theorem part313 : Route 3 3 3 1 2 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 1 1 2 2 2 (Route.bc (Route.ab part205)) (Route.bc (Route.ab part141))))
private theorem part314 : Route 3 3 7 2 4 9 1 :=
  (Route.split 3 3 3 4 1 1 2 2 4 5 1 (Route.bc part313) part142)
private theorem part315 : Route 3 3 11 3 6 14 0 :=
  (Route.split 3 3 4 7 1 2 2 4 5 9 0 part142 part314)
private theorem part316 : Route 3 6 11 5 30 4 0 :=
  (Route.bc (Route.split 3 11 3 3 3 2 14 16 0 0 4 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part291))))
private theorem part317 : Route 3 11 12 9 62 0 0 :=
  (Route.split 3 11 6 6 4 5 32 30 0 0 0 (Route.bc part292) (Route.bc part316))
private theorem part318 : Route 6 11 12 18 53 0 0 :=
  (Route.ab (Route.bc (Route.split 11 12 3 3 9 9 0 0 0 0 53 (Route.bc (Route.ab part317)) (Route.bc (Route.ab part317)))))
private theorem part319 : Route 11 12 12 36 0 0 35 :=
  (Route.split 11 12 6 6 18 18 0 0 0 0 35 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part318)))
private theorem part320 : Route 11 12 24 71 0 0 0 :=
  (Route.split 11 12 12 12 35 36 0 0 0 0 0 part312 part319)
theorem route_11_12_24 : Route 11 12 24 71 0 0 0 := part320

end RectangularH3.SplitRoute26
