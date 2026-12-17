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
private theorem part4 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part5 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part3)) (Route.bc part4))
private theorem part6 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part7 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part6)
private theorem part8 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part7) (Route.bc part1))
private theorem part9 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part8)
private theorem part10 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part9)) (Route.bc part4))
private theorem part11 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part5) (Route.bc part10))
private theorem part12 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part13 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part12) (Route.bc part12)))
private theorem part14 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part12) (Route.bc part13))
private theorem part15 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part5))))
private theorem part16 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12))))
private theorem part17 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part12)) (Route.bc part16))
private theorem part18 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part17)) (Route.bc (Route.ab (Route.bc part17))))))
private theorem part19 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part18)))
private theorem part20 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 5 2 3 6 1 (Route.bc (Route.ab (Route.bc part15))) (Route.bc (Route.ab part19)))
private theorem part21 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 5 6 6 2 12 2 13 :=
  (Route.split 5 6 3 3 1 1 6 6 1 1 13 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21)))
private theorem part23 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16))))
private theorem part24 : Route 2 3 4 0 4 0 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 0 4 (Route.bc part23) (Route.bc part23))
private theorem part25 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part12)) (Route.bc part9))
private theorem part26 : Route 3 3 4 1 1 3 4 :=
  (Route.split 3 3 1 3 1 0 0 1 0 3 4 (Route.bc (Route.ab part25)) part15)
private theorem part27 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part24)) (Route.bc part26))
private theorem part28 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part4) part5)
private theorem part29 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part28))))
private theorem part30 : Route 4 5 6 1 14 9 1 :=
  (Route.split 4 5 3 3 1 0 8 6 3 6 1 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part29)))
private theorem part31 : Route 5 6 7 2 15 2 13 :=
  (Route.split 5 6 3 4 1 1 6 9 1 1 13 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part30)))
private theorem part32 : Route 5 6 13 4 27 4 11 :=
  (Route.split 5 6 6 7 2 2 12 15 2 2 11 part22 part31)
private theorem part33 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part2)))
private theorem part34 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part33))
private theorem part35 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part13)) (Route.bc part34))
private theorem part36 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part23)) part35)
private theorem part37 : Route 2 5 6 2 14 2 0 :=
  (Route.split 2 5 3 3 1 1 7 7 1 1 0 (Route.bc part36) (Route.bc part36))
private theorem part38 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part4 part23)
private theorem part39 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc part38) (Route.bc part38)))
private theorem part40 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14)))))
private theorem part41 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part5)))
private theorem part42 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17)))))
private theorem part43 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part18)))
private theorem part44 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part43)))
private theorem part45 : Route 4 5 6 0 16 10 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 7 9 0 1 10 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part44))))
private theorem part46 : Route 5 6 6 2 12 1 14 :=
  (Route.split 5 6 2 4 2 0 2 10 0 1 14 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part45)))
private theorem part47 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part4) (Route.bc part4))
private theorem part48 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part5 part47)
private theorem part49 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part50 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part49)) part1)
private theorem part51 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part50) (Route.bc part12)))
private theorem part52 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part51)) (Route.bc part4))
private theorem part53 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part49)
private theorem part54 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part53)
private theorem part55 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part54) (Route.bc (Route.ab part12))))
private theorem part56 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part49) part49)
private theorem part57 : Route 1 2 2 0 2 1 1 :=
  (Route.split 1 2 1 1 0 0 1 1 1 0 1 (Route.bc part56) (Route.bc part1))
private theorem part58 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part49)))
private theorem part59 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part6 part49)
private theorem part60 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 1 (Route.bc part58) (Route.bc part59))
private theorem part61 : Route 2 2 2 1 1 1 2 :=
  (Route.bc (Route.split 2 2 1 1 0 1 1 0 1 1 1 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part60))))
private theorem part62 : Route 2 2 3 1 1 3 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 2 1 (Route.bc (Route.ab part2)) (Route.bc part61))
private theorem part63 : Route 2 3 3 1 4 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 3 1 1 1 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part62))))
private theorem part64 : Route 3 3 4 1 1 5 4 :=
  (Route.split 3 3 2 2 0 1 0 1 3 2 4 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part63)))
private theorem part65 : Route 3 3 7 1 2 8 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 5 4 part15 part64)
private theorem part66 : Route 3 5 7 1 3 8 7 :=
  (Route.bc (Route.split 3 7 2 3 0 1 1 2 3 4 8 (Route.bc (Route.ab part48)) (Route.bc part65)))
private theorem part67 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part5)) (Route.bc part15))
private theorem part68 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part4) part52)
private theorem part69 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part68))))
private theorem part70 : Route 3 5 7 1 3 7 7 :=
  (Route.split 3 5 3 4 0 1 2 1 3 4 7 (Route.bc part67) (Route.bc part69))
private theorem part71 : Route 5 6 7 2 15 2 14 :=
  (Route.bc (Route.split 5 7 3 3 1 1 8 7 7 7 2 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part70))))
private theorem part72 : Route 5 6 13 4 27 3 12 :=
  (Route.split 5 6 6 7 2 2 12 15 1 2 12 part46 part71)
private theorem part73 : Route 6 10 13 8 7 23 23 :=
  (Route.bc (Route.split 6 13 5 5 4 4 4 3 11 12 23 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part72))))
private theorem part74 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab (Route.bc part14))))))
private theorem part75 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part74))))
private theorem part76 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part10)) part75)
private theorem part77 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part76) (Route.bc part29))
private theorem part78 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part79 : Route 1 2 2 1 0 0 1 :=
  (Route.split 1 2 1 1 0 1 0 0 0 0 1 (Route.bc part78) (Route.bc part59))
private theorem part80 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part81 : Route 2 2 3 1 1 3 0 :=
  (Route.split 2 2 1 2 1 0 0 1 1 2 0 (Route.bc (Route.ab part79)) (Route.bc part80))
private theorem part82 : Route 2 3 3 1 2 0 3 :=
  (Route.split 2 3 1 2 0 1 1 1 0 0 3 (Route.bc (Route.ab part16)) (Route.bc part81))
private theorem part83 : Route 3 3 5 1 1 8 2 :=
  (Route.split 3 3 2 3 1 0 0 1 3 5 2 (Route.bc (Route.ab part82)) (Route.bc part15))
private theorem part84 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part85 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part84) (Route.bc part4))
private theorem part86 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part85)) (Route.bc part43))
private theorem part87 : Route 3 5 7 1 4 5 8 :=
  (Route.split 3 5 3 4 1 0 1 3 2 3 8 (Route.bc part83) (Route.bc part86))
private theorem part88 : Route 5 6 7 2 14 3 13 :=
  (Route.bc (Route.split 5 7 3 3 1 1 9 5 5 8 3 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part87))))
private theorem part89 : Route 5 6 7 2 14 2 14 :=
  (Route.bc (Route.split 5 7 3 3 1 1 7 7 7 7 2 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70))))
private theorem part90 : Route 6 7 10 4 5 27 12 :=
  (Route.split 6 7 5 5 2 2 3 2 13 14 12 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part89)))
private theorem part91 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part12) (Route.bc part51))
private theorem part92 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part10))))
private theorem part93 : Route 3 3 6 1 6 9 0 :=
  (Route.split 3 3 3 3 1 0 3 3 4 5 0 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part15)))
private theorem part94 : Route 3 5 6 2 14 5 0 :=
  (Route.bc (Route.split 3 6 2 3 1 1 5 9 0 0 5 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part93))))
private theorem part95 : Route 5 6 7 2 15 1 14 :=
  (Route.split 5 6 3 4 2 0 5 10 0 1 14 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part45)))
private theorem part96 : Route 6 7 10 4 3 27 13 :=
  (Route.split 6 7 5 5 2 2 2 1 13 14 13 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part95)))
private theorem part97 : Route 6 10 14 8 8 25 23 :=
  (Route.split 6 10 7 7 4 4 5 3 12 13 23 (Route.bc part90) (Route.bc part96))
private theorem part98 : Route 6 10 27 16 15 48 15 :=
  (Route.split 6 10 13 14 8 8 7 8 23 25 15 part73 part97)
private theorem part99 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part4) part47)
private theorem part100 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part16) (Route.bc part55))
private theorem part101 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part47))))
private theorem part102 : Route 3 3 6 1 1 8 3 :=
  (Route.split 3 3 2 4 1 0 0 1 2 6 3 (Route.bc (Route.ab part10)) part101)
private theorem part103 : Route 3 5 6 1 1 8 6 :=
  (Route.bc (Route.split 3 6 2 3 0 1 0 1 3 3 8 (Route.bc (Route.ab part99)) (Route.bc part102)))
private theorem part104 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part40)) (Route.bc part15))
private theorem part105 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc part104) (Route.bc part104))
private theorem part106 : Route 5 6 6 1 14 1 15 :=
  (Route.bc (Route.split 5 6 3 3 1 0 8 6 6 9 1 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part105))))
private theorem part107 : Route 5 6 13 3 28 3 13 :=
  (Route.split 5 6 6 7 1 2 14 14 1 2 13 part106 part89)
private theorem part108 : Route 6 10 13 7 7 24 24 :=
  (Route.bc (Route.split 6 13 5 5 3 4 3 4 13 11 24 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part32))))
private theorem part109 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part23)) part74)
private theorem part110 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part4) part10)
private theorem part111 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part110))))
private theorem part112 : Route 3 5 8 2 4 8 5 :=
  (Route.split 3 5 4 4 1 1 2 2 4 4 5 (Route.bc part111) (Route.bc part111))
private theorem part113 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part36)) (Route.bc part67))
private theorem part114 : Route 3 5 8 1 5 7 7 :=
  (Route.split 3 5 3 5 0 1 2 3 3 4 7 (Route.bc part67) part113)
private theorem part115 : Route 5 6 8 3 15 3 12 :=
  (Route.bc (Route.split 5 8 3 3 2 1 8 7 5 7 3 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part114))))
private theorem part116 : Route 5 6 14 5 27 5 10 :=
  (Route.split 5 6 6 8 2 3 12 15 2 3 10 part22 part115)
private theorem part117 : Route 4 5 6 1 15 7 2 :=
  (Route.split 4 5 3 3 1 0 6 9 4 3 2 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part86)))
private theorem part118 : Route 5 6 8 1 17 3 15 :=
  (Route.split 5 6 4 4 0 1 10 7 1 2 15 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part117)))
private theorem part119 : Route 5 6 14 3 29 4 13 :=
  (Route.split 5 6 6 8 2 1 12 17 1 3 13 part46 part118)
private theorem part120 : Route 6 10 14 8 9 24 23 :=
  (Route.bc (Route.split 6 14 5 5 5 3 5 4 10 13 24 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part119))))
private theorem part121 : Route 6 10 27 15 16 48 16 :=
  (Route.split 6 10 13 14 7 8 7 9 24 24 16 part108 part120)
private theorem part122 : Route 10 12 27 31 96 0 31 :=
  (Route.bc (Route.split 10 27 6 6 16 15 48 48 15 16 0 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part121))))
private theorem part123 : Route 12 20 27 62 0 65 62 :=
  (Route.bc (Route.split 12 27 10 10 31 31 0 0 31 31 65 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part122))))
private theorem part124 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part15) (Route.bc part15))
private theorem part125 : Route 3 6 6 1 18 1 6 :=
  (Route.bc (Route.split 3 6 3 3 1 0 8 10 3 3 1 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part124))))
private theorem part126 : Route 6 6 6 2 2 12 17 :=
  (Route.split 6 6 3 3 1 1 1 1 6 6 17 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part125)))
private theorem part127 : Route 6 6 11 4 3 31 10 :=
  (Route.split 6 6 5 6 2 2 1 2 14 17 10 (Route.bc (Route.ab part46)) (Route.bc part126))
private theorem part128 : Route 3 3 5 0 3 7 3 :=
  (Route.split 3 3 2 3 0 0 1 2 3 4 3 (Route.bc (Route.ab part5)) (Route.bc part75))
private theorem part129 : Route 3 5 7 1 5 7 6 :=
  (Route.split 3 5 3 4 0 1 3 2 3 4 6 (Route.bc part128) (Route.bc part111))
private theorem part130 : Route 2 2 3 1 0 2 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 1 1 (Route.bc (Route.ab part2)) part33)
private theorem part131 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part4) (Route.bc part130))
private theorem part132 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part5 part131)
private theorem part133 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part15 part26)
private theorem part134 : Route 3 5 7 2 4 5 6 :=
  (Route.bc (Route.split 3 7 2 3 1 1 2 2 2 4 5 (Route.bc (Route.ab part132)) (Route.bc part133)))
private theorem part135 : Route 5 6 7 3 12 3 12 :=
  (Route.bc (Route.split 5 7 3 3 1 2 7 5 6 6 3 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part134))))
private theorem part136 : Route 3 6 6 0 20 2 6 :=
  (Route.bc (Route.split 3 6 3 3 0 0 10 10 3 3 2 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part124))))
private theorem part137 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part80)
private theorem part138 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part137) (Route.bc (Route.ab part23)))
private theorem part139 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 2 4 0 0 4 5 0 2 2 (Route.bc (Route.ab part23)) part138)
private theorem part140 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part139))))
private theorem part141 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42)))
private theorem part142 : Route 3 4 6 1 1 10 3 :=
  (Route.split 3 4 3 3 0 1 0 1 6 4 3 (Route.bc part141) (Route.bc part26))
private theorem part143 : Route 4 6 6 1 19 1 8 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 10 5 3 1 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part142))))
private theorem part144 : Route 6 6 7 1 3 14 19 :=
  (Route.split 6 6 3 4 0 1 2 1 6 8 19 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part143)))
private theorem part145 : Route 6 7 11 4 6 31 11 :=
  (Route.split 6 7 5 6 3 1 3 3 12 19 11 (Route.bc (Route.ab part135)) (Route.bc part144))
private theorem part146 : Route 6 11 13 8 9 21 27 :=
  (Route.split 6 11 6 7 4 4 3 6 10 11 27 (Route.bc part127) (Route.bc part145))
private theorem part147 : Route 6 6 8 2 2 16 18 :=
  (Route.split 6 6 4 4 1 1 1 1 8 8 18 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part143)))
private theorem part148 : Route 6 8 11 5 5 30 13 :=
  (Route.split 6 8 5 6 3 2 3 2 12 18 13 (Route.bc (Route.ab part115)) (Route.bc part147))
private theorem part149 : Route 6 11 14 9 8 23 26 :=
  (Route.split 6 11 6 8 4 5 3 5 10 13 26 (Route.bc part127) (Route.bc part148))
private theorem part150 : Route 6 11 27 17 17 44 18 :=
  (Route.split 6 11 13 14 8 9 9 8 21 23 18 part146 part149)
private theorem part151 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part137 part84)
private theorem part152 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part151))))
private theorem part153 : Route 2 6 6 0 15 1 6 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 10 2 4 1 (Route.bc (Route.ab part151)) (Route.bc part152)))
private theorem part154 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part23)) (Route.bc part34))
private theorem part155 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part154)))
private theorem part156 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part138)) (Route.bc part155))
private theorem part157 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 1 0 3 3 0 1 2 part10 part5)
private theorem part158 : Route 3 4 6 2 2 5 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 1 2 2 5 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part157))))
private theorem part159 : Route 4 6 6 3 12 1 8 :=
  (Route.bc (Route.split 4 6 3 3 1 2 7 5 4 4 1 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part158))))
private theorem part160 : Route 6 6 6 3 2 12 14 :=
  (Route.bc (Route.split 6 6 2 4 0 3 1 1 6 8 12 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part159))))
private theorem part161 : Route 6 6 11 4 3 29 11 :=
  (Route.split 6 6 5 6 1 3 1 2 15 14 11 (Route.bc (Route.ab part106)) (Route.bc part160))
private theorem part162 : Route 3 6 6 0 18 2 7 :=
  (Route.split 3 6 3 3 0 0 9 9 1 1 7 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20)))
private theorem part163 : Route 2 3 6 1 8 0 2 :=
  (Route.split 2 3 3 3 1 0 3 5 0 0 2 part10 part52)
private theorem part164 : Route 3 4 6 1 2 8 4 :=
  (Route.bc (Route.split 3 6 2 2 1 0 0 2 2 2 8 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part139))))
private theorem part165 : Route 4 6 6 2 16 1 8 :=
  (Route.bc (Route.split 4 6 3 3 1 1 8 8 4 4 1 (Route.bc (Route.ab part164)) (Route.bc (Route.ab part164))))
private theorem part166 : Route 6 6 7 2 3 15 16 :=
  (Route.split 6 6 3 4 0 2 2 1 7 8 16 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part165)))
private theorem part167 : Route 6 7 11 4 5 29 13 :=
  (Route.split 6 7 5 6 2 2 2 3 13 16 13 (Route.bc (Route.ab part31)) (Route.bc part166))
private theorem part168 : Route 6 11 13 8 8 24 25 :=
  (Route.split 6 11 6 7 4 4 3 5 11 13 25 (Route.bc part161) (Route.bc part167))
private theorem part169 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 6 3 1 2 0 (Route.bc part17) (Route.bc part14))
private theorem part170 : Route 1 6 6 0 18 0 3 :=
  (Route.split 1 6 3 3 0 0 9 9 0 0 3 (Route.bc part169) (Route.bc part169))
private theorem part171 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part78) (Route.bc part78))
private theorem part172 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part171)) part4)
private theorem part173 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part80) (Route.ab (Route.bc part80)))
private theorem part174 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part173) (Route.bc (Route.ab part172)))
private theorem part175 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part172)) part174)
private theorem part176 : Route 2 6 6 0 18 1 5 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 13 2 3 1 (Route.bc (Route.ab part151)) (Route.bc part175)))
private theorem part177 : Route 3 6 6 0 18 1 8 :=
  (Route.ab (Route.bc (Route.split 6 6 1 2 0 0 0 1 3 5 18 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part176)))))
private theorem part178 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 2 4 0 1 4 5 0 1 1 (Route.bc (Route.ab part23)) part154)
private theorem part179 : Route 3 4 6 2 2 8 2 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 1 1 1 8 (Route.bc (Route.ab part178)) (Route.bc (Route.ab part178))))
private theorem part180 : Route 4 6 6 3 15 1 6 :=
  (Route.bc (Route.split 4 6 3 3 2 1 8 7 2 4 1 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part156))))
private theorem part181 : Route 6 6 7 3 2 14 15 :=
  (Route.split 6 6 3 4 0 3 1 1 8 6 15 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part180)))
private theorem part182 : Route 6 7 11 5 4 28 12 :=
  (Route.split 6 7 5 6 2 3 2 2 13 15 12 (Route.bc (Route.ab part31)) (Route.bc part181))
private theorem part183 : Route 6 11 14 9 9 25 24 :=
  (Route.split 6 11 7 7 5 4 4 5 12 13 24 (Route.bc part182) (Route.bc part167))
private theorem part184 : Route 6 11 27 17 17 49 16 :=
  (Route.split 6 11 13 14 8 9 8 9 24 25 16 part168 part183)
private theorem part185 : Route 11 12 27 34 93 0 34 :=
  (Route.bc (Route.split 11 27 6 6 17 17 44 49 18 16 0 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part184))))
private theorem part186 : Route 12 21 27 65 0 62 65 :=
  (Route.bc (Route.split 12 27 10 11 31 34 0 0 31 34 62 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part185))))
private theorem part187 : Route 12 27 41 127 0 127 0 :=
  (Route.split 12 27 20 21 62 65 0 0 62 65 0 (Route.bc part123) (Route.bc part186))
private theorem part188 : Route 12 41 54 254 0 0 0 :=
  (Route.split 12 41 27 27 127 127 0 0 0 0 0 (Route.bc part187) (Route.bc part187))
theorem route_12_41_54 : Route 12 41 54 254 0 0 0 := part188
private theorem part189 : Route 5 6 13 4 27 2 12 :=
  (Route.split 5 6 6 7 2 2 12 15 1 1 12 part46 part95)
private theorem part190 : Route 6 10 13 8 6 23 23 :=
  (Route.bc (Route.split 6 13 5 5 4 4 4 2 11 12 23 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part189))))
private theorem part191 : Route 6 10 27 16 15 47 15 :=
  (Route.split 6 10 13 14 8 8 6 9 23 24 15 part190 part120)
private theorem part192 : Route 3 5 6 0 16 6 2 :=
  (Route.split 3 5 3 3 0 0 8 8 3 3 2 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part67)))
private theorem part193 : Route 5 6 7 0 16 3 16 :=
  (Route.split 5 6 3 4 0 0 6 10 2 1 16 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part45)))
private theorem part194 : Route 5 6 13 2 28 4 14 :=
  (Route.split 5 6 6 7 2 0 12 16 1 3 14 part46 part193)
private theorem part195 : Route 3 6 6 0 4 7 9 :=
  (Route.split 3 6 2 4 0 0 2 2 2 5 9 (Route.bc (Route.ab part139)) (Route.bc part140))
private theorem part196 : Route 2 3 7 2 6 1 1 :=
  (Route.split 2 3 3 4 1 1 3 3 0 1 1 part10 part131)
private theorem part197 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))
private theorem part198 : Route 3 4 7 1 3 7 5 :=
  (Route.split 3 4 3 4 0 1 2 1 3 4 5 (Route.bc part197) part155)
private theorem part199 : Route 3 6 7 3 4 5 6 :=
  (Route.bc (Route.split 3 7 2 4 2 1 1 3 1 5 5 (Route.bc (Route.ab part196)) (Route.bc part198)))
private theorem part200 : Route 3 6 13 3 8 12 6 :=
  (Route.split 3 6 6 7 0 3 4 4 7 5 6 part195 part199)
private theorem part201 : Route 6 6 13 6 5 24 12 :=
  (Route.ab (Route.bc (Route.split 6 13 3 3 3 3 12 12 6 6 5 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part200)))))
private theorem part202 : Route 6 11 13 8 9 22 26 :=
  (Route.bc (Route.split 6 13 5 6 2 6 4 5 14 12 22 (Route.bc (Route.ab part194)) (Route.bc part201)))
private theorem part203 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part47)) part155)
private theorem part204 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part5)))
private theorem part205 : Route 3 4 7 1 4 8 4 :=
  (Route.split 3 4 3 4 0 1 3 1 3 5 4 (Route.bc part204) (Route.bc part155))
private theorem part206 : Route 3 6 7 1 5 8 7 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 4 3 4 8 (Route.bc (Route.ab part48)) (Route.bc part205)))
private theorem part207 : Route 3 6 11 2 6 13 6 :=
  (Route.split 3 6 4 7 1 1 1 5 5 8 6 (Route.bc part203) part206)
private theorem part208 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part47)))
private theorem part209 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part208 part155)
private theorem part210 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part48))))
private theorem part211 : Route 3 7 8 1 6 10 8 :=
  (Route.split 3 7 4 4 0 1 2 4 6 4 8 (Route.bc part210) (Route.bc part205))
private theorem part212 : Route 3 8 11 2 7 13 9 :=
  (Route.split 3 8 4 7 1 1 1 6 5 8 9 (Route.bc part209) (Route.bc part211))
private theorem part213 : Route 3 11 14 4 13 15 11 :=
  (Route.split 3 11 6 8 2 2 6 7 6 9 11 (Route.bc part207) (Route.bc part212))
private theorem part214 : Route 3 5 7 1 2 6 8 :=
  (Route.split 3 5 3 4 0 1 1 1 3 3 8 (Route.bc part104) (Route.bc part27))
private theorem part215 : Route 3 5 14 2 4 12 7 :=
  (Route.split 3 5 7 7 1 1 2 2 6 6 7 part214 part214)
private theorem part216 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part55)) (Route.bc part34)))
private theorem part217 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part216))))
private theorem part218 : Route 3 3 6 1 2 5 4 :=
  (Route.split 3 3 3 3 0 1 1 1 3 2 4 part15 part217)
private theorem part219 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part15 part15)
private theorem part220 : Route 3 6 6 1 4 5 9 :=
  (Route.bc (Route.split 3 6 3 3 1 0 2 2 4 5 5 (Route.bc part218) (Route.bc part219)))
private theorem part221 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part178)) (Route.bc part124)))
private theorem part222 : Route 3 6 8 1 5 7 9 :=
  (Route.split 3 6 3 5 0 1 2 3 3 4 9 (Route.bc part124) (Route.bc part221))
private theorem part223 : Route 3 6 14 2 9 12 8 :=
  (Route.split 3 6 6 8 1 1 4 5 5 7 8 part220 part222)
private theorem part224 : Route 3 11 14 4 13 10 15 :=
  (Route.bc (Route.split 3 14 5 6 2 2 4 9 7 8 10 (Route.bc part215) (Route.bc part223)))
private theorem part225 : Route 6 11 14 8 9 25 26 :=
  (Route.ab (Route.bc (Route.split 11 14 3 3 4 4 15 10 11 15 9 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part224)))))
private theorem part226 : Route 6 11 27 16 18 47 18 :=
  (Route.split 6 11 13 14 8 8 9 9 22 25 18 part202 part225)
private theorem part227 : Route 6 21 27 32 33 31 33 :=
  (Route.bc (Route.split 6 27 10 11 16 16 15 18 15 18 31 (Route.bc part191) (Route.bc part226)))
private theorem part228 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part49 part53)
private theorem part229 : Route 1 2 3 0 1 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 0 2 (Route.bc part228) (Route.bc part12)))
private theorem part230 : Route 2 3 3 0 4 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 2 2 1 2 1 (Route.bc (Route.ab part229)) (Route.bc (Route.ab part137))))
private theorem part231 : Route 3 3 5 1 1 7 3 :=
  (Route.split 3 3 2 3 0 1 1 0 3 4 3 (Route.bc (Route.ab part230)) (Route.bc part92))
private theorem part232 : Route 1 3 5 0 7 0 2 :=
  (Route.split 1 3 2 3 0 0 3 4 0 0 2 (Route.bc part51) part91)
private theorem part233 : Route 3 3 5 0 2 7 4 :=
  (Route.bc (Route.split 3 5 1 2 0 0 0 2 2 2 7 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part109))))
private theorem part234 : Route 3 3 10 1 3 14 3 :=
  (Route.split 3 3 5 5 1 0 1 2 7 7 3 part231 part233)
private theorem part235 : Route 3 4 10 1 3 14 4 :=
  (Route.split 3 4 4 6 1 0 1 2 5 9 4 (Route.bc part155) part140)
private theorem part236 : Route 3 7 10 2 6 13 7 :=
  (Route.bc (Route.split 3 10 3 4 1 1 3 3 3 4 13 (Route.bc part234) (Route.bc part235)))
private theorem part237 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part10)) part76)
private theorem part238 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab part48)) (Route.bc part237)))
private theorem part239 : Route 3 6 7 0 3 9 9 :=
  (Route.bc (Route.split 3 7 2 4 0 0 1 2 3 6 9 (Route.bc (Route.ab part48)) (Route.bc part210)))
private theorem part240 : Route 3 7 11 2 6 14 7 :=
  (Route.split 3 7 5 6 2 0 3 3 5 9 7 (Route.bc part238) (Route.bc part239))
private theorem part241 : Route 3 7 21 4 12 27 5 :=
  (Route.split 3 7 10 11 2 2 6 6 13 14 5 part236 part240)
private theorem part242 : Route 3 7 10 2 6 14 6 :=
  (Route.split 3 7 5 5 1 1 3 3 7 7 6 (Route.bc part70) (Route.bc part70))
private theorem part243 : Route 2 3 6 0 10 0 3 :=
  (Route.split 2 3 3 3 0 0 5 5 0 0 3 part52 part52)
private theorem part244 : Route 3 4 6 1 1 9 4 :=
  (Route.bc (Route.split 3 6 2 2 0 1 0 1 3 1 9 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part178))))
private theorem part245 : Route 3 6 7 1 3 7 9 :=
  (Route.split 3 6 3 4 0 1 2 1 3 4 9 (Route.bc part124) (Route.bc part244))
private theorem part246 : Route 3 7 11 2 6 16 6 :=
  (Route.split 3 7 5 6 1 1 3 3 7 9 6 (Route.bc part70) (Route.bc part245))
private theorem part247 : Route 3 7 21 4 12 30 4 :=
  (Route.split 3 7 10 11 2 2 6 6 14 16 4 part242 part246)
private theorem part248 : Route 6 7 21 8 8 57 9 :=
  (Route.ab (Route.bc (Route.split 7 21 3 3 4 4 27 30 5 4 8 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part247)))))
private theorem part249 : Route 6 14 21 16 16 49 18 :=
  (Route.bc (Route.split 6 21 7 7 8 8 8 8 9 9 49 (Route.bc part248) (Route.bc part248)))
private theorem part250 : Route 3 7 10 3 6 14 4 :=
  (Route.split 3 7 5 5 2 1 4 2 6 8 4 (Route.bc part134) (Route.bc part214))
private theorem part251 : Route 2 3 7 1 8 1 2 :=
  (Route.split 2 3 3 4 0 1 5 3 0 1 2 part52 part131)
private theorem part252 : Route 3 4 7 1 2 8 5 :=
  (Route.bc (Route.split 3 7 2 2 0 1 1 1 3 2 8 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part251))))
private theorem part253 : Route 3 7 10 2 7 12 7 :=
  (Route.split 3 7 4 6 1 1 2 5 5 7 7 (Route.bc part252) (Route.bc part206))
private theorem part254 : Route 6 7 10 5 4 26 11 :=
  (Route.ab (Route.bc (Route.split 7 10 3 3 3 2 14 12 4 7 4 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part253)))))
private theorem part255 : Route 6 10 14 9 7 24 22 :=
  (Route.split 6 10 7 7 5 4 4 3 11 13 22 (Route.bc part254) (Route.bc part96))
private theorem part256 : Route 6 14 21 17 16 48 16 :=
  (Route.split 6 14 10 11 9 8 7 9 22 26 16 (Route.bc part255) (Route.bc part225))
private theorem part257 : Route 6 21 28 33 32 34 32 :=
  (Route.split 6 21 14 14 16 17 16 16 18 16 32 (Route.bc part249) (Route.bc part256))
private theorem part258 : Route 6 21 55 65 65 65 0 :=
  (Route.split 6 21 27 28 32 33 33 32 31 34 0 part227 part257)
private theorem part259 : Route 12 21 55 130 0 130 0 :=
  (Route.ab (Route.bc (Route.split 21 55 6 6 65 65 65 65 0 0 0 (Route.bc (Route.ab part258)) (Route.bc (Route.ab part258)))))
private theorem part260 : Route 12 42 55 260 0 0 0 :=
  (Route.bc (Route.split 12 55 21 21 130 130 0 0 0 0 0 (Route.bc part259) (Route.bc part259)))
theorem route_12_42_55 : Route 12 42 55 260 0 0 0 := part260
private theorem part261 : Route 6 7 11 4 4 30 13 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 2 2 14 16 7 6 4 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part246)))))
private theorem part262 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part12)) (Route.bc part55))
private theorem part263 : Route 3 3 3 1 1 3 3 :=
  (Route.split 3 3 1 2 0 1 1 0 1 2 3 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part10)))
private theorem part264 : Route 3 3 7 1 2 9 3 :=
  (Route.split 3 3 3 4 1 0 1 1 3 6 3 part263 part101)
private theorem part265 : Route 3 6 7 2 15 1 7 :=
  (Route.bc (Route.split 3 7 3 3 1 1 9 6 3 4 1 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part133))))
private theorem part266 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part50) (Route.bc part51))
private theorem part267 : Route 3 3 3 0 0 5 5 :=
  (Route.split 3 3 1 2 0 0 0 0 2 3 5 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part52)))
private theorem part268 : Route 3 3 7 1 1 8 4 :=
  (Route.split 3 3 3 4 0 1 0 1 5 3 4 part267 part26)
private theorem part269 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part53))
private theorem part270 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part269)) (Route.bc part80))
private theorem part271 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part270)))
private theorem part272 : Route 3 3 4 0 1 5 5 :=
  (Route.split 3 3 2 2 0 0 0 1 3 2 5 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part271)))
private theorem part273 : Route 3 3 7 0 2 8 5 :=
  (Route.split 3 3 3 4 0 0 1 1 3 5 5 part15 part272)
private theorem part274 : Route 3 6 7 1 16 1 9 :=
  (Route.bc (Route.split 3 7 3 3 1 0 8 8 4 5 1 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part273))))
private theorem part275 : Route 6 6 7 3 2 14 16 :=
  (Route.bc (Route.split 6 7 3 3 2 1 1 1 7 9 14 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part274))))
private theorem part276 : Route 6 7 11 5 4 29 12 :=
  (Route.split 6 7 5 6 2 3 2 2 13 16 12 (Route.bc (Route.ab part31)) (Route.bc part275))
private theorem part277 : Route 6 11 14 9 8 25 25 :=
  (Route.split 6 11 7 7 4 5 4 4 13 12 25 (Route.bc part261) (Route.bc part276))
private theorem part278 : Route 6 11 28 17 17 50 17 :=
  (Route.split 6 11 14 14 8 9 9 8 25 25 17 part225 part277)
private theorem part279 : Route 6 22 28 34 34 33 34 :=
  (Route.bc (Route.split 6 28 11 11 17 17 17 17 17 17 33 (Route.bc part278) (Route.bc part278)))
private theorem part280 : Route 6 28 43 67 66 66 0 :=
  (Route.split 6 28 21 22 33 34 32 34 32 34 0 (Route.bc part257) (Route.bc part279))
private theorem part281 : Route 2 6 6 0 15 0 7 :=
  (Route.split 2 6 2 4 0 0 5 10 0 0 7 (Route.bc part38) (Route.bc part39))
private theorem part282 : Route 4 6 6 0 15 1 13 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 0 1 7 6 15 (Route.bc (Route.ab part281)) (Route.bc (Route.ab part153)))))
private theorem part283 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part137 part130)
private theorem part284 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 1 1 1 2 4 (Route.bc part283) (Route.bc part151)))
private theorem part285 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part151) (Route.bc part284)))
private theorem part286 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part78)
private theorem part287 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part286) (Route.bc part286)))
private theorem part288 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part286) (Route.bc part287))
private theorem part289 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part288)) (Route.bc (Route.ab (Route.bc part288))))))
private theorem part290 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part289)) (Route.bc (Route.ab part289)))
private theorem part291 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part3) (Route.bc part3))
private theorem part292 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part154))))
private theorem part293 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part290) (Route.bc part292))
private theorem part294 : Route 4 6 6 2 2 8 10 :=
  (Route.bc (Route.split 4 6 3 3 1 1 1 1 5 5 8 (Route.bc (Route.ab part293)) (Route.bc (Route.ab part293))))
private theorem part295 : Route 6 6 6 3 1 12 15 :=
  (Route.ab (Route.bc (Route.split 6 6 2 4 1 2 4 8 5 10 1 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part294)))))
private theorem part296 : Route 6 6 10 3 2 28 12 :=
  (Route.split 6 6 4 6 0 3 1 1 13 15 12 (Route.bc (Route.ab part282)) (Route.bc part295))
private theorem part297 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part298 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part297 part80)
private theorem part299 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part298)) (Route.bc (Route.ab part298))))
private theorem part300 : Route 2 4 6 0 9 6 1 :=
  (Route.split 2 4 2 4 0 0 3 6 2 4 1 (Route.bc (Route.ab part298)) (Route.bc part299))
private theorem part301 : Route 2 4 6 1 8 4 1 :=
  (Route.split 2 4 3 3 0 1 5 3 2 2 1 (Route.bc part138) (Route.bc part131))
private theorem part302 : Route 4 4 6 1 8 10 2 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 6 4 1 1 8 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part301)))))
private theorem part303 : Route 4 6 10 2 29 3 7 :=
  (Route.split 4 6 4 6 1 1 10 19 2 1 7 (Route.bc (Route.ab part302)) part143)
private theorem part304 : Route 6 8 10 4 6 27 14 :=
  (Route.bc (Route.split 6 10 4 4 2 2 3 3 7 7 27 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part303))))
private theorem part305 : Route 6 10 14 7 8 26 24 :=
  (Route.split 6 10 6 8 3 4 2 6 12 14 24 (Route.bc part296) (Route.bc part304))
private theorem part306 : Route 6 14 21 15 17 50 18 :=
  (Route.split 6 14 10 11 7 8 8 9 24 26 18 (Route.bc part305) (Route.bc part225))
private theorem part307 : Route 6 21 28 32 33 34 33 :=
  (Route.split 6 21 14 14 17 15 16 17 16 18 33 (Route.bc part256) (Route.bc part306))
private theorem part308 : Route 3 6 7 2 4 5 8 :=
  (Route.bc (Route.split 3 7 3 3 1 1 2 2 4 4 5 (Route.bc part133) (Route.bc part133)))
private theorem part309 : Route 6 6 7 3 3 13 15 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 2 1 5 8 8 7 3 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part206)))))
private theorem part310 : Route 6 6 14 6 5 27 12 :=
  (Route.split 6 6 7 7 3 3 3 2 13 14 12 part309 part181)
private theorem part311 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part99)) (Route.bc part140))
private theorem part312 : Route 3 6 8 2 4 9 6 :=
  (Route.split 3 6 4 4 1 1 1 3 5 4 6 (Route.bc part203) (Route.bc part156))
private theorem part313 : Route 3 6 14 2 6 18 6 :=
  (Route.split 3 6 6 8 0 2 2 4 9 9 6 (Route.bc part311) part312)
private theorem part314 : Route 1 3 6 0 3 5 0 :=
  (Route.split 1 3 3 3 0 0 0 3 3 2 0 (Route.bc part288) (Route.bc part14))
private theorem part315 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part137) (Route.bc part137))
private theorem part316 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part137) part315)
private theorem part317 : Route 3 3 6 0 3 11 2 :=
  (Route.ab (Route.bc (Route.split 3 6 1 2 0 0 5 6 0 2 3 (Route.bc (Route.ab part314)) (Route.bc (Route.ab part316)))))
private theorem part318 : Route 3 6 7 1 4 5 10 :=
  (Route.split 3 6 3 4 0 1 3 1 2 3 10 (Route.bc part317) (Route.bc part142))
private theorem part319 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part42)))
private theorem part320 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 3 3 0 0 1 0 5 6 3 (Route.bc part15) (Route.bc part319))
private theorem part321 : Route 3 6 7 1 2 6 10 :=
  (Route.split 3 6 3 4 0 1 1 1 3 3 10 (Route.bc part320) (Route.bc part142))
private theorem part322 : Route 3 6 14 2 6 11 9 :=
  (Route.split 3 6 7 7 1 1 4 2 5 6 9 part318 part321)
private theorem part323 : Route 6 6 14 4 4 29 15 :=
  (Route.ab (Route.bc (Route.split 6 14 3 3 2 2 18 11 6 9 4 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part322)))))
private theorem part324 : Route 6 12 14 10 9 23 27 :=
  (Route.bc (Route.split 6 14 6 6 6 4 5 4 12 15 23 (Route.bc part310) (Route.bc part323)))
private theorem part325 : Route 6 14 22 17 17 51 16 :=
  (Route.split 6 14 10 12 7 10 8 9 24 27 16 (Route.bc part305) (Route.bc part324))
private theorem part326 : Route 6 22 28 34 34 32 34 :=
  (Route.split 6 22 14 14 17 17 17 17 16 16 34 (Route.bc part325) (Route.bc part325))
private theorem part327 : Route 6 28 43 66 67 67 0 :=
  (Route.split 6 28 21 22 32 34 33 34 33 34 0 (Route.bc part307) (Route.bc part326))
private theorem part328 : Route 12 28 43 133 0 133 0 :=
  (Route.ab (Route.bc (Route.split 28 43 6 6 67 66 66 67 0 0 0 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part327)))))
private theorem part329 : Route 12 43 56 266 0 0 0 :=
  (Route.split 12 43 28 28 133 133 0 0 0 0 0 (Route.bc part328) (Route.bc part328))
theorem route_12_43_56 : Route 12 43 56 266 0 0 0 := part329
private theorem part330 : Route 2 3 3 2 3 0 0 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 1 0 0 0 0 3 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25)))))
private theorem part331 : Route 3 3 3 3 0 0 2 :=
  (Route.split 3 3 1 2 1 2 0 0 0 0 2 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part330)))
private theorem part332 : Route 3 3 5 3 0 6 0 :=
  (Route.split 3 3 2 3 0 3 0 0 4 2 0 (Route.bc (Route.ab part40)) (Route.bc part331))
private theorem part333 : Route 3 5 6 3 13 3 0 :=
  (Route.split 3 5 3 3 3 0 6 7 0 3 0 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part128)))
private theorem part334 : Route 5 6 7 3 13 1 13 :=
  (Route.split 5 6 3 4 3 0 3 10 0 1 13 (Route.bc (Route.ab part333)) (Route.bc (Route.ab part45)))
private theorem part335 : Route 5 6 8 0 20 2 16 :=
  (Route.split 5 6 4 4 0 0 10 10 1 1 16 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part45)))
private theorem part336 : Route 5 6 15 3 33 3 13 :=
  (Route.split 5 6 7 8 3 0 13 20 1 2 13 part334 part335)
private theorem part337 : Route 3 5 6 0 3 9 6 :=
  (Route.split 3 5 2 4 0 0 1 2 3 6 6 (Route.bc (Route.ab part28)) (Route.bc part29))
private theorem part338 : Route 3 6 6 3 3 4 6 :=
  (Route.bc (Route.split 3 6 2 4 1 2 1 2 2 4 4 (Route.bc (Route.ab part157)) (Route.bc part158)))
private theorem part339 : Route 3 6 10 3 5 9 6 :=
  (Route.split 3 6 4 6 0 3 2 3 5 4 6 (Route.bc part140) part338)
private theorem part340 : Route 3 6 15 3 8 15 6 :=
  (Route.split 3 6 5 10 0 3 3 5 6 9 6 (Route.bc part337) part339)
private theorem part341 : Route 6 6 15 6 5 30 12 :=
  (Route.ab (Route.bc (Route.split 6 15 3 3 3 3 15 15 6 6 5 (Route.bc (Route.ab part340)) (Route.bc (Route.ab part340)))))
private theorem part342 : Route 6 11 15 9 8 27 25 :=
  (Route.bc (Route.split 6 15 5 6 3 6 3 5 13 12 27 (Route.bc (Route.ab part336)) (Route.bc part341)))
private theorem part343 : Route 6 11 29 17 17 52 17 :=
  (Route.split 6 11 14 15 8 9 9 8 25 27 17 part225 part342)
private theorem part344 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 2 1 4 5 3 (Route.bc part75) (Route.bc part15))
private theorem part345 : Route 3 6 7 1 5 7 8 :=
  (Route.split 3 6 3 4 0 1 3 2 3 4 8 (Route.bc part344) (Route.bc part164))
private theorem part346 : Route 3 7 11 2 8 15 6 :=
  (Route.split 3 7 5 6 1 1 3 5 7 8 6 (Route.bc part70) (Route.bc part345))
private theorem part347 : Route 3 3 5 0 1 8 4 :=
  (Route.split 3 3 1 4 0 0 0 1 2 6 4 (Route.bc (Route.ab part91)) part101)
private theorem part348 : Route 3 3 11 1 2 16 3 :=
  (Route.split 3 3 5 6 0 1 1 1 8 8 3 part347 part102)
private theorem part349 : Route 3 4 11 1 3 16 4 :=
  (Route.split 3 4 5 6 1 0 1 2 7 9 4 part69 part140)
private theorem part350 : Route 3 7 11 2 5 15 7 :=
  (Route.bc (Route.split 3 11 3 4 1 1 2 3 3 4 15 (Route.bc part348) (Route.bc part349)))
private theorem part351 : Route 3 11 14 4 13 13 13 :=
  (Route.split 3 11 7 7 2 2 8 5 6 7 13 (Route.bc part346) (Route.bc part350))
private theorem part352 : Route 6 11 14 8 9 26 26 :=
  (Route.ab (Route.bc (Route.split 11 14 3 3 4 4 13 13 13 13 9 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part351)))))
private theorem part353 : Route 6 11 29 17 17 53 17 :=
  (Route.split 6 11 14 15 8 9 9 8 26 27 17 part352 part342)
private theorem part354 : Route 11 12 29 34 105 0 34 :=
  (Route.bc (Route.split 11 29 6 6 17 17 52 53 17 17 0 (Route.bc (Route.ab part343)) (Route.bc (Route.ab part353))))
private theorem part355 : Route 12 22 29 68 0 71 68 :=
  (Route.bc (Route.split 12 29 11 11 34 34 0 0 34 34 71 (Route.bc (Route.ab part354)) (Route.bc (Route.ab part354))))
private theorem part356 : Route 2 6 6 1 18 1 3 :=
  (Route.bc (Route.split 2 6 3 3 1 0 9 9 1 2 1 (Route.bc part178) (Route.bc part139)))
private theorem part357 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part80) (Route.bc (Route.ab part33)))
private theorem part358 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part80) (Route.ab part357))
private theorem part359 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab part38)) (Route.bc part358)))
private theorem part360 : Route 2 6 6 1 18 0 4 :=
  (Route.split 2 6 2 4 0 1 7 11 0 0 4 (Route.bc (Route.ab part38)) (Route.bc part359))
private theorem part361 : Route 4 6 6 2 17 1 7 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 1 0 3 4 17 (Route.bc (Route.ab part356)) (Route.bc (Route.ab part360)))))
private theorem part362 : Route 6 6 6 3 2 10 16 :=
  (Route.split 6 6 2 4 1 2 1 1 3 7 16 (Route.bc (Route.ab part356)) (Route.bc (Route.ab part361)))
private theorem part363 : Route 3 6 6 0 2 6 11 :=
  (Route.split 3 6 3 3 0 0 1 1 3 3 11 (Route.bc part320) (Route.bc part320))
private theorem part364 : Route 6 6 6 0 2 15 19 :=
  (Route.ab (Route.bc (Route.split 6 6 3 3 0 0 9 6 8 11 2 (Route.bc (Route.ab (Route.bc part311))) (Route.bc (Route.ab part363)))))
private theorem part365 : Route 6 6 8 1 3 18 18 :=
  (Route.split 6 6 2 6 1 0 1 2 3 15 18 (Route.bc (Route.ab part356)) part364)
private theorem part366 : Route 6 6 14 4 5 28 15 :=
  (Route.split 6 6 6 8 3 1 2 3 10 18 15 part362 part365)
private theorem part367 : Route 3 3 3 1 0 2 5 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 3 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part82))))
private theorem part368 : Route 3 3 7 1 1 5 5 :=
  (Route.split 3 3 3 4 1 0 0 1 2 3 5 part367 part43)
private theorem part369 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part15) part41)
private theorem part370 : Route 3 6 7 1 17 1 8 :=
  (Route.bc (Route.split 3 7 3 3 1 0 5 12 5 3 1 (Route.bc (Route.ab part368)) (Route.bc (Route.ab part369))))
private theorem part371 : Route 6 6 7 2 2 16 16 :=
  (Route.bc (Route.split 6 7 3 3 1 1 1 1 8 8 16 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part370))))
private theorem part372 : Route 6 6 14 5 4 30 13 :=
  (Route.split 6 6 7 7 3 2 2 2 14 16 13 part181 part371)
private theorem part373 : Route 6 12 14 9 58 0 28 :=
  (Route.bc (Route.split 6 14 6 6 4 5 28 30 15 13 0 (Route.bc (Route.ab part366)) (Route.bc (Route.ab part372))))
private theorem part374 : Route 12 12 14 18 0 49 56 :=
  (Route.bc (Route.split 12 14 6 6 9 9 0 0 28 28 49 (Route.bc (Route.ab part373)) (Route.bc (Route.ab part373))))
private theorem part375 : Route 6 6 7 0 3 18 18 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 0 0 9 9 9 9 3 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part239)))))
private theorem part376 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169)))))
private theorem part377 : Route 2 6 6 0 18 0 6 :=
  (Route.split 2 6 3 3 0 0 9 9 0 0 6 (Route.bc part376) (Route.bc part376))
private theorem part378 : Route 3 5 6 2 2 6 5 :=
  (Route.split 3 5 2 4 1 1 0 2 2 4 5 (Route.bc (Route.ab part110)) (Route.bc part111))
private theorem part379 : Route 5 6 6 3 15 1 9 :=
  (Route.bc (Route.split 5 6 3 3 2 1 6 9 5 4 1 (Route.bc (Route.ab part378)) (Route.bc (Route.ab part221))))
private theorem part380 : Route 6 6 7 3 1 15 15 :=
  (Route.split 6 6 2 5 0 3 0 1 6 9 15 (Route.bc (Route.ab part377)) (Route.bc (Route.ab part379)))
private theorem part381 : Route 6 7 12 3 4 33 15 :=
  (Route.split 6 7 6 6 0 3 3 1 18 15 15 (Route.bc part375) (Route.bc part380))
private theorem part382 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part289 part5)
private theorem part383 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part3)) (Route.bc part130))
private theorem part384 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 1 0 0 0 2 3 2 part383 part289)
private theorem part385 : Route 2 3 12 1 3 9 2 :=
  (Route.split 2 3 6 6 0 1 3 0 4 5 2 part382 part384)
private theorem part386 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part137)))
private theorem part387 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part8)
private theorem part388 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part78 part1)
private theorem part389 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part388)) (Route.bc (Route.ab part388))))
private theorem part390 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part387) (Route.bc part389))
private theorem part391 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part172)))
private theorem part392 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part390)) (Route.bc (Route.ab part391)))))
private theorem part393 : Route 3 4 6 1 13 1 3 :=
  (Route.split 3 4 2 4 0 1 4 9 1 0 3 (Route.bc (Route.ab part386)) part392)
private theorem part394 : Route 3 4 12 2 26 2 2 :=
  (Route.split 3 4 6 6 1 1 13 13 1 1 2 part393 part393)
private theorem part395 : Route 3 6 12 3 35 1 4 :=
  (Route.bc (Route.split 3 12 2 4 1 2 9 26 2 2 1 (Route.bc (Route.ab part385)) (Route.bc part394)))
private theorem part396 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part23)))
private theorem part397 : Route 3 4 4 0 0 4 8 :=
  (Route.split 3 4 2 2 0 0 0 0 2 2 8 (Route.bc (Route.ab part396)) (Route.bc (Route.ab part396)))
private theorem part398 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 1 0 1 0 4 8 3 (Route.bc part26) (Route.bc part397))
private theorem part399 : Route 4 6 7 1 21 1 9 :=
  (Route.bc (Route.split 4 7 3 3 1 0 12 9 3 6 1 (Route.bc (Route.ab part398)) (Route.bc (Route.ab part210))))
private theorem part400 : Route 4 6 12 1 37 2 9 :=
  (Route.split 4 6 5 7 0 1 16 21 1 1 9 (Route.bc part45) part399)
private theorem part401 : Route 6 7 12 4 3 34 13 :=
  (Route.bc (Route.split 6 12 3 4 3 1 1 2 4 9 34 (Route.bc (Route.ab part395)) (Route.bc (Route.ab part400))))
private theorem part402 : Route 7 12 12 7 67 0 28 :=
  (Route.bc (Route.split 7 12 6 6 3 4 33 34 15 13 0 (Route.bc (Route.ab part381)) (Route.bc (Route.ab part401))))
private theorem part403 : Route 4 6 6 0 18 2 10 :=
  (Route.bc (Route.split 4 6 3 3 0 0 9 9 5 5 2 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part140))))
private theorem part404 : Route 6 6 8 3 3 16 15 :=
  (Route.split 6 6 4 4 3 0 1 2 6 10 15 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part403)))
private theorem part405 : Route 3 4 6 0 9 10 1 :=
  (Route.split 3 4 3 3 0 0 3 6 6 4 1 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part101)))
private theorem part406 : Route 3 3 4 0 2 5 4 :=
  (Route.split 3 3 1 3 0 0 0 2 2 3 4 (Route.bc (Route.ab part91)) part75)
private theorem part407 : Route 3 4 6 1 8 8 1 :=
  (Route.split 3 4 3 3 0 1 5 3 4 4 1 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part26)))
private theorem part408 : Route 4 6 6 1 18 2 8 :=
  (Route.split 4 6 3 3 0 1 10 8 1 1 8 (Route.bc (Route.ab part405)) (Route.bc (Route.ab part407)))
private theorem part409 : Route 6 6 8 3 3 15 16 :=
  (Route.split 6 6 4 4 2 1 1 2 7 8 16 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part408)))
private theorem part410 : Route 6 8 12 6 31 31 0 :=
  (Route.split 6 8 6 6 3 3 16 15 15 16 0 (Route.bc (Route.ab part404)) (Route.bc (Route.ab part409)))
private theorem part411 : Route 8 12 12 12 62 0 25 :=
  (Route.split 8 12 6 6 6 6 31 31 0 0 25 (Route.bc (Route.ab part410)) (Route.bc (Route.ab part410)))
private theorem part412 : Route 12 12 15 19 0 53 55 :=
  (Route.split 12 12 7 8 7 12 0 0 28 25 55 (Route.bc (Route.ab part402)) (Route.bc (Route.ab part411)))
private theorem part413 : Route 12 12 29 37 0 102 37 :=
  (Route.split 12 12 14 15 18 19 0 0 49 53 37 part374 part412)
private theorem part414 : Route 12 23 29 71 0 68 71 :=
  (Route.bc (Route.split 12 29 11 12 34 37 0 0 34 37 68 (Route.bc (Route.ab part354)) (Route.bc part413)))
private theorem part415 : Route 12 29 45 139 0 139 0 :=
  (Route.split 12 29 22 23 68 71 0 0 68 71 0 (Route.bc part355) (Route.bc part414))
private theorem part416 : Route 12 45 58 278 0 0 0 :=
  (Route.split 12 45 29 29 139 139 0 0 0 0 0 (Route.bc part415) (Route.bc part415))
theorem route_12_45_58 : Route 12 45 58 278 0 0 0 := part416
private theorem part417 : Route 4 6 6 1 18 1 9 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 9 5 4 1 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part244))))
private theorem part418 : Route 6 6 7 2 2 15 17 :=
  (Route.split 6 6 3 4 1 1 1 1 6 9 17 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part417)))
private theorem part419 : Route 6 7 12 5 4 32 12 :=
  (Route.split 6 7 6 6 3 2 2 2 15 17 12 (Route.bc part181) (Route.bc part418))
private theorem part420 : Route 3 4 6 0 13 7 1 :=
  (Route.split 3 4 3 3 0 0 6 7 4 3 1 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part41)))
private theorem part421 : Route 3 6 8 1 23 2 6 :=
  (Route.split 3 6 3 5 0 1 9 14 1 1 6 (Route.bc (Route.ab part20)) (Route.bc part21))
private theorem part422 : Route 3 6 12 1 36 3 6 :=
  (Route.split 3 6 4 8 0 1 13 23 1 2 6 (Route.bc part420) part421)
private theorem part423 : Route 1 3 6 0 12 0 1 :=
  (Route.split 1 3 3 3 0 0 6 6 0 0 1 part17 part17)
private theorem part424 : Route 2 3 6 0 12 0 2 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 0 0 1 1 12 (Route.bc (Route.ab part423)) (Route.bc (Route.ab part423)))))
private theorem part425 : Route 2 3 12 0 21 2 2 :=
  (Route.split 2 3 6 6 0 0 9 12 2 0 2 part139 part424)
private theorem part426 : Route 2 3 12 1 15 1 2 :=
  (Route.split 2 3 6 6 1 0 6 9 1 0 2 part157 part99)
private theorem part427 : Route 2 6 12 1 36 1 4 :=
  (Route.bc (Route.split 2 12 3 3 0 1 21 15 2 2 1 (Route.bc part425) (Route.bc part426)))
private theorem part428 : Route 4 6 12 2 35 2 8 :=
  (Route.ab (Route.bc (Route.split 6 12 2 2 1 1 1 1 4 4 35 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part427)))))
private theorem part429 : Route 6 7 12 3 5 34 14 :=
  (Route.bc (Route.split 6 12 3 4 1 2 3 2 6 8 34 (Route.bc (Route.ab part422)) (Route.bc (Route.ab part428))))
private theorem part430 : Route 6 12 14 8 9 26 29 :=
  (Route.split 6 12 7 7 5 3 4 5 12 14 29 (Route.bc part419) (Route.bc part429))
private theorem part431 : Route 6 14 23 17 17 54 17 :=
  (Route.split 6 14 11 12 9 8 8 9 25 29 17 (Route.bc part277) (Route.bc part430))
private theorem part432 : Route 3 4 6 0 4 9 4 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 2 2 2 9 (Route.bc (Route.ab part139)) (Route.bc (Route.ab part139))))
private theorem part433 : Route 3 4 12 1 5 19 3 :=
  (Route.split 3 4 6 6 0 1 4 1 9 10 3 part432 part142)
private theorem part434 : Route 3 4 12 1 5 16 4 :=
  (Route.split 3 4 6 6 0 1 2 3 9 7 4 part140 part156)
private theorem part435 : Route 4 6 12 2 35 4 7 :=
  (Route.bc (Route.split 4 12 3 3 1 1 19 16 3 4 4 (Route.bc (Route.ab part433)) (Route.bc (Route.ab part434))))
private theorem part436 : Route 6 8 12 4 6 33 15 :=
  (Route.bc (Route.split 6 12 4 4 2 2 4 2 7 8 33 (Route.bc (Route.ab part435)) (Route.bc (Route.ab part428))))
private theorem part437 : Route 6 12 15 9 10 27 28 :=
  (Route.split 6 12 7 8 5 4 4 6 12 15 28 (Route.bc part419) (Route.bc part436))
private theorem part438 : Route 6 15 23 18 18 53 18 :=
  (Route.split 6 15 11 12 9 9 8 10 25 28 18 (Route.bc part342) (Route.bc part437))
private theorem part439 : Route 6 23 29 35 35 35 36 :=
  (Route.split 6 23 14 15 17 18 17 18 17 18 36 (Route.bc part431) (Route.bc part438))
private theorem part440 : Route 6 23 30 36 36 36 35 :=
  (Route.split 6 23 15 15 18 18 18 18 18 18 35 (Route.bc part438) (Route.bc part438))
private theorem part441 : Route 6 23 59 71 71 71 0 :=
  (Route.split 6 23 29 30 35 36 35 36 35 36 0 part439 part440)
private theorem part442 : Route 6 46 59 142 142 0 0 :=
  (Route.bc (Route.split 6 59 23 23 71 71 71 71 0 0 0 (Route.bc part441) (Route.bc part441)))
private theorem part443 : Route 12 46 59 284 0 0 0 :=
  (Route.ab (Route.bc (Route.split 46 59 6 6 142 142 0 0 0 0 0 (Route.bc (Route.ab part442)) (Route.bc (Route.ab part442)))))
theorem route_12_46_59 : Route 12 46 59 284 0 0 0 := part443
private theorem part444 : Route 4 6 11 2 32 2 8 :=
  (Route.bc (Route.split 4 11 3 3 1 1 16 16 4 4 2 (Route.bc (Route.ab part349)) (Route.bc (Route.ab part349))))
private theorem part445 : Route 2 3 8 1 9 1 2 :=
  (Route.split 2 3 2 6 0 1 3 6 0 1 2 (Route.bc part4) part157)
private theorem part446 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 2 8 0 1 3 9 0 1 2 (Route.bc part4) part445)
private theorem part447 : Route 2 3 11 1 14 1 2 :=
  (Route.split 2 3 1 10 0 1 2 12 0 1 2 (Route.bc (Route.ab part51)) part446)
private theorem part448 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 1 6 0 0 2 9 0 2 2 (Route.bc (Route.ab part13)) part139)
private theorem part449 : Route 2 3 8 0 13 2 2 :=
  (Route.split 2 3 1 7 0 0 2 11 0 2 2 (Route.bc (Route.ab part13)) part448)
private theorem part450 : Route 2 3 11 0 19 2 2 :=
  (Route.split 2 3 3 8 0 0 6 13 0 2 2 part42 part449)
private theorem part451 : Route 2 6 11 1 33 1 4 :=
  (Route.bc (Route.split 2 11 3 3 1 0 14 19 2 2 1 (Route.bc part447) (Route.bc part450)))
private theorem part452 : Route 3 6 11 2 32 2 5 :=
  (Route.split 3 6 5 6 1 1 14 18 1 1 5 (Route.bc part21) part125)
private theorem part453 : Route 5 6 11 3 31 3 9 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 1 2 1 2 4 5 31 (Route.bc (Route.ab part451)) (Route.bc (Route.ab part452)))))
private theorem part454 : Route 6 9 11 5 5 29 17 :=
  (Route.bc (Route.split 6 11 4 5 2 3 2 3 8 9 29 (Route.bc (Route.ab part444)) (Route.bc (Route.ab part453))))
private theorem part455 : Route 6 11 16 9 9 30 25 :=
  (Route.split 6 11 7 9 4 5 4 5 13 17 25 (Route.bc part261) (Route.bc part454))
private theorem part456 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part137 part137)
private theorem part457 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 4 1 2 1 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part456))))
private theorem part458 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part172) (Route.bc part172))
private theorem part459 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part172) part458)
private theorem part460 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 3 5 8 (Route.bc (Route.ab part457)) (Route.bc (Route.ab part459))))
private theorem part461 : Route 4 6 6 2 2 7 11 :=
  (Route.bc (Route.split 4 6 2 4 1 1 1 1 3 8 7 (Route.bc (Route.ab part457)) (Route.bc part460)))
private theorem part462 : Route 6 6 6 3 1 11 16 :=
  (Route.ab (Route.bc (Route.split 6 6 2 4 1 2 4 7 5 11 1 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part461)))))
private theorem part463 : Route 3 6 10 1 3 9 10 :=
  (Route.split 3 6 3 7 0 1 1 2 3 6 10 (Route.bc part320) part321)
private theorem part464 : Route 3 6 10 1 3 14 7 :=
  (Route.split 3 6 4 6 1 0 1 2 5 9 7 (Route.bc part203) (Route.bc part311))
private theorem part465 : Route 6 6 10 2 2 23 17 :=
  (Route.ab (Route.bc (Route.split 6 10 3 3 1 1 9 14 10 7 2 (Route.bc (Route.ab part463)) (Route.bc (Route.ab part464)))))
private theorem part466 : Route 6 6 16 5 3 34 14 :=
  (Route.split 6 6 6 10 3 2 1 2 11 23 14 part462 part465)
private theorem part467 : Route 3 6 8 1 4 9 8 :=
  (Route.split 3 6 4 4 1 0 2 2 4 5 8 (Route.bc part164) (Route.bc part140))
private theorem part468 : Route 6 6 8 2 3 18 16 :=
  (Route.ab (Route.bc (Route.split 6 8 3 3 1 1 9 9 8 8 3 (Route.bc (Route.ab part467)) (Route.bc (Route.ab part467)))))
private theorem part469 : Route 6 6 16 5 6 34 13 :=
  (Route.split 6 6 8 8 3 2 3 3 16 18 13 part404 part468)
private theorem part470 : Route 6 12 16 10 9 29 27 :=
  (Route.bc (Route.split 6 16 6 6 5 5 3 6 14 13 29 (Route.bc part466) (Route.bc part469)))
private theorem part471 : Route 6 16 23 19 18 52 20 :=
  (Route.split 6 16 11 12 9 10 9 9 25 27 20 (Route.bc part455) (Route.bc part470))
private theorem part472 : Route 6 23 30 36 35 37 35 :=
  (Route.split 6 23 14 16 17 19 17 18 17 20 35 (Route.bc part431) (Route.bc part471))
private theorem part473 : Route 3 6 7 1 3 8 8 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 2 3 5 8 (Route.bc (Route.ab part48)) (Route.bc part252)))
private theorem part474 : Route 3 7 12 2 6 16 7 :=
  (Route.split 3 7 6 6 1 1 3 3 8 8 7 (Route.bc part473) (Route.bc part473))
private theorem part475 : Route 3 8 10 2 6 13 8 :=
  (Route.bc (Route.split 3 10 4 4 1 1 3 3 4 4 13 (Route.bc part235) (Route.bc part235)))
private theorem part476 : Route 3 8 12 3 7 15 7 :=
  (Route.split 3 8 2 10 1 2 1 6 2 13 7 (Route.bc (Route.ab part445)) part475)
private theorem part477 : Route 3 12 15 5 13 14 13 :=
  (Route.split 3 12 7 8 2 3 6 7 7 7 13 (Route.bc part474) (Route.bc part476))
private theorem part478 : Route 3 7 12 2 8 17 6 :=
  (Route.split 3 7 6 6 1 1 3 5 9 8 6 (Route.bc part245) (Route.bc part345))
private theorem part479 : Route 1 3 4 0 5 0 2 :=
  (Route.split 1 3 2 2 0 0 3 2 0 0 2 (Route.bc part51) (Route.bc part13))
private theorem part480 : Route 3 4 12 1 3 18 4 :=
  (Route.split 3 4 1 11 0 1 0 3 2 16 4 (Route.bc (Route.ab part479)) part349)
private theorem part481 : Route 3 8 12 2 6 17 8 :=
  (Route.bc (Route.split 3 12 4 4 1 1 3 3 4 4 17 (Route.bc part480) (Route.bc part480)))
private theorem part482 : Route 3 12 15 4 14 14 15 :=
  (Route.split 3 12 7 8 2 2 8 6 6 8 15 (Route.bc part478) (Route.bc part481))
private theorem part483 : Route 6 12 15 9 9 28 28 :=
  (Route.ab (Route.bc (Route.split 12 15 3 3 5 4 14 14 13 15 9 (Route.bc (Route.ab part477)) (Route.bc (Route.ab part482)))))
private theorem part484 : Route 1 3 6 0 7 0 2 :=
  (Route.split 1 3 3 3 0 0 4 3 0 0 2 part91 part14)
private theorem part485 : Route 3 3 6 1 1 6 4 :=
  (Route.split 3 3 3 3 0 1 1 0 3 3 4 part15 part92)
private theorem part486 : Route 3 4 6 1 1 6 6 :=
  (Route.bc (Route.split 3 6 1 3 0 1 0 1 2 4 6 (Route.bc (Route.ab part484)) (Route.bc part485)))
private theorem part487 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part47 part47)
private theorem part488 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part13) (Route.bc part13))
private theorem part489 : Route 3 4 4 1 5 3 3 :=
  (Route.split 3 4 2 2 0 1 4 1 1 2 3 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part131)))
private theorem part490 : Route 3 4 5 1 5 5 3 :=
  (Route.split 3 4 1 4 0 1 0 5 2 3 3 (Route.bc (Route.ab part488)) part489)
private theorem part491 : Route 3 4 6 1 5 7 3 :=
  (Route.split 3 4 1 5 0 1 0 5 2 5 3 (Route.bc (Route.ab part488)) part490)
private theorem part492 : Route 3 4 7 1 5 9 3 :=
  (Route.split 3 4 1 6 0 1 0 5 2 7 3 (Route.bc (Route.ab part488)) part491)
private theorem part493 : Route 3 4 8 1 5 11 3 :=
  (Route.split 3 4 1 7 0 1 0 5 2 9 3 (Route.bc (Route.ab part488)) part492)
private theorem part494 : Route 3 6 8 1 5 11 6 :=
  (Route.bc (Route.split 3 8 2 4 0 1 0 5 3 3 11 (Route.bc (Route.ab part487)) (Route.bc part493)))
private theorem part495 : Route 3 6 12 2 6 17 5 :=
  (Route.split 3 6 4 8 1 1 1 5 6 11 5 (Route.bc part486) part494)
private theorem part496 : Route 3 4 9 1 3 10 5 :=
  (Route.split 3 4 4 5 1 0 1 2 4 6 5 part155 part29)
private theorem part497 : Route 2 3 4 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part479)) (Route.bc (Route.ab part479)))))
private theorem part498 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part270) (Route.bc part4))
private theorem part499 : Route 3 4 4 0 1 5 7 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 1 4 3 5 (Route.bc (Route.ab part497)) (Route.bc (Route.ab part498))))
private theorem part500 : Route 3 4 8 1 2 12 4 :=
  (Route.split 3 4 4 4 1 0 1 1 5 7 4 (Route.bc part155) (Route.bc part499))
private theorem part501 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part52)) part15)
private theorem part502 : Route 1 3 5 0 6 0 2 :=
  (Route.split 1 3 2 3 0 0 2 4 0 0 2 (Route.bc part13) part91)
private theorem part503 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 1 4 0 1 2 3 0 1 2 (Route.bc (Route.ab part51)) part131)
private theorem part504 : Route 3 3 5 1 1 5 4 :=
  (Route.bc (Route.split 3 5 1 2 0 1 0 1 2 2 5 (Route.bc (Route.ab part502)) (Route.bc (Route.ab part503))))
private theorem part505 : Route 3 5 5 1 2 5 7 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 1 3 4 5 (Route.bc (Route.ab part28)) (Route.bc part504)))
private theorem part506 : Route 3 5 8 1 3 12 5 :=
  (Route.split 3 5 3 5 0 1 1 2 5 7 5 (Route.bc part501) (Route.bc part505))
private theorem part507 : Route 3 8 9 2 5 9 11 :=
  (Route.split 3 8 4 5 1 1 2 3 4 5 11 (Route.bc part500) (Route.bc part506))
private theorem part508 : Route 3 9 12 3 8 16 8 :=
  (Route.split 3 9 4 8 1 2 3 5 5 11 8 (Route.bc part496) (Route.bc part507))
private theorem part509 : Route 3 12 15 5 14 13 14 :=
  (Route.split 3 12 6 9 2 3 6 8 5 8 14 (Route.bc part495) (Route.bc part508))
private theorem part510 : Route 3 3 6 0 2 9 4 :=
  (Route.split 3 3 2 4 0 0 1 1 3 6 4 (Route.bc (Route.ab part230)) part101)
private theorem part511 : Route 3 6 7 1 4 8 8 :=
  (Route.split 3 6 3 4 0 1 2 2 4 4 8 (Route.bc part510) (Route.bc part164))
private theorem part512 : Route 3 7 12 2 7 16 7 :=
  (Route.split 3 7 6 6 1 1 3 4 8 8 7 (Route.bc part473) (Route.bc part511))
private theorem part513 : Route 3 12 15 5 14 14 13 :=
  (Route.split 3 12 7 8 2 3 7 7 7 7 13 (Route.bc part512) (Route.bc part476))
private theorem part514 : Route 6 12 15 10 9 27 27 :=
  (Route.ab (Route.bc (Route.split 12 15 3 3 5 5 13 14 14 13 9 (Route.bc (Route.ab part509)) (Route.bc (Route.ab part513)))))
private theorem part515 : Route 6 15 24 19 18 55 18 :=
  (Route.split 6 15 12 12 9 10 9 9 28 27 18 (Route.bc part483) (Route.bc part514))
private theorem part516 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part297 part137)
private theorem part517 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part516) (Route.bc part516)))
private theorem part518 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part33 part80)
private theorem part519 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 1 4 0 1 0 1 1 2 1 (Route.bc (Route.ab part2)) part518)
private theorem part520 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 1 1 2 3 (Route.bc part519) (Route.bc part516)))
private theorem part521 : Route 2 4 10 1 4 7 3 :=
  (Route.split 2 4 5 5 1 0 2 2 3 4 3 part520 part517)
private theorem part522 : Route 2 4 15 1 6 11 3 :=
  (Route.split 2 4 5 10 0 1 2 4 4 7 3 part517 part521)
private theorem part523 : Route 2 8 15 2 12 10 6 :=
  (Route.bc (Route.split 2 15 4 4 1 1 6 6 3 3 10 (Route.bc part522) (Route.bc part522)))
private theorem part524 : Route 2 12 15 3 18 9 9 :=
  (Route.bc (Route.split 2 15 4 8 1 2 6 12 3 6 9 (Route.bc part522) (Route.bc part523)))
private theorem part525 : Route 4 12 15 6 15 18 18 :=
  (Route.ab (Route.bc (Route.split 12 15 2 2 3 3 9 9 9 9 15 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part524)))))
private theorem part526 : Route 6 12 15 9 12 27 27 :=
  (Route.ab (Route.bc (Route.split 12 15 2 4 3 6 9 18 9 18 12 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part525)))))
private theorem part527 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part528 : Route 1 2 4 0 4 2 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 2 2 0 0 2 (Route.bc part527) (Route.bc part527)))
private theorem part529 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part130)))
private theorem part530 : Route 2 4 4 1 6 0 3 :=
  (Route.split 2 4 1 3 0 1 2 4 0 0 3 (Route.bc (Route.ab part528)) (Route.bc part529))
private theorem part531 : Route 2 4 6 1 9 5 0 :=
  (Route.split 2 4 2 4 0 1 3 6 2 3 0 (Route.bc (Route.ab part298)) (Route.bc part530))
private theorem part532 : Route 4 4 6 1 9 12 0 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 0 5 7 0 0 9 (Route.bc (Route.ab part531)) (Route.bc (Route.ab part39)))))
private theorem part533 : Route 4 6 6 1 19 0 9 :=
  (Route.split 4 6 2 4 0 1 7 12 0 0 9 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part532)))
private theorem part534 : Route 6 6 8 2 1 17 18 :=
  (Route.split 6 6 4 4 1 1 0 1 9 8 18 (Route.bc (Route.ab part533)) (Route.bc (Route.ab part143)))
private theorem part535 : Route 6 8 12 5 4 33 14 :=
  (Route.split 6 8 6 6 3 2 3 1 15 18 14 (Route.bc part404) (Route.bc part534))
private theorem part536 : Route 6 12 15 9 7 27 29 :=
  (Route.split 6 12 7 8 4 5 3 4 13 14 29 (Route.bc part401) (Route.bc part535))
private theorem part537 : Route 6 15 24 18 19 56 18 :=
  (Route.split 6 15 12 12 9 9 12 7 27 29 18 (Route.bc part526) (Route.bc part536))
private theorem part538 : Route 6 24 30 37 37 36 37 :=
  (Route.split 6 24 15 15 19 18 18 19 18 18 37 (Route.bc part515) (Route.bc part537))
private theorem part539 : Route 6 30 47 73 72 72 0 :=
  (Route.split 6 30 23 24 36 37 35 37 35 37 0 (Route.bc part472) (Route.bc part538))
private theorem part540 : Route 6 11 30 18 16 54 16 :=
  (Route.split 6 11 15 15 9 9 8 8 27 27 16 part342 part342)
private theorem part541 : Route 6 6 14 4 3 30 15 :=
  (Route.split 6 6 4 10 2 2 1 2 7 23 15 (Route.bc (Route.ab part361)) part465)
private theorem part542 : Route 2 3 11 1 12 2 2 :=
  (Route.split 2 3 5 6 0 1 6 6 1 1 2 part28 part157)
private theorem part543 : Route 2 3 16 1 18 3 2 :=
  (Route.split 2 3 5 11 0 1 6 12 1 2 2 part28 part542)
private theorem part544 : Route 2 6 16 2 36 2 4 :=
  (Route.bc (Route.split 2 16 3 3 1 1 18 18 2 2 2 (Route.bc part543) (Route.bc part543)))
private theorem part545 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part151) (Route.bc part151)))
private theorem part546 : Route 4 6 6 1 13 1 12 :=
  (Route.bc (Route.split 4 6 2 4 0 1 5 8 4 8 1 (Route.bc (Route.ab part545)) (Route.bc (Route.ab part460))))
private theorem part547 : Route 4 6 10 2 22 1 11 :=
  (Route.split 4 6 4 6 1 1 9 13 0 1 11 (Route.bc part532) part546)
private theorem part548 : Route 4 6 16 3 35 2 10 :=
  (Route.split 4 6 6 10 1 2 13 22 1 1 10 part546 part547)
private theorem part549 : Route 6 6 16 5 4 33 14 :=
  (Route.bc (Route.split 6 16 2 4 2 3 2 2 4 10 33 (Route.bc (Route.ab part544)) (Route.bc (Route.ab part548))))
private theorem part550 : Route 6 6 30 9 7 63 10 :=
  (Route.split 6 6 14 16 4 5 3 4 30 33 10 part541 part549)
private theorem part551 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part516 part516)
private theorem part552 : Route 2 6 10 1 6 7 5 :=
  (Route.bc (Route.split 2 10 2 4 0 1 2 4 2 3 7 (Route.bc part551) (Route.bc part521)))
private theorem part553 : Route 4 6 10 2 5 14 10 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 1 1 7 7 5 5 5 (Route.bc (Route.ab part552)) (Route.bc (Route.ab part552)))))
private theorem part554 : Route 6 6 10 3 4 21 15 :=
  (Route.ab (Route.bc (Route.split 6 10 2 4 1 2 7 14 5 10 4 (Route.bc (Route.ab part552)) (Route.bc (Route.ab part553)))))
private theorem part555 : Route 6 6 20 6 8 42 12 :=
  (Route.split 6 6 10 10 3 3 4 4 21 21 12 part554 part554)
private theorem part556 : Route 6 6 30 9 12 63 9 :=
  (Route.split 6 6 10 20 3 6 4 8 21 42 9 part554 part555)
private theorem part557 : Route 6 12 30 18 19 54 19 :=
  (Route.bc (Route.split 6 30 6 6 9 9 7 12 10 9 54 (Route.bc part550) (Route.bc part556)))
private theorem part558 : Route 6 23 30 36 35 36 35 :=
  (Route.bc (Route.split 6 30 11 12 18 18 16 19 16 19 36 (Route.bc part540) (Route.bc part557)))
private theorem part559 : Route 6 24 30 36 38 36 38 :=
  (Route.split 6 24 15 15 18 18 19 19 18 18 38 (Route.bc part537) (Route.bc part537))
private theorem part560 : Route 6 30 47 72 73 73 0 :=
  (Route.split 6 30 23 24 36 36 35 38 35 38 0 (Route.bc part558) (Route.bc part559))
private theorem part561 : Route 12 30 47 145 0 145 0 :=
  (Route.ab (Route.bc (Route.split 30 47 6 6 73 72 72 73 0 0 0 (Route.bc (Route.ab part539)) (Route.bc (Route.ab part560)))))
private theorem part562 : Route 12 47 60 290 0 0 0 :=
  (Route.split 12 47 30 30 145 145 0 0 0 0 0 (Route.bc part561) (Route.bc part561))
theorem route_12_47_60 : Route 12 47 60 290 0 0 0 := part562
private theorem part563 : Route 6 12 30 18 18 55 19 :=
  (Route.split 6 12 14 16 8 10 9 9 26 29 19 part430 part470)
private theorem part564 : Route 6 12 31 19 19 56 18 :=
  (Route.split 6 12 15 16 9 10 10 9 27 29 18 part437 part470)
private theorem part565 : Route 6 12 61 37 37 111 0 :=
  (Route.split 6 12 30 31 18 19 18 19 55 56 0 part563 part564)
private theorem part566 : Route 6 24 61 74 74 74 0 :=
  (Route.bc (Route.split 6 61 12 12 37 37 37 37 0 0 74 (Route.bc part565) (Route.bc part565)))
private theorem part567 : Route 12 24 61 148 0 148 0 :=
  (Route.ab (Route.bc (Route.split 24 61 6 6 74 74 74 74 0 0 0 (Route.bc (Route.ab part566)) (Route.bc (Route.ab part566)))))
private theorem part568 : Route 12 48 61 296 0 0 0 :=
  (Route.bc (Route.split 12 61 24 24 148 148 0 0 0 0 0 (Route.bc part567) (Route.bc part567)))
theorem route_12_48_61 : Route 12 48 61 296 0 0 0 := part568
private theorem part569 : Route 2 6 12 1 36 9 0 :=
  (Route.split 2 6 6 6 0 1 18 18 5 4 0 (Route.bc part176) (Route.bc part360))
private theorem part570 : Route 4 6 12 2 35 18 0 :=
  (Route.ab (Route.bc (Route.split 6 12 2 2 1 1 9 9 0 0 35 (Route.bc (Route.ab part569)) (Route.bc (Route.ab part569)))))
private theorem part571 : Route 6 8 12 4 36 33 0 :=
  (Route.bc (Route.split 6 12 4 4 2 2 18 18 0 0 33 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part570))))
private theorem part572 : Route 4 6 12 3 34 16 0 :=
  (Route.split 4 6 6 6 1 2 18 16 8 8 0 (Route.bc part408) (Route.bc part165))
private theorem part573 : Route 6 8 12 5 34 32 0 :=
  (Route.bc (Route.split 6 12 4 4 3 2 16 18 0 0 32 (Route.bc (Route.ab part572)) (Route.bc (Route.ab part570))))
private theorem part574 : Route 6 12 16 9 70 0 28 :=
  (Route.split 6 12 8 8 4 5 36 34 0 0 28 (Route.bc part571) (Route.bc part573))
private theorem part575 : Route 12 12 16 18 0 61 56 :=
  (Route.bc (Route.split 12 16 6 6 9 9 0 0 28 28 61 (Route.bc (Route.ab part574)) (Route.bc (Route.ab part574))))
private theorem part576 : Route 12 12 31 37 0 114 37 :=
  (Route.split 12 12 15 16 19 18 0 0 53 61 37 part412 part575)
private theorem part577 : Route 12 24 31 74 0 77 74 :=
  (Route.bc (Route.split 12 31 12 12 37 37 0 0 37 37 77 (Route.bc part576) (Route.bc part576)))
private theorem part578 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part84 part298)
private theorem part579 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 1 6 0 1 0 1 1 4 1 (Route.bc (Route.ab part2)) part283)
private theorem part580 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part578) (Route.bc part579)))
private theorem part581 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part528) (Route.bc part528))
private theorem part582 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part174)))))
private theorem part583 : Route 4 4 4 0 2 6 8 :=
  (Route.split 4 4 2 2 0 0 1 1 3 3 8 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part174)))
private theorem part584 : Route 4 4 7 0 3 11 8 :=
  (Route.split 4 4 3 4 0 0 1 2 5 6 8 (Route.bc (Route.ab part582)) part583)
private theorem part585 : Route 4 6 7 1 16 2 11 :=
  (Route.bc (Route.split 4 7 2 4 1 0 5 11 3 8 2 (Route.bc (Route.ab part580)) (Route.bc (Route.ab part584))))
private theorem part586 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part578) (Route.bc part578)))
private theorem part587 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part58)))
private theorem part588 : Route 1 2 4 0 5 2 0 :=
  (Route.split 1 2 2 2 0 0 3 2 1 1 0 (Route.bc part587) (Route.bc part2))
private theorem part589 : Route 2 3 4 0 5 5 0 :=
  (Route.bc (Route.split 2 4 1 2 0 0 2 3 0 0 5 (Route.bc (Route.ab part588)) (Route.bc part172)))
private theorem part590 : Route 3 4 4 1 8 0 4 :=
  (Route.split 3 4 2 2 0 1 5 3 0 0 4 (Route.bc (Route.ab part589)) (Route.bc (Route.ab part529)))
private theorem part591 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part458)) (Route.bc (Route.ab part299))))
private theorem part592 : Route 4 4 7 1 1 10 8 :=
  (Route.split 4 4 3 4 1 0 0 1 4 6 8 (Route.bc (Route.ab part590)) part591)
private theorem part593 : Route 4 6 7 1 16 1 12 :=
  (Route.bc (Route.split 4 7 2 4 0 1 6 10 4 8 1 (Route.bc (Route.ab part586)) (Route.bc (Route.ab part592))))
private theorem part594 : Route 6 7 8 2 3 23 15 :=
  (Route.split 6 7 4 4 1 1 2 1 11 12 15 (Route.bc (Route.ab part585)) (Route.bc (Route.ab part593)))
private theorem part595 : Route 6 7 13 4 5 36 13 :=
  (Route.split 6 7 5 8 2 2 2 3 13 23 13 (Route.bc (Route.ab part31)) part594)
private theorem part596 : Route 4 6 6 0 18 1 11 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 0 1 6 5 18 (Route.bc (Route.ab part377)) (Route.bc (Route.ab part176)))))
private theorem part597 : Route 6 6 8 3 2 17 15 :=
  (Route.split 6 6 4 4 3 0 1 1 6 11 15 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part596)))
private theorem part598 : Route 6 7 8 2 2 18 20 :=
  (Route.split 6 7 4 4 1 1 1 1 9 9 20 (Route.bc (Route.ab part399)) (Route.bc (Route.ab part399)))
private theorem part599 : Route 6 8 13 5 4 35 15 :=
  (Route.split 6 8 6 7 3 2 2 2 15 20 15 (Route.bc part597) (Route.bc part598))
private theorem part600 : Route 6 13 15 9 9 28 31 :=
  (Route.split 6 13 7 8 4 5 5 4 13 15 31 (Route.bc part595) (Route.bc part599))
private theorem part601 : Route 12 13 15 18 0 56 62 :=
  (Route.ab (Route.bc (Route.split 13 15 6 6 9 9 28 28 31 31 0 (Route.bc (Route.ab part600)) (Route.bc (Route.ab part600)))))
private theorem part602 : Route 6 12 16 10 67 0 27 :=
  (Route.split 6 12 8 8 4 6 36 31 0 0 27 (Route.bc part571) (Route.bc part410))
private theorem part603 : Route 2 3 6 1 8 4 0 :=
  (Route.split 2 3 3 3 0 1 5 3 2 2 0 (Route.bc part271) (Route.bc part10))
private theorem part604 : Route 3 4 6 1 10 8 0 :=
  (Route.bc (Route.split 3 6 2 2 1 0 4 6 0 0 8 (Route.bc (Route.ab part603)) (Route.bc (Route.ab part376))))
private theorem part605 : Route 3 6 8 1 20 1 8 :=
  (Route.split 3 6 4 4 0 1 10 10 1 0 8 (Route.bc part44) (Route.bc part604))
private theorem part606 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 1 0 0 0 1 2 1 part33 part297)
private theorem part607 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part297 part297)
private theorem part608 : Route 2 4 4 1 0 3 3 :=
  (Route.split 2 4 2 2 1 0 0 0 1 2 3 (Route.bc part606) (Route.bc part607))
private theorem part609 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part607)) (Route.bc (Route.ab part607))))
private theorem part610 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part609)) (Route.bc (Route.ab part174)))
private theorem part611 : Route 4 4 6 1 10 11 0 :=
  (Route.split 4 4 2 4 1 0 3 7 3 8 0 (Route.bc (Route.ab part608)) (Route.bc (Route.ab part610)))
private theorem part612 : Route 4 6 8 2 19 2 9 :=
  (Route.split 4 6 4 4 1 1 8 11 2 0 9 (Route.bc part302) (Route.bc (Route.ab part611)))
private theorem part613 : Route 6 7 8 3 3 18 17 :=
  (Route.bc (Route.split 6 8 3 4 1 2 1 2 8 9 18 (Route.bc (Route.ab part605)) (Route.bc (Route.ab part612))))
private theorem part614 : Route 6 7 16 6 6 36 14 :=
  (Route.split 6 7 8 8 3 3 3 3 18 18 14 part613 part613)
private theorem part615 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part42 part154)
private theorem part616 : Route 2 6 7 1 22 1 3 :=
  (Route.bc (Route.split 2 7 3 3 0 1 11 11 2 1 1 (Route.bc part448) (Route.bc part615)))
private theorem part617 : Route 4 6 7 2 21 2 6 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 1 1 3 3 21 (Route.bc (Route.ab part616)) (Route.bc (Route.ab part616)))))
private theorem part618 : Route 2 4 6 0 14 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 7 0 0 5 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part38))))
private theorem part619 : Route 4 4 6 0 10 14 0 :=
  (Route.bc (Route.split 4 6 2 2 0 0 5 5 0 0 14 (Route.bc (Route.ab part618)) (Route.bc (Route.ab part618))))
private theorem part620 : Route 4 6 7 0 23 1 10 :=
  (Route.split 4 6 3 4 0 0 9 14 1 0 10 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part619)))
private theorem part621 : Route 6 7 8 2 3 16 21 :=
  (Route.split 6 7 4 4 2 0 2 1 6 10 21 (Route.bc (Route.ab part617)) (Route.bc (Route.ab part620)))
private theorem part622 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part80) (Route.bc part80))
private theorem part623 : Route 2 2 4 0 2 6 0 :=
  (Route.bc (Route.split 2 4 1 1 0 0 1 1 0 0 6 (Route.bc (Route.ab part389)) (Route.bc (Route.ab part389))))
private theorem part624 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part622)) (Route.bc (Route.ab part623)))
private theorem part625 : Route 4 4 4 0 1 5 10 :=
  (Route.split 4 4 2 2 0 0 0 1 3 2 10 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part624)))
private theorem part626 : Route 4 4 6 1 8 13 0 :=
  (Route.split 4 4 2 4 1 0 3 5 3 10 0 (Route.bc (Route.ab part608)) (Route.bc (Route.ab part625)))
private theorem part627 : Route 4 6 7 2 21 1 7 :=
  (Route.split 4 6 3 4 1 1 8 13 1 0 7 (Route.bc (Route.ab part407)) (Route.bc (Route.ab part626)))
private theorem part628 : Route 6 7 8 4 3 13 19 :=
  (Route.split 6 7 4 4 2 2 2 1 6 7 19 (Route.bc (Route.ab part617)) (Route.bc (Route.ab part627)))
private theorem part629 : Route 6 7 16 6 6 29 17 :=
  (Route.split 6 7 8 8 2 4 3 3 16 13 17 part621 part628)
private theorem part630 : Route 7 12 16 12 65 0 31 :=
  (Route.bc (Route.split 7 16 6 6 6 6 36 29 14 17 0 (Route.bc (Route.ab part614)) (Route.bc (Route.ab part629))))
private theorem part631 : Route 12 13 16 22 0 55 58 :=
  (Route.bc (Route.split 12 16 6 7 10 12 0 0 27 31 55 (Route.bc (Route.ab part602)) (Route.bc (Route.ab part630))))
private theorem part632 : Route 12 13 31 40 0 111 40 :=
  (Route.split 12 13 15 16 18 22 0 0 56 55 40 part601 part631)
private theorem part633 : Route 12 25 31 77 0 74 77 :=
  (Route.bc (Route.split 12 31 12 13 37 40 0 0 37 40 74 (Route.bc part576) (Route.bc part632)))
private theorem part634 : Route 12 31 49 151 0 151 0 :=
  (Route.split 12 31 24 25 74 77 0 0 74 77 0 (Route.bc part577) (Route.bc part633))
private theorem part635 : Route 12 49 62 302 0 0 0 :=
  (Route.split 12 49 31 31 151 151 0 0 0 0 0 (Route.bc part634) (Route.bc part634))
theorem route_12_49_62 : Route 12 49 62 302 0 0 0 := part635
private theorem part636 : Route 2 2 11 0 2 9 2 :=
  (Route.split 2 2 5 6 0 0 1 1 4 5 2 part516 part151)
private theorem part637 : Route 2 4 11 1 4 8 3 :=
  (Route.split 2 4 5 6 0 1 2 2 4 4 3 part517 part284)
private theorem part638 : Route 2 6 11 1 6 8 5 :=
  (Route.bc (Route.split 2 11 2 4 0 1 2 4 2 3 8 (Route.bc part636) (Route.bc part637)))
private theorem part639 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part3)
private theorem part640 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part639)) (Route.bc (Route.ab part639))))
private theorem part641 : Route 2 3 5 0 0 5 3 :=
  (Route.bc (Route.split 2 5 1 2 0 0 0 0 1 2 5 (Route.bc (Route.ab part639)) (Route.bc part640)))
private theorem part642 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part84) part5)
private theorem part643 : Route 2 3 10 0 3 8 3 :=
  (Route.split 2 3 5 5 0 0 0 3 5 3 3 part641 part642)
private theorem part644 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 1 4 0 1 0 3 1 1 2 (Route.bc (Route.ab part3)) part131)
private theorem part645 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 1 5 0 1 0 3 1 2 2 (Route.bc (Route.ab part3)) part644)
private theorem part646 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 1 6 0 1 0 3 1 3 2 (Route.bc (Route.ab part3)) part645)
private theorem part647 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 1 7 0 1 0 3 1 4 2 (Route.bc (Route.ab part3)) part646)
private theorem part648 : Route 2 3 9 1 3 6 2 :=
  (Route.split 2 3 1 8 0 1 0 3 1 5 2 (Route.bc (Route.ab part3)) part647)
private theorem part649 : Route 2 3 10 1 3 7 2 :=
  (Route.split 2 3 1 9 0 1 0 3 1 6 2 (Route.bc (Route.ab part3)) part648)
private theorem part650 : Route 2 3 11 1 3 8 2 :=
  (Route.split 2 3 1 10 0 1 0 3 1 7 2 (Route.bc (Route.ab part3)) part649)
private theorem part651 : Route 2 3 21 1 6 16 2 :=
  (Route.split 2 3 10 11 0 1 3 3 8 8 2 part643 part650)
private theorem part652 : Route 2 6 21 2 12 15 4 :=
  (Route.bc (Route.split 2 21 3 3 1 1 6 6 2 2 15 (Route.bc part651) (Route.bc part651)))
private theorem part653 : Route 2 6 32 3 18 23 3 :=
  (Route.split 2 6 11 21 1 2 6 12 8 15 3 part638 part652)
private theorem part654 : Route 4 6 32 6 15 46 6 :=
  (Route.ab (Route.bc (Route.split 6 32 2 2 3 3 23 23 3 3 15 (Route.bc (Route.ab part653)) (Route.bc (Route.ab part653)))))
private theorem part655 : Route 6 6 32 9 12 69 9 :=
  (Route.ab (Route.bc (Route.split 6 32 2 4 3 6 23 46 3 6 12 (Route.bc (Route.ab part653)) (Route.bc (Route.ab part654)))))
private theorem part656 : Route 6 6 32 10 6 68 9 :=
  (Route.split 6 6 16 16 5 5 3 3 34 34 9 part466 part466)
private theorem part657 : Route 6 12 32 19 18 59 18 :=
  (Route.bc (Route.split 6 32 6 6 9 10 12 6 9 9 59 (Route.bc part655) (Route.bc part656)))
private theorem part658 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part12 (Route.ab part12))
private theorem part659 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part658) (Route.bc part658)))
private theorem part660 : Route 2 5 6 1 12 5 0 :=
  (Route.bc (Route.split 2 6 1 4 0 1 3 9 0 0 5 (Route.bc (Route.ab part659)) (Route.bc part531)))
private theorem part661 : Route 1 5 6 0 15 3 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 6 9 0 0 3 (Route.bc part659) (Route.bc part169)))
private theorem part662 : Route 5 5 6 1 12 14 1 :=
  (Route.bc (Route.split 5 6 1 4 0 1 3 9 0 1 14 (Route.bc (Route.ab part661)) (Route.bc (Route.ab part30))))
private theorem part663 : Route 5 6 7 2 19 1 11 :=
  (Route.split 5 6 2 5 1 1 5 14 0 1 11 (Route.bc (Route.ab part660)) (Route.bc (Route.ab part662)))
private theorem part664 : Route 2 2 9 0 2 7 2 :=
  (Route.split 2 2 4 5 0 0 1 1 3 4 2 part298 part516)
private theorem part665 : Route 2 5 9 1 5 6 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 2 3 2 2 6 (Route.bc part664) (Route.bc part648)))
private theorem part666 : Route 2 7 9 1 7 6 6 :=
  (Route.bc (Route.split 2 9 2 5 0 1 2 5 2 4 6 (Route.bc part664) (Route.bc part665)))
private theorem part667 : Route 4 7 9 2 6 12 12 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 1 6 6 6 6 6 (Route.bc (Route.ab part666)) (Route.bc (Route.ab part666)))))
private theorem part668 : Route 6 7 9 3 5 18 18 :=
  (Route.ab (Route.bc (Route.split 7 9 2 4 1 2 6 12 6 12 5 (Route.bc (Route.ab part666)) (Route.bc (Route.ab part667)))))
private theorem part669 : Route 6 7 14 5 6 29 16 :=
  (Route.split 6 7 5 9 2 3 1 5 11 18 16 (Route.bc (Route.ab part663)) part668)
private theorem part670 : Route 6 13 14 9 9 25 31 :=
  (Route.bc (Route.split 6 14 6 7 4 5 3 6 15 16 25 (Route.bc part541) (Route.bc part669)))
private theorem part671 : Route 4 6 9 2 20 2 10 :=
  (Route.bc (Route.split 4 9 3 3 1 1 10 10 5 5 2 (Route.bc (Route.ab part496)) (Route.bc (Route.ab part496))))
private theorem part672 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 5 3 3 5 1 (Route.bc (Route.ab (Route.bc part15))) (Route.bc (Route.ab part15)))
private theorem part673 : Route 3 3 6 0 6 8 2 :=
  (Route.split 3 3 3 3 0 0 3 3 4 4 2 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part75)))
private theorem part674 : Route 3 6 6 0 14 3 8 :=
  (Route.split 3 6 3 3 0 0 6 8 2 1 8 (Route.bc part673) (Route.bc part672))
private theorem part675 : Route 3 6 9 0 22 4 8 :=
  (Route.split 3 6 3 6 0 0 8 14 1 3 8 (Route.bc part672) part674)
private theorem part676 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 2 5 0 1 3 6 0 0 2 (Route.bc part4) part110)
private theorem part677 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 2 7 0 1 3 9 0 0 2 (Route.bc part4) part676)
private theorem part678 : Route 3 4 9 2 0 11 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 0 0 2 2 11 (Route.bc (Route.ab part677)) (Route.bc (Route.ab part677))))
private theorem part679 : Route 3 6 9 3 0 10 6 :=
  (Route.bc (Route.split 3 9 2 4 1 2 0 0 2 4 10 (Route.bc (Route.ab part677)) (Route.bc part678)))
private theorem part680 : Route 3 6 9 0 3 9 11 :=
  (Route.split 3 6 3 6 0 0 1 2 3 6 11 (Route.bc part320) part363)
private theorem part681 : Route 6 6 9 3 0 19 17 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 0 10 9 6 11 0 (Route.bc (Route.ab part679)) (Route.bc (Route.ab part680)))))
private theorem part682 : Route 6 9 9 3 4 19 25 :=
  (Route.bc (Route.split 6 9 3 6 0 3 4 0 8 17 19 (Route.bc (Route.ab part675)) (Route.bc part681)))
private theorem part683 : Route 6 9 13 5 6 35 17 :=
  (Route.split 6 9 4 9 2 3 2 4 10 25 17 (Route.bc (Route.ab part671)) (Route.bc part682))
private theorem part684 : Route 6 13 18 10 12 34 30 :=
  (Route.split 6 13 9 9 5 5 6 6 17 17 30 (Route.bc part683) (Route.bc part683))
private theorem part685 : Route 6 13 32 19 21 59 21 :=
  (Route.split 6 13 14 18 9 10 9 12 25 34 21 part670 part684)
private theorem part686 : Route 6 25 32 38 39 40 39 :=
  (Route.bc (Route.split 6 32 12 13 19 19 18 21 18 21 40 (Route.bc part657) (Route.bc part685)))
private theorem part687 : Route 5 6 8 2 18 2 13 :=
  (Route.split 5 6 4 4 1 1 9 9 1 1 13 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30)))
private theorem part688 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part607 part298)
private theorem part689 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part2 part55)
private theorem part690 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part689)) (Route.bc part519)))
private theorem part691 : Route 2 3 6 1 2 4 2 :=
  (Route.split 2 3 1 5 0 1 0 2 1 3 2 (Route.bc (Route.ab part3)) part690)
private theorem part692 : Route 2 3 7 1 2 5 2 :=
  (Route.split 2 3 1 6 0 1 0 2 1 4 2 (Route.bc (Route.ab part3)) part691)
private theorem part693 : Route 2 3 8 1 2 6 2 :=
  (Route.split 2 3 1 7 0 1 0 2 1 5 2 (Route.bc (Route.ab part3)) part692)
private theorem part694 : Route 2 5 8 1 3 6 4 :=
  (Route.bc (Route.split 2 8 2 3 0 1 1 2 2 2 6 (Route.bc part688) (Route.bc part693)))
private theorem part695 : Route 2 7 8 1 4 6 6 :=
  (Route.bc (Route.split 2 8 2 5 0 1 1 3 2 4 6 (Route.bc part688) (Route.bc part694)))
private theorem part696 : Route 1 1 4 0 2 3 0 :=
  (Route.split 1 1 2 2 0 0 1 1 2 1 0 part58 part1)
private theorem part697 : Route 1 2 4 0 4 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 2 2 0 0 3 (Route.bc part696) (Route.bc part696)))
private theorem part698 : Route 1 2 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 2 1 0 0 3 (Route.bc part696) (Route.bc part388)))
private theorem part699 : Route 1 4 4 0 7 0 3 :=
  (Route.split 1 4 2 2 0 0 4 3 0 0 3 (Route.bc part697) (Route.bc part698))
private theorem part700 : Route 1 2 6 0 6 0 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 0 1 part3 part3)
private theorem part701 : Route 1 4 6 0 12 0 2 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 1 1 0 (Route.bc part700) (Route.bc part700)))
private theorem part702 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part622)) (Route.bc (Route.ab part518))))
private theorem part703 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part172)) part702)
private theorem part704 : Route 3 4 6 1 11 1 4 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 0 1 2 2 11 (Route.bc (Route.ab part701)) (Route.bc (Route.ab part703)))))
private theorem part705 : Route 4 4 6 1 1 11 6 :=
  (Route.bc (Route.split 4 6 1 3 0 1 0 1 2 4 11 (Route.bc (Route.ab part701)) (Route.bc (Route.ab part704))))
private theorem part706 : Route 4 4 7 1 1 14 6 :=
  (Route.split 4 4 1 6 0 1 0 1 3 11 6 (Route.bc (Route.ab part699)) part705)
private theorem part707 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part84)))
private theorem part708 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part707)) (Route.bc (Route.ab part154)))
private theorem part709 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part458)) (Route.bc (Route.ab part708)))
private theorem part710 : Route 4 4 7 1 2 14 5 :=
  (Route.split 4 4 2 5 0 1 1 1 4 10 5 (Route.bc (Route.ab part299)) part709)
private theorem part711 : Route 4 7 8 2 3 11 13 :=
  (Route.split 4 7 4 4 1 1 1 2 6 5 13 (Route.bc part706) (Route.bc part710))
private theorem part712 : Route 6 7 8 3 2 17 19 :=
  (Route.ab (Route.bc (Route.split 7 8 2 4 1 2 6 11 6 13 2 (Route.bc (Route.ab part695)) (Route.bc (Route.ab part711)))))
private theorem part713 : Route 6 8 12 5 4 32 15 :=
  (Route.split 6 8 5 7 2 3 2 2 13 19 15 (Route.bc (Route.ab part687)) (Route.bc part712))
private theorem part714 : Route 6 6 8 2 2 18 17 :=
  (Route.split 6 6 4 4 1 1 1 1 9 9 17 (Route.bc (Route.ab part417)) (Route.bc (Route.ab part417)))
private theorem part715 : Route 6 8 12 4 5 33 16 :=
  (Route.split 6 8 6 6 2 2 3 2 16 17 16 (Route.bc part468) (Route.bc part714))
private theorem part716 : Route 6 12 16 9 9 31 28 :=
  (Route.split 6 12 8 8 5 4 4 5 15 16 28 (Route.bc part713) (Route.bc part715))
private theorem part717 : Route 6 12 32 19 18 60 18 :=
  (Route.split 6 12 16 16 10 9 9 9 29 31 18 part470 part716)
private theorem part718 : Route 1 2 8 0 7 1 1 :=
  (Route.split 1 2 3 5 0 0 3 4 0 1 1 part3 part689)
private theorem part719 : Route 2 3 8 0 2 7 3 :=
  (Route.bc (Route.split 2 8 1 2 0 0 1 1 1 2 7 (Route.bc (Route.ab part718)) (Route.bc part688)))
private theorem part720 : Route 2 8 8 1 5 6 7 :=
  (Route.bc (Route.split 2 8 3 5 0 1 2 3 3 4 6 (Route.bc part719) (Route.bc part694)))
private theorem part721 : Route 1 2 4 0 5 0 1 :=
  (Route.split 1 2 2 2 0 0 3 2 0 0 1 part587 part2)
private theorem part722 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part723 : Route 1 2 8 0 9 0 1 :=
  (Route.split 1 2 4 4 0 0 5 4 0 0 1 part721 part722)
private theorem part724 : Route 1 2 8 0 8 0 1 :=
  (Route.split 1 2 4 4 0 0 4 4 0 0 1 part722 part722)
private theorem part725 : Route 1 4 8 0 17 0 2 :=
  (Route.bc (Route.split 1 8 2 2 0 0 9 8 1 1 0 (Route.bc part723) (Route.bc part724)))
private theorem part726 : Route 3 4 8 1 16 1 4 :=
  (Route.split 3 4 2 6 0 1 5 11 0 1 4 (Route.bc (Route.ab part589)) part704)
private theorem part727 : Route 4 4 8 1 1 16 6 :=
  (Route.bc (Route.split 4 8 1 3 0 1 0 1 2 4 16 (Route.bc (Route.ab part725)) (Route.bc (Route.ab part726))))
private theorem part728 : Route 1 4 4 0 6 0 3 :=
  (Route.split 1 4 2 2 0 0 3 3 0 0 3 (Route.bc part698) (Route.bc part698))
private theorem part729 : Route 4 4 4 1 1 5 8 :=
  (Route.bc (Route.split 4 4 1 3 0 1 0 1 3 5 5 (Route.bc (Route.ab part728)) (Route.bc (Route.ab part708))))
private theorem part730 : Route 4 4 6 1 2 12 5 :=
  (Route.split 4 4 2 4 0 1 1 1 4 8 5 (Route.bc (Route.ab part299)) (Route.bc part729))
private theorem part731 : Route 4 4 8 1 3 16 5 :=
  (Route.split 4 4 2 6 0 1 1 2 4 12 5 (Route.bc (Route.ab part299)) part730)
private theorem part732 : Route 4 8 8 2 4 11 15 :=
  (Route.split 4 8 4 4 1 1 1 3 6 5 15 (Route.bc part727) (Route.bc part731))
private theorem part733 : Route 6 8 8 3 3 17 22 :=
  (Route.ab (Route.bc (Route.split 8 8 2 4 1 2 6 11 7 15 3 (Route.bc (Route.ab part720)) (Route.bc (Route.ab part732)))))
private theorem part734 : Route 6 8 13 5 5 35 15 :=
  (Route.split 6 8 5 8 2 3 2 3 13 22 15 (Route.bc (Route.ab part687)) (Route.bc part733))
private theorem part735 : Route 6 13 16 10 9 30 30 :=
  (Route.split 6 13 8 8 5 5 4 5 15 15 30 (Route.bc part599) (Route.bc part734))
private theorem part736 : Route 2 3 11 1 15 0 2 :=
  (Route.split 2 3 2 9 0 1 3 12 0 0 2 (Route.bc part4) part677)
private theorem part737 : Route 2 3 13 1 18 0 2 :=
  (Route.split 2 3 2 11 0 1 3 15 0 0 2 (Route.bc part4) part736)
private theorem part738 : Route 3 5 6 1 4 6 6 :=
  (Route.split 3 5 2 4 0 1 2 2 2 4 6 (Route.bc (Route.ab part109)) (Route.bc part111))
private theorem part739 : Route 3 6 13 2 9 17 5 :=
  (Route.split 3 6 5 8 1 1 4 5 6 11 5 (Route.bc part738) part494)
private theorem part740 : Route 3 8 13 3 9 16 7 :=
  (Route.bc (Route.split 3 13 2 6 1 2 0 9 2 5 16 (Route.bc (Route.ab part737)) (Route.bc part739)))
private theorem part741 : Route 1 3 6 0 10 1 1 :=
  (Route.split 1 3 3 3 0 0 6 4 0 1 1 part17 part262)
private theorem part742 : Route 3 6 8 1 4 8 9 :=
  (Route.split 3 6 1 7 0 1 1 3 1 7 9 (Route.bc (Route.ab part741)) part245)
private theorem part743 : Route 2 3 8 0 9 2 3 :=
  (Route.split 2 3 3 5 0 0 3 6 1 1 3 part5 part28)
private theorem part744 : Route 1 3 5 0 8 1 1 :=
  (Route.split 1 3 2 3 0 0 4 4 0 1 1 (Route.bc part16) part262)
private theorem part745 : Route 3 5 8 1 4 8 7 :=
  (Route.split 3 5 1 7 0 1 1 3 1 7 7 (Route.bc (Route.ab part744)) part70)
private theorem part746 : Route 3 7 8 1 6 8 10 :=
  (Route.bc (Route.split 3 8 2 5 0 1 2 4 3 7 8 (Route.bc (Route.ab part743)) (Route.bc part745)))
private theorem part747 : Route 3 8 13 2 10 19 7 :=
  (Route.split 3 8 6 7 1 1 4 6 9 10 7 (Route.bc part742) (Route.bc part746))
private theorem part748 : Route 6 8 13 5 7 35 14 :=
  (Route.ab (Route.bc (Route.split 8 13 3 3 3 2 16 19 7 7 7 (Route.bc (Route.ab part740)) (Route.bc (Route.ab part747)))))
private theorem part749 : Route 6 13 16 10 11 29 30 :=
  (Route.split 6 13 8 8 5 5 4 7 15 14 30 (Route.bc part599) (Route.bc part748))
private theorem part750 : Route 6 13 32 20 20 59 20 :=
  (Route.split 6 13 16 16 10 10 9 11 30 29 20 part735 part749)
private theorem part751 : Route 6 25 32 39 38 40 38 :=
  (Route.bc (Route.split 6 32 12 13 19 20 18 20 18 20 40 (Route.bc part717) (Route.bc part750)))
private theorem part752 : Route 12 25 32 77 0 80 77 :=
  (Route.ab (Route.bc (Route.split 25 32 6 6 38 39 40 40 39 38 0 (Route.bc (Route.ab part686)) (Route.bc (Route.ab part751)))))
private theorem part753 : Route 3 3 6 1 1 10 2 :=
  (Route.split 3 3 1 5 0 1 0 1 2 8 2 (Route.bc (Route.ab part14)) part83)
private theorem part754 : Route 3 3 7 1 1 12 2 :=
  (Route.split 3 3 1 6 0 1 0 1 2 10 2 (Route.bc (Route.ab part14)) part753)
private theorem part755 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 0 1 6 7 3 (Route.bc part319) part41)
private theorem part756 : Route 3 6 7 1 2 12 5 :=
  (Route.bc (Route.split 3 7 3 3 1 0 1 1 2 3 12 (Route.bc part754) (Route.bc part755)))
private theorem part757 : Route 3 3 6 0 1 5 6 :=
  (Route.split 3 3 3 3 0 0 0 1 3 2 6 part319 part19)
private theorem part758 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part388) (Route.bc part388)))
private theorem part759 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part758)) (Route.bc (Route.ab part622))))
private theorem part760 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 1 3 0 1 0 1 2 4 3 (Route.bc (Route.ab part488)) (Route.bc part26)))
private theorem part761 : Route 3 4 6 1 3 4 6 :=
  (Route.split 3 4 2 4 0 1 2 1 1 3 6 (Route.bc (Route.ab part759)) part760)
private theorem part762 : Route 3 6 7 1 4 12 4 :=
  (Route.split 3 6 3 4 0 1 1 3 6 6 4 (Route.bc part757) (Route.bc part761))
private theorem part763 : Route 3 7 10 2 5 7 11 :=
  (Route.split 3 7 4 6 1 1 1 4 3 4 11 (Route.bc part398) (Route.bc part762))
private theorem part764 : Route 3 7 16 3 7 12 10 :=
  (Route.split 3 7 6 10 1 2 2 5 5 7 10 (Route.bc part756) part763)
private theorem part765 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10)))
private theorem part766 : Route 3 4 7 3 1 6 3 :=
  (Route.split 3 4 3 4 2 1 0 1 2 4 3 (Route.bc part765) part155)
private theorem part767 : Route 3 6 7 3 2 6 6 :=
  (Route.bc (Route.split 3 7 2 4 0 3 1 1 3 3 6 (Route.bc (Route.ab part48)) (Route.bc part766)))
private theorem part768 : Route 3 7 8 3 3 9 6 :=
  (Route.split 3 7 2 6 0 3 1 2 3 6 6 (Route.bc (Route.ab part48)) (Route.bc part767))
private theorem part769 : Route 3 7 10 3 4 12 6 :=
  (Route.split 3 7 2 8 0 3 1 3 3 9 6 (Route.bc (Route.ab part48)) part768)
private theorem part770 : Route 3 7 12 3 5 15 6 :=
  (Route.split 3 7 2 10 0 3 1 4 3 12 6 (Route.bc (Route.ab part48)) part769)
private theorem part771 : Route 3 7 14 3 6 18 6 :=
  (Route.split 3 7 2 12 0 3 1 5 3 15 6 (Route.bc (Route.ab part48)) part770)
private theorem part772 : Route 3 7 16 3 7 21 6 :=
  (Route.split 3 7 2 14 0 3 1 6 3 18 6 (Route.bc (Route.ab part48)) part771)
private theorem part773 : Route 6 7 16 6 4 33 16 :=
  (Route.ab (Route.bc (Route.split 7 16 3 3 3 3 12 21 10 6 4 (Route.bc (Route.ab part764)) (Route.bc (Route.ab part772)))))
private theorem part774 : Route 6 13 16 11 10 28 29 :=
  (Route.bc (Route.split 6 16 6 7 5 6 6 4 13 16 28 (Route.bc part469) (Route.bc part773)))
private theorem part775 : Route 6 13 32 21 19 58 19 :=
  (Route.split 6 13 16 16 10 11 9 10 30 28 19 part735 part774)
private theorem part776 : Route 12 13 32 40 0 117 40 :=
  (Route.ab (Route.bc (Route.split 13 32 6 6 21 19 58 59 19 21 0 (Route.bc (Route.ab part775)) (Route.bc (Route.ab part685)))))
private theorem part777 : Route 12 26 32 80 0 77 80 :=
  (Route.bc (Route.split 12 32 13 13 40 40 0 0 40 40 77 (Route.bc part776) (Route.bc part776)))
private theorem part778 : Route 12 32 51 157 0 157 0 :=
  (Route.split 12 32 25 26 77 80 0 0 77 80 0 (Route.bc part752) (Route.bc part777))
private theorem part779 : Route 12 51 64 314 0 0 0 :=
  (Route.split 12 51 32 32 157 157 0 0 0 0 0 (Route.bc part778) (Route.bc part778))
theorem route_12_51_64 : Route 12 51 64 314 0 0 0 := part779
private theorem part780 : Route 6 6 16 4 3 33 16 :=
  (Route.split 6 6 8 8 2 2 2 1 16 17 16 part147 part534)
private theorem part781 : Route 3 6 7 1 1 9 8 :=
  (Route.split 3 6 2 5 0 1 0 1 3 6 8 (Route.bc (Route.ab part99)) (Route.bc part103))
private theorem part782 : Route 3 7 11 2 5 13 8 :=
  (Route.split 3 7 5 6 1 1 4 1 5 8 8 (Route.bc part77) (Route.bc part781))
private theorem part783 : Route 3 7 16 3 9 18 7 :=
  (Route.split 3 7 5 11 1 2 4 5 5 13 7 (Route.bc part77) part782)
private theorem part784 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part13) part14)
private theorem part785 : Route 3 5 7 1 3 11 4 :=
  (Route.split 3 5 1 6 0 1 0 3 2 9 4 (Route.bc (Route.ab part784)) part221)
private theorem part786 : Route 3 7 8 1 5 7 11 :=
  (Route.split 3 7 3 5 0 1 2 3 3 4 11 (Route.bc part369) (Route.bc part785))
private theorem part787 : Route 3 7 16 2 10 14 10 :=
  (Route.split 3 7 8 8 1 1 5 5 7 7 10 part786 part786)
private theorem part788 : Route 6 7 16 5 7 32 17 :=
  (Route.ab (Route.bc (Route.split 7 16 3 3 3 2 18 14 7 10 7 (Route.bc (Route.ab part783)) (Route.bc (Route.ab part787)))))
private theorem part789 : Route 6 13 16 9 10 28 33 :=
  (Route.bc (Route.split 6 16 6 7 4 5 3 7 16 17 28 (Route.bc part780) (Route.bc part788)))
private theorem part790 : Route 3 7 13 2 7 17 7 :=
  (Route.split 3 7 2 11 0 2 1 6 3 14 7 (Route.bc (Route.ab part48)) part240)
private theorem part791 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part47 part28)
private theorem part792 : Route 3 7 7 2 4 7 8 :=
  (Route.bc (Route.split 3 7 2 5 0 2 1 3 3 5 7 (Route.bc (Route.ab part48)) (Route.bc part238)))
private theorem part793 : Route 3 7 9 2 5 11 7 :=
  (Route.split 3 7 2 7 0 2 1 4 3 8 7 (Route.bc (Route.ab part48)) (Route.bc part792))
private theorem part794 : Route 3 9 9 3 5 9 10 :=
  (Route.split 3 9 2 7 1 2 0 5 2 7 10 (Route.bc (Route.ab part677)) (Route.bc part793))
private theorem part795 : Route 3 9 11 3 6 13 9 :=
  (Route.split 3 9 2 9 0 3 1 5 3 10 9 (Route.bc (Route.ab part791)) (Route.bc part794))
private theorem part796 : Route 3 9 13 3 7 16 9 :=
  (Route.split 3 9 2 11 0 3 1 6 3 13 9 (Route.bc (Route.ab part791)) part795)
private theorem part797 : Route 3 13 16 5 14 16 14 :=
  (Route.split 3 13 7 9 2 3 7 7 7 9 14 (Route.bc part790) (Route.bc part796))
private theorem part798 : Route 6 13 16 10 9 32 28 :=
  (Route.ab (Route.bc (Route.split 13 16 3 3 5 5 16 16 14 14 9 (Route.bc (Route.ab part797)) (Route.bc (Route.ab part797)))))
private theorem part799 : Route 12 13 16 19 0 60 61 :=
  (Route.ab (Route.bc (Route.split 13 16 6 6 9 10 28 32 33 28 0 (Route.bc (Route.ab part789)) (Route.bc (Route.ab part798)))))
private theorem part800 : Route 6 13 17 10 11 32 30 :=
  (Route.split 6 13 8 9 5 5 5 6 15 17 30 (Route.bc part734) (Route.bc part683))
private theorem part801 : Route 1 3 9 0 11 0 2 :=
  (Route.split 1 3 4 5 0 0 5 6 0 0 2 part479 part502)
private theorem part802 : Route 3 5 9 1 3 10 7 :=
  (Route.bc (Route.split 3 9 1 4 0 1 0 3 2 5 10 (Route.bc (Route.ab part801)) (Route.bc part496)))
private theorem part803 : Route 3 8 9 2 6 9 10 :=
  (Route.bc (Route.split 3 9 4 4 1 1 3 3 5 5 9 (Route.bc part496) (Route.bc part496)))
private theorem part804 : Route 3 9 13 3 9 17 8 :=
  (Route.split 3 9 5 8 1 2 3 6 7 10 8 (Route.bc part802) (Route.bc part803))
private theorem part805 : Route 6 9 13 6 6 34 16 :=
  (Route.ab (Route.bc (Route.split 9 13 3 3 3 3 17 17 8 8 6 (Route.bc (Route.ab part804)) (Route.bc (Route.ab part804)))))
private theorem part806 : Route 6 13 17 11 10 31 29 :=
  (Route.split 6 13 8 9 5 6 4 6 15 16 29 (Route.bc part599) (Route.bc part805))
private theorem part807 : Route 12 13 17 21 0 63 59 :=
  (Route.ab (Route.bc (Route.split 13 17 6 6 10 11 32 31 30 29 0 (Route.bc (Route.ab part800)) (Route.bc (Route.ab part806)))))
private theorem part808 : Route 12 13 33 40 0 123 40 :=
  (Route.split 12 13 16 17 19 21 0 0 60 63 40 part799 part807)
private theorem part809 : Route 12 26 33 80 0 83 80 :=
  (Route.bc (Route.split 12 33 13 13 40 40 0 0 40 40 83 (Route.bc part808) (Route.bc part808)))
private theorem part810 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part80) part173)
private theorem part811 : Route 2 4 6 0 11 5 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 4 0 1 5 (Route.bc (Route.ab part38)) (Route.bc part810)))
private theorem part812 : Route 2 6 8 1 19 2 4 :=
  (Route.split 2 6 4 4 0 1 11 8 1 1 4 (Route.bc part811) (Route.bc part301))
private theorem part813 : Route 2 6 8 0 20 0 7 :=
  (Route.split 2 6 4 4 0 0 10 10 0 0 7 (Route.bc part39) (Route.bc part39))
private theorem part814 : Route 4 6 8 1 19 2 11 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 1 0 2 0 4 7 19 (Route.bc (Route.ab part812)) (Route.bc (Route.ab part813)))))
private theorem part815 : Route 6 8 9 3 4 24 17 :=
  (Route.split 6 8 4 5 1 2 2 2 11 13 17 (Route.bc (Route.ab part814)) (Route.bc (Route.ab part687)))
private theorem part816 : Route 6 8 14 5 6 37 15 :=
  (Route.split 6 8 5 9 2 3 2 4 13 24 15 (Route.bc (Route.ab part687)) part815)
private theorem part817 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part688) (Route.bc part688)))
private theorem part818 : Route 2 4 8 1 2 6 3 :=
  (Route.split 2 4 1 7 0 1 0 2 1 5 3 (Route.bc (Route.ab part722)) part580)
private theorem part819 : Route 2 8 8 1 4 6 7 :=
  (Route.bc (Route.split 2 8 4 4 0 1 2 2 4 3 6 (Route.bc part817) (Route.bc part818)))
private theorem part820 : Route 2 4 8 0 18 1 3 :=
  (Route.split 2 4 4 4 0 0 8 10 1 0 3 part174 part391)
private theorem part821 : Route 4 6 8 2 2 16 7 :=
  (Route.split 4 6 4 4 1 1 1 1 8 8 7 (Route.bc part460) (Route.bc part460))
private theorem part822 : Route 4 8 8 2 3 10 16 :=
  (Route.split 4 8 2 6 0 2 1 2 3 7 16 (Route.bc (Route.ab part820)) (Route.bc part821))
private theorem part823 : Route 6 8 8 3 2 16 23 :=
  (Route.ab (Route.bc (Route.split 8 8 2 4 1 2 6 10 7 16 2 (Route.bc (Route.ab part819)) (Route.bc (Route.ab part822)))))
private theorem part824 : Route 6 8 14 6 5 38 13 :=
  (Route.split 6 8 6 8 3 3 3 2 15 23 13 (Route.bc part404) (Route.bc part823))
private theorem part825 : Route 8 12 14 11 75 0 28 :=
  (Route.bc (Route.split 8 14 6 6 5 6 37 38 15 13 0 (Route.bc (Route.ab part816)) (Route.bc (Route.ab part824))))
private theorem part826 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc part659) (Route.bc part659)))
private theorem part827 : Route 3 4 6 1 11 7 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 3 4 0 0 11 (Route.bc (Route.ab part826)) (Route.bc (Route.ab part359)))))
private theorem part828 : Route 3 6 7 1 19 1 7 :=
  (Route.split 3 6 3 4 0 1 8 11 1 0 7 (Route.bc part672) (Route.bc part827))
private theorem part829 : Route 3 3 7 1 1 10 3 :=
  (Route.split 3 3 1 6 0 1 0 1 2 8 3 (Route.bc (Route.ab part91)) part102)
private theorem part830 : Route 3 6 7 1 22 1 6 :=
  (Route.bc (Route.split 3 7 3 3 1 0 10 12 3 3 1 (Route.bc (Route.ab part829)) (Route.bc (Route.ab part369))))
private theorem part831 : Route 3 7 12 2 41 13 0 :=
  (Route.split 3 7 6 6 1 1 19 22 7 6 0 (Route.bc part828) (Route.bc part830))
private theorem part832 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part12)
private theorem part833 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part832) (Route.bc part832)))
private theorem part834 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part832) (Route.bc part833)))
private theorem part835 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part833) (Route.bc part834))
private theorem part836 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part516)) (Route.bc part28)))
private theorem part837 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part835)) (Route.bc (Route.ab part836)))))
private theorem part838 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part12 part527)
private theorem part839 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part838) (Route.bc part838)))
private theorem part840 : Route 1 3 7 0 9 4 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 3 6 0 0 4 (Route.bc part838) (Route.bc part839)))
private theorem part841 : Route 1 5 7 0 15 4 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 6 9 0 0 4 (Route.bc part839) (Route.bc part840)))
private theorem part842 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part297)) part4)
private theorem part843 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part137)) (Route.bc part10))
private theorem part844 : Route 2 5 5 1 10 0 4 :=
  (Route.split 2 5 2 3 0 1 5 5 0 0 4 (Route.bc part842) (Route.bc part843))
private theorem part845 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 2 5 0 1 4 10 2 4 0 (Route.bc (Route.ab part516)) (Route.bc part844))
private theorem part846 : Route 3 5 7 1 14 10 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 4 6 0 0 14 (Route.bc (Route.ab part841)) (Route.bc (Route.ab part845)))))
private theorem part847 : Route 3 5 12 1 24 18 0 :=
  (Route.split 3 5 5 7 0 1 10 14 8 10 0 (Route.bc part837) part846)
private theorem part848 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part516)) (Route.bc (Route.ab part516))))
private theorem part849 : Route 2 5 8 1 16 7 0 :=
  (Route.split 2 5 3 5 0 1 6 10 3 4 0 (Route.bc part28) (Route.bc part844))
private theorem part850 : Route 2 5 12 1 24 11 0 :=
  (Route.split 2 5 4 8 0 1 8 16 4 7 0 (Route.bc part848) part849)
private theorem part851 : Route 4 5 12 2 23 22 0 :=
  (Route.ab (Route.bc (Route.split 5 12 2 2 1 1 11 11 0 0 23 (Route.bc (Route.ab part850)) (Route.bc (Route.ab part850)))))
private theorem part852 : Route 5 7 12 3 40 22 0 :=
  (Route.bc (Route.split 5 12 3 4 1 2 18 22 0 0 22 (Route.bc (Route.ab part847)) (Route.bc (Route.ab part851))))
private theorem part853 : Route 7 8 12 5 35 38 0 :=
  (Route.bc (Route.split 7 12 3 5 2 3 13 22 0 0 38 (Route.bc (Route.ab part831)) (Route.bc (Route.ab part852))))
private theorem part854 : Route 8 12 14 10 76 0 30 :=
  (Route.split 8 12 7 7 5 5 38 38 0 0 30 (Route.bc (Route.ab part853)) (Route.bc (Route.ab part853)))
private theorem part855 : Route 12 14 16 21 0 58 65 :=
  (Route.split 12 14 8 8 11 10 0 0 28 30 65 (Route.bc (Route.ab part825)) (Route.bc (Route.ab part854)))
private theorem part856 : Route 2 7 8 1 4 7 5 :=
  (Route.split 2 7 4 4 0 1 2 2 4 3 5 (Route.bc part586) (Route.bc part580))
private theorem part857 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part269 part2)
private theorem part858 : Route 1 2 7 0 6 1 1 :=
  (Route.split 1 2 3 4 0 0 3 3 0 1 1 part3 part857)
private theorem part859 : Route 2 7 9 1 5 8 5 :=
  (Route.split 2 7 1 8 0 1 1 4 1 7 5 (Route.bc (Route.ab part858)) part856)
private theorem part860 : Route 2 7 17 2 9 15 4 :=
  (Route.split 2 7 8 9 1 1 4 5 7 8 4 part856 part859)
private theorem part861 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part458)) part709)
private theorem part862 : Route 4 7 8 2 2 10 14 :=
  (Route.split 4 7 4 4 1 1 1 1 5 5 14 (Route.bc part861) (Route.bc part861))
private theorem part863 : Route 3 4 5 0 6 3 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 3 3 3 3 3 (Route.bc (Route.ab part642)) (Route.bc (Route.ab part642))))
private theorem part864 : Route 4 4 5 1 1 5 9 :=
  (Route.split 4 4 2 3 0 1 1 0 2 3 9 (Route.bc (Route.ab part624)) (Route.bc (Route.ab part392)))
private theorem part865 : Route 4 5 7 1 4 15 5 :=
  (Route.split 4 5 3 4 0 1 3 1 6 9 5 (Route.bc (Route.ab part863)) (Route.bc part864))
private theorem part866 : Route 4 7 9 2 5 10 14 :=
  (Route.split 4 7 4 5 1 1 1 4 5 5 14 (Route.bc part861) (Route.bc part865))
private theorem part867 : Route 4 7 17 4 7 20 12 :=
  (Route.split 4 7 8 9 2 2 2 5 10 10 12 part862 part866)
private theorem part868 : Route 6 7 17 6 5 35 16 :=
  (Route.ab (Route.bc (Route.split 7 17 2 4 2 4 15 20 4 12 5 (Route.bc (Route.ab part860)) (Route.bc (Route.ab part867)))))
private theorem part869 : Route 2 6 6 1 15 0 5 :=
  (Route.split 2 6 1 5 0 1 3 12 0 0 5 (Route.bc (Route.ab part659)) (Route.bc part660))
private theorem part870 : Route 2 6 7 1 18 0 5 :=
  (Route.split 2 6 1 6 0 1 3 15 0 0 5 (Route.bc (Route.ab part659)) part869)
private theorem part871 : Route 5 6 6 1 15 1 14 :=
  (Route.split 5 6 1 5 0 1 3 12 0 1 14 (Route.bc (Route.ab part661)) (Route.bc part662))
private theorem part872 : Route 5 6 7 1 18 1 14 :=
  (Route.split 5 6 1 6 0 1 3 15 0 1 14 (Route.bc (Route.ab part661)) part871)
private theorem part873 : Route 6 7 7 2 1 17 19 :=
  (Route.bc (Route.split 6 7 2 5 1 1 0 1 5 14 17 (Route.bc (Route.ab part870)) (Route.bc (Route.ab part872))))
private theorem part874 : Route 2 5 10 1 5 7 4 :=
  (Route.bc (Route.split 2 10 2 3 0 1 2 3 2 2 7 (Route.bc part551) (Route.bc part649)))
private theorem part875 : Route 2 7 10 1 7 7 6 :=
  (Route.bc (Route.split 2 10 2 5 0 1 2 5 2 4 7 (Route.bc part551) (Route.bc part874)))
private theorem part876 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 1 4 0 1 2 5 0 1 5 (Route.bc (Route.ab part291)) part708)
private theorem part877 : Route 4 5 5 1 2 7 9 :=
  (Route.bc (Route.split 4 5 2 3 0 1 1 1 4 5 7 (Route.bc (Route.ab part848)) (Route.bc (Route.ab part876))))
private theorem part878 : Route 4 5 7 1 3 13 7 :=
  (Route.split 4 5 2 5 0 1 1 2 4 9 7 (Route.bc (Route.ab part848)) (Route.bc part877))
private theorem part879 : Route 4 7 10 2 6 14 12 :=
  (Route.split 4 7 5 5 1 1 3 3 7 7 12 (Route.bc part878) (Route.bc part878))
private theorem part880 : Route 6 7 10 3 5 21 18 :=
  (Route.ab (Route.bc (Route.split 7 10 2 4 1 2 7 14 6 12 5 (Route.bc (Route.ab part875)) (Route.bc (Route.ab part879)))))
private theorem part881 : Route 6 7 17 5 6 38 16 :=
  (Route.split 6 7 7 10 2 3 1 5 17 21 16 part873 part880)
private theorem part882 : Route 7 12 17 11 73 0 32 :=
  (Route.bc (Route.split 7 17 6 6 6 5 35 38 16 16 0 (Route.bc (Route.ab part868)) (Route.bc (Route.ab part881))))
private theorem part883 : Route 12 14 17 22 0 62 64 :=
  (Route.bc (Route.split 12 17 7 7 11 11 0 0 32 32 62 (Route.bc (Route.ab part882)) (Route.bc (Route.ab part882))))
private theorem part884 : Route 12 14 33 43 0 120 43 :=
  (Route.split 12 14 16 17 21 22 0 0 58 62 43 part855 part883)
private theorem part885 : Route 12 27 33 83 0 80 83 :=
  (Route.bc (Route.split 12 33 13 14 40 43 0 0 40 43 80 (Route.bc part808) (Route.bc part884)))
private theorem part886 : Route 12 33 53 163 0 163 0 :=
  (Route.split 12 33 26 27 80 83 0 0 80 83 0 (Route.bc part809) (Route.bc part885))
private theorem part887 : Route 12 53 66 326 0 0 0 :=
  (Route.split 12 53 33 33 163 163 0 0 0 0 0 (Route.bc part886) (Route.bc part886))
theorem route_12_53_66 : Route 12 53 66 326 0 0 0 := part887

end RectangularH3.SplitRoute26
