import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part2 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part1)
private theorem part3 : Route 1 1 6 0 0 6 0 :=
  (Route.split 1 1 3 3 0 0 0 0 3 3 0 part2 part2)
private theorem part4 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part5 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part4)
private theorem part6 : Route 1 1 6 0 1 5 0 :=
  (Route.split 1 1 3 3 0 0 0 1 3 2 0 part2 part5)
private theorem part7 : Route 1 1 12 0 1 11 0 :=
  (Route.split 1 1 6 6 0 0 0 1 6 5 0 part3 part6)
private theorem part8 : Route 1 2 12 0 2 11 0 :=
  (Route.bc (Route.split 1 12 1 1 0 0 1 1 0 0 11 (Route.bc part7) (Route.bc part7)))
private theorem part9 : Route 1 3 12 0 3 11 0 :=
  (Route.bc (Route.split 1 12 1 2 0 0 1 2 0 0 11 (Route.bc part7) (Route.bc part8)))
private theorem part10 : Route 1 5 12 0 5 11 0 :=
  (Route.bc (Route.split 1 12 2 3 0 0 2 3 0 0 11 (Route.bc part8) (Route.bc part9)))
private theorem part11 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part12 : Route 1 2 2 0 0 0 2 :=
  (Route.bc (Route.split 1 2 1 1 0 0 0 0 1 1 0 (Route.bc part11) (Route.bc part11)))
private theorem part13 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part14 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part12)) part13)
private theorem part15 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part14) (Route.bc part14))
private theorem part16 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part4) (Route.bc part4))
private theorem part17 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part4) part16)
private theorem part18 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part17) (Route.bc part17))
private theorem part19 : Route 2 3 4 0 6 4 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18)))))
private theorem part20 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part5) (Route.bc part5)))
private theorem part21 : Route 2 2 3 0 2 4 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 2 0 0 2 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20)))))
private theorem part22 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part23 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part22)
private theorem part24 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 0 (Route.bc part4) (Route.bc part23))
private theorem part25 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 0 1 0 0 1 0 1 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part24)))
private theorem part26 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part16)) (Route.ab part25))
private theorem part27 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part21)) (Route.bc part26))
private theorem part28 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part27)))
private theorem part29 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part28)))
private theorem part30 : Route 2 4 8 0 12 0 5 :=
  (Route.split 2 4 4 4 0 0 6 6 0 0 5 part15 part15)
private theorem part31 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17))))
private theorem part32 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part31) (Route.bc part31))
private theorem part33 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part31) (Route.bc part13))
private theorem part34 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part32 part33)
private theorem part35 : Route 3 4 8 0 12 3 6 :=
  (Route.bc (Route.split 3 8 2 2 0 0 6 6 3 3 3 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34))))
private theorem part36 : Route 4 5 8 0 3 12 11 :=
  (Route.bc (Route.split 4 8 2 3 0 0 0 3 5 6 12 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part35))))
private theorem part37 : Route 4 5 12 1 4 17 10 :=
  (Route.split 4 5 4 8 1 0 1 3 5 12 10 (Route.bc part29) part36)
private theorem part38 : Route 5 5 12 1 4 28 10 :=
  (Route.ab (Route.bc (Route.split 5 12 1 4 0 1 11 17 0 10 4 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part37)))))
private theorem part39 : Route 1 2 6 0 6 0 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 0 1 part17 part17)
private theorem part40 : Route 2 2 6 0 0 6 2 :=
  (Route.bc (Route.split 2 6 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part39))))
private theorem part41 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part13) (Route.bc part13))
private theorem part42 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part13) part41)
private theorem part43 : Route 2 5 6 0 15 0 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 6 9 2 3 0 (Route.bc (Route.ab part40)) (Route.bc part42)))
private theorem part44 : Route 4 5 6 0 15 0 10 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 0 0 5 5 15 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))))
private theorem part45 : Route 5 6 8 0 0 20 15 :=
  (Route.split 5 6 4 4 0 0 0 0 10 10 15 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part44)))
private theorem part46 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))
private theorem part47 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part46)) part13)
private theorem part48 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part47) (Route.bc part47)))
private theorem part49 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part48) (Route.bc part48))
private theorem part50 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part4 part5)
private theorem part51 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part50))))
private theorem part52 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part51) (Route.bc part51)))
private theorem part53 : Route 2 4 5 0 12 4 0 :=
  (Route.ab (Route.bc (Route.split 4 5 1 1 0 0 2 2 0 0 12 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part52)))))
private theorem part54 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part16)) (Route.bc (Route.ab (Route.bc part16))))
private theorem part55 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part54) (Route.bc part54))
private theorem part56 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part0 part23)
private theorem part57 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part5)) (Route.bc part56)))
private theorem part58 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part57))))
private theorem part59 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part13) (Route.bc part58))
private theorem part60 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 4 3 1 2 1 (Route.bc (Route.ab part55)) (Route.bc part59))
private theorem part61 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 0 1 12 7 0 1 3 (Route.bc part53) (Route.bc part60))
private theorem part62 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part61)))))
private theorem part63 : Route 5 6 8 1 1 19 13 :=
  (Route.bc (Route.split 5 8 2 4 0 1 0 1 5 8 19 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part62))))
private theorem part64 : Route 5 8 12 1 1 28 19 :=
  (Route.split 5 8 6 6 0 1 0 1 15 13 19 (Route.bc part45) (Route.bc part63))
private theorem part65 : Route 5 12 13 2 5 29 27 :=
  (Route.split 5 12 5 8 1 1 4 1 10 19 27 (Route.bc part38) (Route.bc part64))
private theorem part66 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part16)) part54)
private theorem part67 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part66 part58)
private theorem part68 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part69 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part5)) (Route.bc part68))
private theorem part70 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part69)))))
private theorem part71 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part20)) (Route.bc part26))
private theorem part72 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part70 part71)
private theorem part73 : Route 2 5 6 2 13 0 2 :=
  (Route.bc (Route.split 2 6 2 3 1 1 4 9 1 1 0 (Route.bc (Route.ab part67)) (Route.bc part72)))
private theorem part74 : Route 4 5 6 2 13 0 7 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 2 0 0 5 2 13 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part73)))))
private theorem part75 : Route 5 6 6 2 0 12 13 :=
  (Route.split 5 6 2 4 0 2 0 0 5 7 13 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part74)))
private theorem part76 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part46 part54)
private theorem part77 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part31 part76)
private theorem part78 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part57)) (Route.bc part13))
private theorem part79 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part78 part41)
private theorem part80 : Route 2 5 7 1 15 0 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 6 9 2 2 0 (Route.bc (Route.ab part77)) (Route.bc part79)))
private theorem part81 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part66 part76)
private theorem part82 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part66) (Route.bc (Route.ab part21)))
private theorem part83 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part70 part82)
private theorem part84 : Route 2 5 7 0 16 2 4 :=
  (Route.bc (Route.split 2 7 2 3 0 0 5 11 2 2 2 (Route.bc (Route.ab part81)) (Route.bc part83)))
private theorem part85 : Route 4 5 7 1 15 2 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 1 2 0 4 4 15 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part80)))))
private theorem part86 : Route 5 6 7 2 2 14 12 :=
  (Route.bc (Route.split 5 7 2 4 1 1 0 2 4 8 14 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part85))))
private theorem part87 : Route 5 6 13 4 2 27 10 :=
  (Route.split 5 6 6 7 2 2 0 2 13 14 10 (Route.bc part75) part86)
private theorem part88 : Route 5 12 13 8 4 23 20 :=
  (Route.bc (Route.split 5 13 6 6 4 4 2 2 10 10 23 (Route.bc part87) (Route.bc part87)))
private theorem part89 : Route 5 13 24 10 9 47 21 :=
  (Route.split 5 13 12 12 2 8 5 4 27 20 21 (Route.bc part65) (Route.bc part88))
private theorem part90 : Route 2 3 3 0 0 3 3 :=
  (Route.split 2 3 1 2 0 0 0 0 1 2 3 (Route.bc (Route.ab part17)) (Route.bc part31))
private theorem part91 : Route 2 3 6 0 0 6 3 :=
  (Route.split 2 3 3 3 0 0 0 0 3 3 3 part90 part90)
private theorem part92 : Route 2 6 6 0 0 6 6 :=
  (Route.split 2 6 3 3 0 0 0 0 3 3 6 (Route.bc part91) (Route.bc part91))
private theorem part93 : Route 3 4 6 0 0 9 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 0 3 3 9 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42))))
private theorem part94 : Route 3 6 6 0 0 9 9 :=
  (Route.split 3 6 2 4 0 0 0 0 3 6 9 (Route.bc (Route.ab part42)) (Route.bc part93))
private theorem part95 : Route 5 6 6 0 0 15 15 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 0 0 6 9 6 9 0 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part94)))))
private theorem part96 : Route 5 6 8 2 0 17 13 :=
  (Route.split 5 6 4 4 0 2 0 0 10 7 13 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part74)))
private theorem part97 : Route 5 6 14 2 0 32 13 :=
  (Route.split 5 6 6 8 0 2 0 0 15 17 13 part95 part96)
private theorem part98 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part31) part90)
private theorem part99 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part17)) (Route.bc part13))
private theorem part100 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part31) part99)
private theorem part101 : Route 2 3 10 0 3 8 3 :=
  (Route.split 2 3 5 5 0 0 0 3 5 3 3 part98 part100)
private theorem part102 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part5) (Route.bc part20))
private theorem part103 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part102)))))
private theorem part104 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part99))))
private theorem part105 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part103)) (Route.bc part104))
private theorem part106 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part99)) (Route.bc part104))
private theorem part107 : Route 3 3 10 0 3 17 3 :=
  (Route.split 3 3 5 5 0 0 1 2 9 8 3 part105 part106)
private theorem part108 : Route 3 5 10 0 25 3 6 :=
  (Route.bc (Route.split 3 10 2 3 0 0 8 17 3 3 3 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part107))))
private theorem part109 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part16 part17)
private theorem part110 : Route 1 2 10 0 10 0 1 :=
  (Route.split 1 2 5 5 0 0 5 5 0 0 1 part109 part109)
private theorem part111 : Route 2 2 10 0 0 10 2 :=
  (Route.bc (Route.split 2 10 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part110))))
private theorem part112 : Route 2 3 10 0 15 0 3 :=
  (Route.split 2 3 4 6 0 0 6 9 0 0 3 part41 part42)
private theorem part113 : Route 2 5 10 0 25 0 5 :=
  (Route.bc (Route.split 2 10 2 3 0 0 10 15 2 3 0 (Route.bc (Route.ab part111)) (Route.bc part112)))
private theorem part114 : Route 4 5 10 0 25 0 10 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 0 0 0 0 5 5 25 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part113)))))
private theorem part115 : Route 5 7 10 0 3 25 16 :=
  (Route.bc (Route.split 5 10 3 4 0 0 3 0 6 10 25 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part114))))
private theorem part116 : Route 5 7 14 1 5 33 15 :=
  (Route.split 5 7 4 10 1 0 2 3 8 25 15 (Route.bc (Route.ab part85)) part115)
private theorem part117 : Route 5 13 14 3 5 31 28 :=
  (Route.bc (Route.split 5 14 6 7 2 1 0 5 13 15 31 (Route.bc part97) (Route.bc part116)))
private theorem part118 : Route 5 13 26 5 10 58 26 :=
  (Route.split 5 13 12 14 2 3 5 5 27 31 26 (Route.bc part65) part117)
private theorem part119 : Route 5 13 50 15 19 105 16 :=
  (Route.split 5 13 24 26 10 5 9 10 47 58 16 part89 part118)
private theorem part120 : Route 5 26 50 30 38 90 32 :=
  (Route.bc (Route.split 5 50 13 13 15 15 19 19 16 16 90 (Route.bc part119) (Route.bc part119)))
private theorem part121 : Route 6 6 6 0 0 18 18 :=
  (Route.ab (Route.bc (Route.split 6 6 3 3 0 0 9 9 9 9 0 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94)))))
private theorem part122 : Route 3 3 3 0 0 3 6 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 0 2 4 3 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part103))))
private theorem part123 : Route 3 3 6 0 9 9 0 :=
  (Route.split 3 3 3 3 0 0 3 6 6 3 0 (Route.bc (Route.ab part122)) (Route.bc (Route.ab (Route.bc part122))))
private theorem part124 : Route 3 6 6 0 18 0 9 :=
  (Route.split 3 6 3 3 0 0 9 9 0 0 9 (Route.bc part123) (Route.bc part123))
private theorem part125 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 3 6 2 1 0 (Route.bc part102) (Route.bc part69))
private theorem part126 : Route 1 6 6 0 18 0 3 :=
  (Route.split 1 6 3 3 0 0 9 9 0 0 3 (Route.bc part125) (Route.bc part125))
private theorem part127 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 0 1 3 2 2 part31 part66)
private theorem part128 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part54) (Route.ab (Route.bc part54)))
private theorem part129 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part128) (Route.bc (Route.ab part14)))
private theorem part130 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part14)) part129)
private theorem part131 : Route 2 6 6 0 18 1 5 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 13 2 3 1 (Route.bc (Route.ab part127)) (Route.bc part130)))
private theorem part132 : Route 3 6 6 0 18 1 8 :=
  (Route.ab (Route.bc (Route.split 6 6 1 2 0 0 0 1 3 5 18 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part131)))))
private theorem part133 : Route 6 6 6 0 1 17 18 :=
  (Route.split 6 6 3 3 0 0 0 1 9 8 18 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part132)))
private theorem part134 : Route 6 6 12 0 1 35 18 :=
  (Route.split 6 6 6 6 0 0 0 1 18 17 18 part121 part133)
private theorem part135 : Route 2 2 12 0 1 11 2 :=
  (Route.split 2 2 6 6 0 0 0 1 6 5 2 part40 part127)
private theorem part136 : Route 2 2 6 1 0 5 1 :=
  (Route.split 2 2 3 3 0 1 0 0 3 2 1 part31 part58)
private theorem part137 : Route 2 2 12 1 1 10 1 :=
  (Route.split 2 2 6 6 0 1 1 0 5 5 1 part127 part136)
private theorem part138 : Route 2 4 12 1 2 10 3 :=
  (Route.bc (Route.split 2 12 2 2 0 1 1 1 2 1 10 (Route.bc part135) (Route.bc part137)))
private theorem part139 : Route 2 6 12 1 3 10 5 :=
  (Route.bc (Route.split 2 12 2 4 0 1 1 2 2 3 10 (Route.bc part135) (Route.bc part138)))
private theorem part140 : Route 3 4 6 0 12 0 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 3 3 0 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part91))))
private theorem part141 : Route 1 4 6 0 12 0 2 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 1 1 0 (Route.bc part39) (Route.bc part39)))
private theorem part142 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part54 part25)
private theorem part143 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part142))))
private theorem part144 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part14)) part143)
private theorem part145 : Route 3 4 6 1 11 1 4 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 0 1 2 2 11 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part144)))))
private theorem part146 : Route 4 6 6 1 1 10 11 :=
  (Route.split 4 6 3 3 0 1 0 1 6 4 11 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part145)))
private theorem part147 : Route 4 6 12 2 2 22 9 :=
  (Route.split 4 6 6 6 1 1 1 1 11 11 9 (Route.bc part146) (Route.bc part146))
private theorem part148 : Route 6 6 12 3 1 32 14 :=
  (Route.ab (Route.bc (Route.split 6 12 2 4 1 2 10 22 5 9 1 (Route.bc (Route.ab part139)) (Route.bc (Route.ab part147)))))
private theorem part149 : Route 6 12 12 3 2 32 32 :=
  (Route.split 6 12 6 6 0 3 1 1 18 14 32 (Route.bc part134) (Route.bc part148))
private theorem part150 : Route 2 6 6 0 18 0 6 :=
  (Route.ab (Route.bc (Route.split 6 6 1 1 0 0 0 0 3 3 18 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part126)))))
private theorem part151 : Route 4 6 6 0 18 0 12 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 0 0 6 6 18 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part150)))))
private theorem part152 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part125)))))
private theorem part153 : Route 3 4 6 0 12 9 0 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 0 0 9 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part152))))
private theorem part154 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part5 (Route.ab part5))
private theorem part155 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part154) (Route.bc part154)))
private theorem part156 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc part155) (Route.bc part155)))
private theorem part157 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 2 3 4 3 0 part21 part13)
private theorem part158 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part54) (Route.bc (Route.ab part25)))
private theorem part159 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part54) (Route.ab part158))
private theorem part160 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab part157)) (Route.bc part159)))
private theorem part161 : Route 3 4 6 1 11 7 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 3 4 0 0 11 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part160)))))
private theorem part162 : Route 4 6 6 1 16 0 11 :=
  (Route.split 4 6 3 3 0 1 9 7 0 0 11 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part161)))
private theorem part163 : Route 4 6 12 1 34 0 11 :=
  (Route.split 4 6 6 6 0 1 18 16 0 0 11 part151 part162)
private theorem part164 : Route 4 6 6 0 18 1 11 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 0 1 6 5 18 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part131)))))
private theorem part165 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part102)) (Route.bc (Route.ab (Route.bc part102))))))
private theorem part166 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part165 part70)
private theorem part167 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part166))))
private theorem part168 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part27)))
private theorem part169 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part41)) part168)
private theorem part170 : Route 4 6 6 1 16 1 10 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 7 5 5 1 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part169))))
private theorem part171 : Route 4 6 12 1 34 2 10 :=
  (Route.split 4 6 6 6 0 1 18 16 1 1 10 part164 part170)
private theorem part172 : Route 6 8 12 2 2 33 21 :=
  (Route.bc (Route.split 6 12 4 4 1 1 0 2 11 10 33 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part171))))
private theorem part173 : Route 6 12 14 5 3 35 30 :=
  (Route.split 6 12 6 8 3 2 1 2 14 21 30 (Route.bc part148) (Route.bc part172))
private theorem part174 : Route 6 12 26 8 5 67 27 :=
  (Route.split 6 12 12 14 3 5 2 3 32 35 27 part149 part173)
private theorem part175 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part127) (Route.bc part67)))
private theorem part176 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part127) (Route.bc part175)))
private theorem part177 : Route 4 6 6 2 2 9 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 4 5 5 4 2 (Route.bc (Route.ab part176)) (Route.bc (Route.ab (Route.bc part176))))))
private theorem part178 : Route 6 6 6 3 1 13 14 :=
  (Route.ab (Route.bc (Route.split 6 6 2 4 1 2 4 9 5 9 1 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part177)))))
private theorem part179 : Route 6 6 12 3 2 31 14 :=
  (Route.split 6 6 6 6 0 3 1 1 18 13 14 (Route.bc part133) part178)
private theorem part180 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part16 part16)
private theorem part181 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 part17 part180)
private theorem part182 : Route 2 2 7 0 0 7 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 0 0 1 1 7 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part181))))
private theorem part183 : Route 2 2 14 0 1 13 2 :=
  (Route.split 2 2 7 7 0 0 0 1 7 6 2 part182 part77)
private theorem part184 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part46 part25)
private theorem part185 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 part31 part184)
private theorem part186 : Route 2 2 14 1 1 12 1 :=
  (Route.split 2 2 7 7 0 1 1 0 6 6 1 part77 part185)
private theorem part187 : Route 2 4 14 1 2 12 3 :=
  (Route.bc (Route.split 2 14 2 2 0 1 1 1 2 1 12 (Route.bc part183) (Route.bc part186)))
private theorem part188 : Route 2 6 14 1 3 12 5 :=
  (Route.bc (Route.split 2 14 2 4 0 1 1 2 2 3 12 (Route.bc part183) (Route.bc part187)))
private theorem part189 : Route 3 4 4 0 8 0 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 4 4 3 3 0 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part32))))
private theorem part190 : Route 1 4 4 0 8 0 2 :=
  (Route.bc (Route.split 1 4 2 2 0 0 4 4 1 1 0 (Route.bc part180) (Route.bc part180)))
private theorem part191 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part129)))))
private theorem part192 : Route 4 4 6 0 1 11 8 :=
  (Route.split 4 4 3 3 0 0 0 1 6 5 8 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part191)))
private theorem part193 : Route 4 6 8 0 2 16 11 :=
  (Route.split 4 6 4 4 0 0 1 1 8 8 11 (Route.bc part192) (Route.bc part192))
private theorem part194 : Route 4 6 14 1 3 27 10 :=
  (Route.split 4 6 6 8 1 0 1 2 11 16 10 (Route.bc part146) part193)
private theorem part195 : Route 6 6 14 2 2 39 15 :=
  (Route.ab (Route.bc (Route.split 6 14 2 4 1 1 12 27 5 10 2 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part194)))))
private theorem part196 : Route 6 6 26 5 4 70 12 :=
  (Route.split 6 6 12 14 3 2 2 2 31 39 12 part179 part195)
private theorem part197 : Route 6 12 26 10 8 65 24 :=
  (Route.bc (Route.split 6 26 6 6 5 5 4 4 12 12 65 (Route.bc part196) (Route.bc part196)))
private theorem part198 : Route 6 24 26 18 13 57 51 :=
  (Route.bc (Route.split 6 26 12 12 8 10 5 8 27 24 57 (Route.bc part174) (Route.bc part197)))
private theorem part199 : Route 6 6 7 0 1 20 18 :=
  (Route.split 6 6 3 4 0 0 0 1 9 11 18 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part164)))
private theorem part200 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part99)))
private theorem part201 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 0 1 6 7 3 (Route.bc part122) part200)
private theorem part202 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70)))
private theorem part203 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part20) (Route.bc part20))
private theorem part204 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part203)))))
private theorem part205 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 1 0 1 4 2 3 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part59))))
private theorem part206 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 0 1 0 1 6 6 3 (Route.bc part202) (Route.bc part205))
private theorem part207 : Route 3 7 7 1 2 6 12 :=
  (Route.split 3 7 3 4 0 1 1 1 3 3 12 (Route.bc part201) (Route.bc part206))
private theorem part208 : Route 6 7 7 2 1 18 18 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 1 1 6 12 12 6 1 (Route.bc (Route.ab part207)) (Route.bc (Route.ab (Route.bc part207))))))
private theorem part209 : Route 6 7 13 2 2 36 18 :=
  (Route.split 6 7 6 7 0 2 1 1 18 18 18 (Route.bc part199) part208)
private theorem part210 : Route 6 13 14 4 4 36 34 :=
  (Route.split 6 13 7 7 2 2 2 2 18 18 34 (Route.bc part209) (Route.bc part209))
private theorem part211 : Route 6 6 8 2 2 20 15 :=
  (Route.split 6 6 4 4 1 1 1 1 10 10 15 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part170)))
private theorem part212 : Route 6 6 14 2 3 38 15 :=
  (Route.split 6 6 6 8 0 2 1 2 18 20 15 (Route.bc part133) part211)
private theorem part213 : Route 6 7 14 4 2 36 16 :=
  (Route.split 6 7 7 7 2 2 1 1 18 18 16 part208 part208)
private theorem part214 : Route 6 13 14 6 5 34 31 :=
  (Route.bc (Route.split 6 14 6 7 2 4 3 2 15 16 34 (Route.bc part212) (Route.bc part213)))
private theorem part215 : Route 6 14 26 10 9 65 30 :=
  (Route.split 6 14 13 13 4 6 4 5 34 31 30 (Route.bc part210) (Route.bc part214))
private theorem part216 : Route 6 26 26 20 17 54 55 :=
  (Route.split 6 26 12 14 10 10 8 9 24 30 55 (Route.bc part197) (Route.bc part215))
private theorem part217 : Route 6 26 50 38 30 105 37 :=
  (Route.split 6 26 24 26 18 20 13 17 51 54 37 (Route.bc part198) part216)
private theorem part218 : Route 11 26 50 68 0 195 69 :=
  (Route.ab (Route.bc (Route.split 26 50 5 6 30 38 90 105 32 37 0 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part217)))))
private theorem part219 : Route 4 6 6 0 0 12 12 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 6 6 6 6 0 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part92)))))
private theorem part220 : Route 4 6 12 1 1 22 11 :=
  (Route.split 4 6 6 6 0 1 0 1 12 10 11 part219 part146)
private theorem part221 : Route 2 4 6 0 12 0 4 :=
  (Route.ab (Route.bc (Route.split 4 6 1 1 0 0 0 0 2 2 12 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part141)))))
private theorem part222 : Route 2 6 7 0 21 7 0 :=
  (Route.split 2 6 3 4 0 0 9 12 3 4 0 (Route.bc part42) (Route.bc part221))
private theorem part223 : Route 2 7 12 0 42 0 7 :=
  (Route.split 2 7 6 6 0 0 21 21 0 0 7 (Route.bc part222) (Route.bc part222))
private theorem part224 : Route 1 3 6 0 12 0 1 :=
  (Route.split 1 3 3 3 0 0 6 6 0 0 1 part69 part69)
private theorem part225 : Route 2 3 6 0 12 0 2 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 0 0 1 1 12 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part224)))))
private theorem part226 : Route 2 3 12 0 21 2 2 :=
  (Route.split 2 3 6 6 0 0 9 12 2 0 2 part166 part225)
private theorem part227 : Route 2 2 12 0 2 10 2 :=
  (Route.split 2 2 6 6 0 0 1 1 5 5 2 part127 part127)
private theorem part228 : Route 2 4 12 1 20 1 3 :=
  (Route.bc (Route.split 2 12 2 2 0 1 10 10 2 1 1 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part137))))
private theorem part229 : Route 2 7 12 1 41 1 5 :=
  (Route.bc (Route.split 2 12 3 4 0 1 21 20 2 3 1 (Route.bc part226) (Route.bc part228)))
private theorem part230 : Route 4 7 12 1 41 1 12 :=
  (Route.ab (Route.bc (Route.split 7 12 2 2 0 1 0 1 7 5 41 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part229)))))
private theorem part231 : Route 6 7 12 1 41 1 19 :=
  (Route.ab (Route.bc (Route.split 7 12 2 4 0 1 0 1 7 12 41 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part230)))))
private theorem part232 : Route 6 11 12 2 63 0 30 :=
  (Route.bc (Route.split 6 12 4 7 1 1 22 41 11 19 0 (Route.bc (Route.ab part220)) (Route.bc part231)))
private theorem part233 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part1 part5)
private theorem part234 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part233)) (Route.bc (Route.ab part233))))
private theorem part235 : Route 1 3 5 0 12 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 4 8 0 0 1 (Route.bc (Route.ab part233)) (Route.bc part234)))
private theorem part236 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part5)) (Route.bc part57))
private theorem part237 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part68) part236)
private theorem part238 : Route 1 5 6 1 20 0 0 :=
  (Route.split 1 5 3 3 0 1 12 8 0 0 0 (Route.bc part235) (Route.bc part237))
private theorem part239 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12))))
private theorem part240 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part239) part13)
private theorem part241 : Route 2 4 5 0 14 3 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 7 7 0 0 3 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part240))))
private theorem part242 : Route 2 5 6 0 21 0 3 :=
  (Route.split 2 5 2 4 0 0 7 14 0 0 3 (Route.bc (Route.ab part240)) (Route.bc part241))
private theorem part243 : Route 3 5 6 1 20 0 3 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 1 0 0 0 0 3 20 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part242)))))
private theorem part244 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part69)) (Route.bc (Route.ab (Route.bc part69))))))
private theorem part245 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part244)))
private theorem part246 : Route 3 3 6 0 1 5 6 :=
  (Route.split 3 3 3 3 0 0 0 1 3 2 6 part122 part245)
private theorem part247 : Route 3 6 6 0 10 1 12 :=
  (Route.bc (Route.split 3 6 3 3 0 0 5 5 6 6 1 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part246))))
private theorem part248 : Route 3 6 11 1 30 15 0 :=
  (Route.split 3 6 5 6 1 0 20 10 3 12 0 (Route.bc part243) (Route.bc part247))
private theorem part249 : Route 6 6 11 2 29 30 0 :=
  (Route.ab (Route.bc (Route.split 6 11 3 3 1 1 15 15 0 0 29 (Route.bc (Route.ab part248)) (Route.bc (Route.ab part248)))))
private theorem part250 : Route 3 3 4 0 0 8 3 :=
  (Route.split 3 3 2 2 0 0 0 0 4 4 3 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103)))
private theorem part251 : Route 3 3 9 0 1 17 3 :=
  (Route.split 3 3 4 5 0 0 0 1 8 9 3 part250 part105)
private theorem part252 : Route 3 6 9 0 2 17 6 :=
  (Route.bc (Route.split 3 9 3 3 0 0 1 1 3 3 17 (Route.bc part251) (Route.bc part251)))
private theorem part253 : Route 3 6 8 1 25 9 0 :=
  (Route.split 3 6 3 5 0 1 5 20 6 3 0 (Route.bc (Route.ab part246)) (Route.bc part243))
private theorem part254 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part14) part15)
private theorem part255 : Route 2 6 8 0 21 9 0 :=
  (Route.split 2 6 4 4 0 0 9 12 5 4 0 (Route.bc part254) (Route.bc part221))
private theorem part256 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part127))))
private theorem part257 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part58)))
private theorem part258 : Route 2 4 6 1 10 0 3 :=
  (Route.split 2 4 3 3 0 1 6 4 0 0 3 (Route.bc part19) (Route.bc part257))
private theorem part259 : Route 2 6 8 1 20 7 0 :=
  (Route.split 2 6 4 4 0 1 10 10 4 3 0 (Route.bc part256) (Route.bc part258))
private theorem part260 : Route 4 6 8 1 20 16 0 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 0 1 9 7 0 0 20 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part259)))))
private theorem part261 : Route 6 6 8 1 20 25 0 :=
  (Route.ab (Route.bc (Route.split 6 8 2 4 0 1 9 16 0 0 20 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part260)))))
private theorem part262 : Route 6 8 9 2 29 0 24 :=
  (Route.split 6 8 3 6 1 1 9 20 0 0 24 (Route.bc (Route.ab part253)) (Route.bc part261))
private theorem part263 : Route 6 9 11 2 46 30 0 :=
  (Route.split 6 9 3 8 0 2 17 29 6 24 0 (Route.bc (Route.ab part252)) (Route.bc part262))
private theorem part264 : Route 6 11 15 4 75 0 28 :=
  (Route.split 6 11 6 9 2 2 29 46 0 0 28 (Route.bc part249) (Route.bc part263))
private theorem part265 : Route 6 11 27 6 138 0 26 :=
  (Route.split 6 11 12 15 2 4 63 75 0 0 26 part232 part264)
private theorem part266 : Route 6 11 12 4 60 0 27 :=
  (Route.split 6 11 6 6 2 2 30 30 0 0 27 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part249)))
private theorem part267 : Route 6 9 11 3 45 28 0 :=
  (Route.bc (Route.split 6 11 3 6 1 2 15 30 0 0 28 (Route.bc (Route.ab part248)) (Route.bc (Route.ab part249))))
private theorem part268 : Route 6 11 15 5 75 0 26 :=
  (Route.split 6 11 6 9 2 3 30 45 0 0 26 (Route.bc (Route.ab part249)) (Route.bc part267))
private theorem part269 : Route 6 11 27 9 135 0 22 :=
  (Route.split 6 11 12 15 4 5 60 75 0 0 22 part266 part268)
private theorem part270 : Route 11 12 27 15 0 129 48 :=
  (Route.bc (Route.split 11 27 6 6 6 9 0 0 26 22 129 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part269))))
private theorem part271 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part50) (Route.bc part50)))
private theorem part272 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part50) (Route.bc part271)))
private theorem part273 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part272)))))
private theorem part274 : Route 3 3 5 0 6 9 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 0 3 6 0 0 6 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part273)))))
private theorem part275 : Route 3 3 11 0 15 18 0 :=
  (Route.split 3 3 5 6 0 0 6 9 9 9 0 part274 part123)
private theorem part276 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part66)) (Route.bc part78))
private theorem part277 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part276)))))
private theorem part278 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 2 5 6 3 1 (Route.bc (Route.ab part245)) (Route.bc (Route.ab (Route.bc part104))))
private theorem part279 : Route 3 3 11 1 14 14 0 :=
  (Route.split 3 3 5 6 1 0 5 9 7 7 0 part277 (Route.ab part278))
private theorem part280 : Route 3 6 11 1 32 14 0 :=
  (Route.bc (Route.split 3 11 3 3 0 1 18 14 0 0 14 (Route.bc (Route.ab part275)) (Route.bc part279)))
private theorem part281 : Route 2 6 11 0 33 11 0 :=
  (Route.split 2 6 5 6 0 0 15 18 5 6 0 (Route.bc part43) (Route.bc part150))
private theorem part282 : Route 4 6 11 0 33 22 0 :=
  (Route.ab (Route.bc (Route.split 6 11 2 2 0 0 11 11 0 0 33 (Route.bc (Route.ab part281)) (Route.bc (Route.ab part281)))))
private theorem part283 : Route 6 7 11 1 36 32 0 :=
  (Route.bc (Route.split 6 11 3 4 1 0 14 22 0 0 32 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part282))))
private theorem part284 : Route 7 11 12 2 64 0 35 :=
  (Route.split 7 11 6 6 1 1 32 32 0 0 35 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part283)))
private theorem part285 : Route 1 3 11 0 15 6 0 :=
  (Route.split 1 3 5 6 0 0 6 9 3 3 0 part272 part125)
private theorem part286 : Route 2 3 11 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 6 6 0 0 15 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part285)))))
private theorem part287 : Route 2 3 6 0 9 4 1 :=
  (Route.split 2 3 3 3 0 0 3 6 3 1 1 (Route.bc part99) part244)
private theorem part288 : Route 2 3 11 1 14 8 0 :=
  (Route.split 2 3 5 6 1 0 5 9 4 4 0 part276 part287)
private theorem part289 : Route 3 4 11 1 20 14 0 :=
  (Route.bc (Route.split 3 11 2 2 0 1 12 8 0 0 14 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part288))))
private theorem part290 : Route 3 7 11 2 34 13 0 :=
  (Route.bc (Route.split 3 11 3 4 1 1 14 20 0 0 13 (Route.bc part279) (Route.bc part289)))
private theorem part291 : Route 3 8 11 2 40 13 0 :=
  (Route.bc (Route.split 3 11 4 4 1 1 20 20 0 0 13 (Route.bc part289) (Route.bc part289)))
private theorem part292 : Route 3 11 15 4 74 0 11 :=
  (Route.split 3 11 7 8 2 2 34 40 0 0 11 (Route.bc part290) (Route.bc part291))
private theorem part293 : Route 2 2 4 0 0 4 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part180))))
private theorem part294 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part293 part76)
private theorem part295 : Route 2 2 15 0 1 14 2 :=
  (Route.split 2 2 7 8 0 0 0 1 7 7 2 part182 part294)
private theorem part296 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part99 part41)
private theorem part297 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part41 part41)
private theorem part298 : Route 2 3 15 0 21 1 3 :=
  (Route.split 2 3 7 8 0 0 9 12 1 0 3 part296 part297)
private theorem part299 : Route 2 5 15 0 35 1 5 :=
  (Route.bc (Route.split 2 15 2 3 0 0 14 21 2 3 1 (Route.bc (Route.ab part295)) (Route.bc part298)))
private theorem part300 : Route 1 6 7 0 21 0 3 :=
  (Route.split 1 6 3 4 0 0 9 12 0 0 3 (Route.bc part125) (Route.bc part156))
private theorem part301 : Route 2 6 7 0 21 0 6 :=
  (Route.ab (Route.bc (Route.split 6 7 1 1 0 0 0 0 3 3 21 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part300)))))
private theorem part302 : Route 2 4 6 0 12 6 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 1 0 0 3 3 0 0 12 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part156)))))
private theorem part303 : Route 2 2 6 0 6 6 0 :=
  (Route.bc (Route.split 2 6 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part155))))
private theorem part304 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part54) part158)
private theorem part305 : Route 2 4 6 1 9 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 6 3 0 0 5 (Route.bc part303) (Route.bc part304)))
private theorem part306 : Route 2 6 8 1 21 0 5 :=
  (Route.split 2 6 4 4 0 1 12 9 0 0 5 (Route.bc part302) (Route.bc part305))
private theorem part307 : Route 2 6 15 1 42 0 5 :=
  (Route.split 2 6 7 8 0 1 21 21 0 0 5 part301 part306)
private theorem part308 : Route 2 11 15 1 77 0 10 :=
  (Route.bc (Route.split 2 15 5 6 0 1 35 42 5 5 0 (Route.bc part299) (Route.bc part307)))
private theorem part309 : Route 4 11 15 2 76 0 20 :=
  (Route.ab (Route.bc (Route.split 11 15 2 2 1 1 0 0 10 10 76 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part308)))))
private theorem part310 : Route 7 11 15 6 72 0 31 :=
  (Route.ab (Route.bc (Route.split 11 15 3 4 4 2 0 0 11 20 72 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part309)))))
private theorem part311 : Route 7 11 27 8 136 0 29 :=
  (Route.split 7 11 12 15 2 6 64 72 0 0 29 part284 part310)
private theorem part312 : Route 11 13 27 14 0 130 55 :=
  (Route.bc (Route.split 11 27 6 7 6 8 0 0 26 29 130 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part311))))
private theorem part313 : Route 11 25 27 29 0 115 103 :=
  (Route.bc (Route.split 11 27 12 13 15 14 0 0 48 55 115 (Route.bc part270) (Route.bc part312)))
private theorem part314 : Route 11 13 27 17 0 127 51 :=
  (Route.bc (Route.split 11 27 6 7 9 8 0 0 22 29 127 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part311))))
private theorem part315 : Route 11 25 27 32 0 112 99 :=
  (Route.bc (Route.split 11 27 12 13 15 17 0 0 48 51 112 (Route.bc part270) (Route.bc part314)))
private theorem part316 : Route 11 27 50 61 0 202 83 :=
  (Route.split 11 27 25 25 29 32 0 0 103 99 83 (Route.bc part313) (Route.bc part315))
private theorem part317 : Route 11 50 53 129 0 152 134 :=
  (Route.split 11 50 26 27 68 61 0 0 69 83 134 (Route.bc part218) (Route.bc part316))
private theorem part318 : Route 2 5 12 0 30 0 5 :=
  (Route.split 2 5 6 6 0 0 15 15 0 0 5 part43 part43)
private theorem part319 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part90 part99)
private theorem part320 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part17)) (Route.bc part58))
private theorem part321 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 0 1 0 0 3 2 2 part90 part320)
private theorem part322 : Route 2 3 12 1 3 9 2 :=
  (Route.split 2 3 6 6 0 1 3 0 4 5 2 part319 part321)
private theorem part323 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part104) (Route.bc part104))
private theorem part324 : Route 3 3 12 0 4 20 3 :=
  (Route.split 3 3 6 6 0 0 2 2 10 10 3 part323 part323)
private theorem part325 : Route 3 5 12 1 29 3 5 :=
  (Route.bc (Route.split 3 12 2 3 1 0 9 20 2 3 3 (Route.bc (Route.ab part322)) (Route.bc (Route.ab part324))))
private theorem part326 : Route 5 5 12 1 3 29 10 :=
  (Route.bc (Route.split 5 12 2 3 0 1 0 3 5 5 29 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part325))))
private theorem part327 : Route 5 7 12 1 3 29 15 :=
  (Route.bc (Route.split 5 12 2 5 0 1 0 3 5 10 29 (Route.bc (Route.ab part318)) (Route.bc part326)))
private theorem part328 : Route 2 5 14 0 35 0 5 :=
  (Route.split 2 5 6 8 0 0 15 20 0 0 5 part43 part49)
private theorem part329 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 3 4 1 0 0 3 2 2 2 part320 part33)
private theorem part330 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part165))))
private theorem part331 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part99)))
private theorem part332 : Route 3 3 7 0 4 10 3 :=
  (Route.split 3 3 3 4 0 0 2 2 4 6 3 (Route.bc part330) part331)
private theorem part333 : Route 3 5 7 1 14 3 5 :=
  (Route.bc (Route.split 3 7 2 3 1 0 4 10 2 3 3 (Route.bc (Route.ab part329)) (Route.bc (Route.ab part332))))
private theorem part334 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 0 1 6 4 0 0 5 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part276))))
private theorem part335 : Route 3 5 7 1 19 0 5 :=
  (Route.split 3 5 3 4 0 1 9 10 0 0 5 (Route.bc (Route.ab part274)) (Route.bc part334))
private theorem part336 : Route 3 5 14 2 33 3 4 :=
  (Route.split 3 5 7 7 1 1 14 19 3 0 4 part333 part335)
private theorem part337 : Route 5 5 14 2 3 33 9 :=
  (Route.bc (Route.split 5 14 2 3 0 2 0 3 5 4 33 (Route.bc (Route.ab part328)) (Route.bc (Route.ab part336))))
private theorem part338 : Route 5 7 14 2 3 33 14 :=
  (Route.bc (Route.split 5 14 2 5 0 2 0 3 5 9 33 (Route.bc (Route.ab part328)) (Route.bc part337)))
private theorem part339 : Route 5 7 26 3 6 62 13 :=
  (Route.split 5 7 12 14 1 2 3 3 29 33 13 part327 part338)
private theorem part340 : Route 3 6 7 0 21 0 9 :=
  (Route.split 3 6 3 4 0 0 9 12 0 0 9 (Route.bc part123) (Route.bc part153))
private theorem part341 : Route 6 6 7 0 0 21 18 :=
  (Route.bc (Route.split 6 7 3 3 0 0 0 0 9 9 21 (Route.bc (Route.ab part340)) (Route.bc (Route.ab part340))))
private theorem part342 : Route 2 6 7 1 18 0 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 9 9 3 2 0 (Route.bc part296) (Route.bc part79)))
private theorem part343 : Route 3 5 6 0 15 9 0 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 9 0 0 9 (Route.bc (Route.ab part152)) (Route.bc part123)))
private theorem part344 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part13) part99)
private theorem part345 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part344)) (Route.bc (Route.ab part344))))
private theorem part346 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part59))))
private theorem part347 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part204)) (Route.bc part346))
private theorem part348 : Route 4 5 6 1 14 9 1 :=
  (Route.split 4 5 3 3 0 1 6 8 6 3 1 (Route.bc (Route.ab part345)) (Route.bc (Route.ab part347)))
private theorem part349 : Route 5 6 7 1 18 1 14 :=
  (Route.split 5 6 3 4 0 1 9 9 0 1 14 (Route.bc (Route.ab part343)) (Route.bc (Route.ab part348)))
private theorem part350 : Route 6 7 7 2 1 17 19 :=
  (Route.bc (Route.split 6 7 2 5 1 1 0 1 5 14 17 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part349))))
private theorem part351 : Route 6 7 13 2 1 35 19 :=
  (Route.split 6 7 6 7 0 2 0 1 18 17 19 (Route.bc part341) part350)
private theorem part352 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part99) (Route.bc part78))
private theorem part353 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part278))))
private theorem part354 : Route 3 6 7 2 19 1 5 :=
  (Route.split 3 6 2 5 1 1 5 14 0 1 5 (Route.bc (Route.ab part352)) (Route.bc part353))
private theorem part355 : Route 6 6 7 2 1 19 14 :=
  (Route.bc (Route.split 6 7 3 3 0 2 0 1 9 5 19 (Route.bc (Route.ab part340)) (Route.bc (Route.ab part354))))
private theorem part356 : Route 6 7 13 4 2 31 17 :=
  (Route.split 6 7 6 7 2 2 1 1 14 17 17 (Route.bc part355) part350)
private theorem part357 : Route 6 7 26 6 3 66 15 :=
  (Route.split 6 7 13 13 2 4 1 2 35 31 15 part351 part356)
private theorem part358 : Route 7 11 26 9 128 0 28 :=
  (Route.bc (Route.split 7 26 5 6 3 6 62 66 13 15 0 (Route.bc (Route.ab part339)) (Route.bc (Route.ab part357))))
private theorem part359 : Route 11 14 26 18 0 119 56 :=
  (Route.bc (Route.split 11 26 7 7 9 9 0 0 28 28 119 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part358))))
private theorem part360 : Route 2 8 12 2 4 9 6 :=
  (Route.bc (Route.split 2 12 4 4 1 1 2 2 3 3 9 (Route.bc part138) (Route.bc part138)))
private theorem part361 : Route 2 12 14 3 7 11 8 :=
  (Route.split 2 12 6 8 1 2 3 4 5 6 8 (Route.bc part139) (Route.bc part360))
private theorem part362 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41)))
private theorem part363 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part362 part168)
private theorem part364 : Route 3 4 14 1 1 19 5 :=
  (Route.split 3 4 6 8 0 1 0 1 9 10 5 part93 part363)
private theorem part365 : Route 3 6 8 0 2 11 9 :=
  (Route.split 3 6 4 4 0 0 0 2 6 5 9 (Route.bc part93) (Route.bc part167))
private theorem part366 : Route 3 4 8 0 4 11 5 :=
  (Route.split 3 4 2 6 0 0 2 2 2 9 5 (Route.bc (Route.ab part82)) part167)
private theorem part367 : Route 3 8 8 1 5 10 10 :=
  (Route.split 3 8 4 4 0 1 4 1 5 5 10 (Route.bc part366) (Route.bc part363))
private theorem part368 : Route 3 8 14 1 7 19 10 :=
  (Route.split 3 8 6 8 0 1 2 5 9 10 10 (Route.bc part365) part367)
private theorem part369 : Route 3 12 14 2 8 18 15 :=
  (Route.bc (Route.split 3 14 4 8 1 1 1 7 5 10 18 (Route.bc part364) (Route.bc part368)))
private theorem part370 : Route 5 12 14 5 5 29 23 :=
  (Route.ab (Route.bc (Route.split 12 14 2 3 3 2 11 18 8 15 5 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part369)))))
private theorem part371 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part42)) (Route.bc part167))
private theorem part372 : Route 3 6 14 0 4 19 9 :=
  (Route.split 3 6 6 8 0 0 2 2 8 11 9 part371 part365)
private theorem part373 : Route 2 3 14 1 18 1 2 :=
  (Route.split 2 3 7 7 0 1 9 9 1 0 2 part296 part79)
private theorem part374 : Route 3 4 14 2 2 17 4 :=
  (Route.bc (Route.split 3 14 2 2 1 1 1 1 2 2 17 (Route.bc (Route.ab part373)) (Route.bc (Route.ab part373))))
private theorem part375 : Route 3 6 14 3 3 16 6 :=
  (Route.bc (Route.split 3 14 2 4 1 2 1 2 2 4 16 (Route.bc (Route.ab part373)) (Route.bc part374)))
private theorem part376 : Route 3 12 14 3 7 16 15 :=
  (Route.bc (Route.split 3 14 6 6 0 3 4 3 9 6 16 (Route.bc part372) (Route.bc part375)))
private theorem part377 : Route 6 12 14 5 5 34 30 :=
  (Route.ab (Route.bc (Route.split 12 14 3 3 2 3 18 16 15 15 5 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part376)))))
private theorem part378 : Route 11 12 14 10 0 63 53 :=
  (Route.ab (Route.bc (Route.split 12 14 5 6 5 5 29 34 23 30 0 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part377)))))
private theorem part379 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part380 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part379)
private theorem part381 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part380)
private theorem part382 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part381) (Route.bc (Route.ab part5))))
private theorem part383 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 1 2 1 0 2 (Route.bc (Route.ab part382)) (Route.bc (Route.ab part20)))))
private theorem part384 : Route 2 2 5 0 4 4 1 :=
  (Route.split 2 2 2 3 0 0 1 3 2 2 1 (Route.bc part54) (Route.ab part383))
private theorem part385 : Route 2 2 5 0 4 6 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 0 3 3 0 0 4 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part271)))))
private theorem part386 : Route 2 4 5 0 10 4 1 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 6 1 0 4 (Route.bc part384) (Route.bc (Route.ab part385))))
private theorem part387 : Route 4 4 5 0 9 10 1 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 5 1 0 10 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part48))))
private theorem part388 : Route 4 5 6 0 14 1 10 :=
  (Route.split 4 5 2 4 0 0 5 9 0 1 10 (Route.bc (Route.ab part48)) (Route.bc part387))
private theorem part389 : Route 4 6 11 1 30 21 0 :=
  (Route.split 4 6 5 6 0 1 14 16 10 11 0 (Route.bc part388) (Route.bc part162))
private theorem part390 : Route 6 7 11 2 36 29 0 :=
  (Route.bc (Route.split 6 11 3 4 1 1 15 21 0 0 29 (Route.bc (Route.ab part248)) (Route.bc (Route.ab part389))))
private theorem part391 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part1 part4)
private theorem part392 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part391))))
private theorem part393 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part16 part24)
private theorem part394 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 0 1 6 3 0 0 0 (Route.bc part392) (Route.bc part393))
private theorem part395 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14)))
private theorem part396 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part395)))))
private theorem part397 : Route 4 4 4 0 0 6 10 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 0 5 5 6 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part15))))
private theorem part398 : Route 4 4 7 1 0 9 9 :=
  (Route.split 4 4 3 4 1 0 0 0 3 6 9 (Route.bc (Route.ab part396)) part397)
private theorem part399 : Route 1 3 7 0 12 3 0 :=
  (Route.split 1 3 3 4 0 0 6 6 1 2 0 (Route.bc part69) part18)
private theorem part400 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part4 part4)
private theorem part401 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part5 part400)
private theorem part402 : Route 1 2 7 0 8 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part401)) (Route.bc (Route.ab part401))))
private theorem part403 : Route 1 4 7 0 16 3 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 8 8 0 0 3 (Route.bc part402) (Route.bc part402)))
private theorem part404 : Route 1 7 7 0 28 0 3 :=
  (Route.split 1 7 3 4 0 0 12 16 0 0 3 (Route.bc part399) (Route.bc part403))
private theorem part405 : Route 2 7 7 0 28 0 6 :=
  (Route.ab (Route.bc (Route.split 7 7 1 1 0 0 0 0 3 3 28 (Route.bc (Route.ab part404)) (Route.bc (Route.ab part404)))))
private theorem part406 : Route 1 3 4 0 9 1 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 3 6 0 0 1 (Route.bc (Route.ab part391)) (Route.bc part392)))
private theorem part407 : Route 2 3 4 0 9 2 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 1 1 0 0 9 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part406)))))
private theorem part408 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part391) (Route.bc part391)))
private theorem part409 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part408)))))
private theorem part410 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part409)))
private theorem part411 : Route 2 4 7 0 19 1 2 :=
  (Route.split 2 4 3 4 0 0 9 10 0 1 2 (Route.bc part407) part410)
private theorem part412 : Route 2 7 7 0 28 1 5 :=
  (Route.bc (Route.split 2 7 3 4 0 0 9 19 3 2 1 (Route.bc part296) (Route.bc part411)))
private theorem part413 : Route 4 7 7 0 28 1 11 :=
  (Route.ab (Route.bc (Route.split 7 7 2 2 0 0 0 1 6 5 28 (Route.bc (Route.ab part405)) (Route.bc (Route.ab part412)))))
private theorem part414 : Route 4 7 11 1 37 20 0 :=
  (Route.split 4 7 4 7 1 0 9 28 9 11 0 (Route.bc (Route.ab part398)) (Route.bc part413))
private theorem part415 : Route 7 8 11 2 40 36 0 :=
  (Route.bc (Route.split 7 11 4 4 1 1 20 20 0 0 36 (Route.bc (Route.ab part414)) (Route.bc (Route.ab part414))))
private theorem part416 : Route 7 11 14 4 69 0 34 :=
  (Route.split 7 11 6 8 2 2 29 40 0 0 34 (Route.bc (Route.ab part390)) (Route.bc part415))
private theorem part417 : Route 6 7 11 4 32 26 0 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 2 2 13 13 0 0 32 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part290)))))
private theorem part418 : Route 2 4 4 0 8 0 4 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 0 0 2 2 8 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part190)))))
private theorem part419 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part418)) (Route.bc (Route.ab part129)))
private theorem part420 : Route 4 4 7 0 1 13 8 :=
  (Route.split 4 4 3 4 0 0 0 1 6 7 8 (Route.bc (Route.ab part189)) part419)
private theorem part421 : Route 2 4 7 1 12 0 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 6 6 2 1 0 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part185))))
private theorem part422 : Route 4 4 7 2 0 11 6 :=
  (Route.bc (Route.split 4 7 2 2 1 1 0 0 3 3 11 (Route.bc (Route.ab part421)) (Route.bc (Route.ab part421))))
private theorem part423 : Route 4 7 8 2 1 14 11 :=
  (Route.split 4 7 4 4 0 2 1 0 8 6 11 (Route.bc part420) (Route.bc part422))
private theorem part424 : Route 3 3 8 0 1 15 3 :=
  (Route.split 3 3 4 4 0 0 0 1 8 7 3 part250 part200)
private theorem part425 : Route 3 4 4 0 0 4 8 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 0 4 4 4 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part204))))
private theorem part426 : Route 3 4 8 1 1 14 3 :=
  (Route.split 3 4 4 4 0 1 0 1 8 6 3 (Route.bc part425) (Route.bc part205))
private theorem part427 : Route 3 7 8 1 2 14 6 :=
  (Route.bc (Route.split 3 8 3 4 0 1 1 1 3 3 14 (Route.bc part424) (Route.bc part426)))
private theorem part428 : Route 4 4 8 0 0 12 10 :=
  (Route.bc (Route.split 4 8 2 2 0 0 0 0 5 5 12 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30))))
private theorem part429 : Route 4 7 8 0 3 12 16 :=
  (Route.bc (Route.split 4 8 3 4 0 0 3 0 6 10 12 (Route.bc (Route.ab part35)) (Route.bc part428)))
private theorem part430 : Route 7 7 8 1 2 26 22 :=
  (Route.ab (Route.bc (Route.split 7 8 3 4 1 0 14 12 6 16 2 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part429)))))
private theorem part431 : Route 7 8 11 3 40 33 0 :=
  (Route.split 7 8 4 7 2 1 14 26 11 22 0 (Route.bc (Route.ab part423)) (Route.bc (Route.ab part430)))
private theorem part432 : Route 7 11 14 7 66 0 29 :=
  (Route.split 7 11 6 8 4 3 26 40 0 0 29 (Route.bc (Route.ab part417)) (Route.bc part431))
private theorem part433 : Route 11 14 14 11 0 62 63 :=
  (Route.bc (Route.split 11 14 7 7 4 7 0 0 34 29 62 (Route.bc (Route.ab part416)) (Route.bc (Route.ab part432))))
private theorem part434 : Route 11 14 26 21 0 116 52 :=
  (Route.split 11 14 12 14 10 11 0 0 53 63 52 (Route.bc part378) (Route.bc part433))
private theorem part435 : Route 11 26 28 39 0 108 98 :=
  (Route.split 11 26 14 14 18 21 0 0 56 52 98 (Route.bc part359) (Route.bc part434))
private theorem part436 : Route 11 14 27 16 0 128 58 :=
  (Route.bc (Route.split 11 27 7 7 8 8 0 0 29 29 128 (Route.bc (Route.ab part311)) (Route.bc (Route.ab part311))))
private theorem part437 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part2 part391)
private theorem part438 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part437) (Route.bc part437)))
private theorem part439 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part437) (Route.bc part438)))
private theorem part440 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part104 part346)
private theorem part441 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part439)) (Route.bc (Route.ab part440))))
private theorem part442 : Route 4 7 7 1 3 12 12 :=
  (Route.split 4 7 3 4 1 0 2 1 4 8 12 (Route.bc (Route.ab part441)) (Route.bc part420))
private theorem part443 : Route 4 7 11 1 4 20 12 :=
  (Route.split 4 7 4 7 0 1 1 3 8 12 12 (Route.bc part420) part442)
private theorem part444 : Route 3 7 11 2 3 9 11 :=
  (Route.split 3 7 4 7 1 1 1 2 3 6 11 (Route.bc part206) part207)
private theorem part445 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part90 part33)
private theorem part446 : Route 3 4 7 0 10 3 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 5 5 3 3 3 (Route.bc (Route.ab part445)) (Route.bc (Route.ab part445))))
private theorem part447 : Route 4 7 7 1 3 9 15 :=
  (Route.bc (Route.split 4 7 3 4 0 1 3 0 6 9 9 (Route.bc (Route.ab part446)) (Route.bc part398)))
private theorem part448 : Route 4 7 11 2 3 24 8 :=
  (Route.split 4 7 4 7 1 1 0 3 9 15 8 (Route.bc part398) (Route.bc part447))
private theorem part449 : Route 7 7 11 4 1 33 19 :=
  (Route.ab (Route.bc (Route.split 7 11 3 4 2 2 9 24 11 8 1 (Route.bc (Route.ab part444)) (Route.bc (Route.ab part448)))))
private theorem part450 : Route 7 11 11 5 53 0 31 :=
  (Route.bc (Route.split 7 11 4 7 1 4 20 33 12 19 0 (Route.bc (Route.ab part443)) (Route.bc (Route.ab part449))))
private theorem part451 : Route 7 11 16 6 80 0 30 :=
  (Route.split 7 11 8 8 3 3 40 40 0 0 30 (Route.bc part431) (Route.bc part431))
private theorem part452 : Route 7 11 27 11 133 0 25 :=
  (Route.split 7 11 11 16 5 6 53 80 0 0 25 part450 part451)
private theorem part453 : Route 11 14 27 19 0 125 54 :=
  (Route.bc (Route.split 11 27 7 7 8 11 0 0 29 25 125 (Route.bc (Route.ab part311)) (Route.bc (Route.ab part452))))
private theorem part454 : Route 11 27 28 35 0 112 109 :=
  (Route.split 11 27 14 14 16 19 0 0 58 54 109 (Route.bc part436) (Route.bc part453))
private theorem part455 : Route 11 28 53 74 0 207 73 :=
  (Route.split 11 28 26 27 39 35 0 0 98 109 73 (Route.bc part435) (Route.bc part454))
private theorem part456 : Route 3 6 12 0 4 18 8 :=
  (Route.split 3 6 6 6 0 0 2 2 9 9 8 (Route.bc part371) (Route.bc part371))
private theorem part457 : Route 5 6 12 1 3 28 13 :=
  (Route.ab (Route.bc (Route.split 6 12 2 3 1 0 10 18 5 8 3 (Route.bc (Route.ab part139)) (Route.bc (Route.ab part456)))))
private theorem part458 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part46 part66)
private theorem part459 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part13) part78)
private theorem part460 : Route 2 5 5 1 10 0 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 6 2 2 0 (Route.bc (Route.ab part458)) (Route.bc part459)))
private theorem part461 : Route 2 5 9 1 20 0 4 :=
  (Route.split 2 5 4 5 0 1 10 10 0 0 4 (Route.bc part48) part460)
private theorem part462 : Route 4 5 9 2 19 0 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 0 0 4 4 19 (Route.bc (Route.ab part461)) (Route.bc (Route.ab part461)))))
private theorem part463 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 1 2 7 6 3 part200 part331)
private theorem part464 : Route 3 5 8 0 19 3 6 :=
  (Route.bc (Route.split 3 8 2 3 0 0 6 13 3 3 3 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part463))))
private theorem part465 : Route 5 8 9 2 3 19 17 :=
  (Route.split 5 8 3 6 0 2 3 0 6 13 17 (Route.bc (Route.ab part464)) (Route.bc part96))
private theorem part466 : Route 5 9 12 4 3 25 17 :=
  (Route.split 5 9 4 8 2 2 0 3 8 17 17 (Route.bc (Route.ab part462)) (Route.bc part465))
private theorem part467 : Route 5 12 15 5 6 30 24 :=
  (Route.split 5 12 6 9 1 4 3 3 13 17 24 (Route.bc part457) (Route.bc part466))
private theorem part468 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc part105) (Route.bc part105))
private theorem part469 : Route 3 5 9 0 3 9 9 :=
  (Route.split 3 5 3 6 0 0 1 2 3 6 9 (Route.bc part105) part468)
private theorem part470 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part20) part102)
private theorem part471 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part470)) (Route.bc (Route.ab part470)))))
private theorem part472 : Route 3 4 5 0 0 5 8 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 4 4 5 (Route.bc (Route.ab part471)) (Route.bc (Route.ab part471))))
private theorem part473 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part58) part78)
private theorem part474 : Route 3 3 5 2 1 3 3 :=
  (Route.bc (Route.split 3 5 1 2 0 2 0 1 2 1 3 (Route.bc (Route.ab part470)) (Route.bc (Route.ab part473))))
private theorem part475 : Route 3 5 5 2 1 3 7 :=
  (Route.bc (Route.split 3 5 2 3 0 2 0 1 4 3 3 (Route.bc (Route.ab part471)) (Route.bc part474)))
private theorem part476 : Route 3 5 9 2 1 15 3 :=
  (Route.split 3 5 4 5 0 2 0 1 8 7 3 (Route.bc part472) (Route.bc part475))
private theorem part477 : Route 5 6 9 2 24 1 12 :=
  (Route.bc (Route.split 5 9 3 3 0 2 9 15 9 3 1 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part476))))
private theorem part478 : Route 3 6 7 0 2 13 6 :=
  (Route.bc (Route.split 3 7 3 3 0 0 1 1 3 3 13 (Route.bc part201) (Route.bc part201)))
private theorem part479 : Route 3 7 9 0 3 9 13 :=
  (Route.split 3 7 3 6 0 0 1 2 3 6 13 (Route.bc part201) (Route.bc part478))
private theorem part480 : Route 3 4 9 1 1 16 3 :=
  (Route.split 3 4 4 5 0 1 0 1 8 8 3 (Route.bc part425) part347)
private theorem part481 : Route 3 7 9 1 2 16 6 :=
  (Route.bc (Route.split 3 9 3 4 0 1 1 1 3 3 16 (Route.bc part251) (Route.bc part480)))
private theorem part482 : Route 6 7 9 1 2 25 19 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 0 1 9 16 13 6 2 (Route.bc (Route.ab part479)) (Route.bc (Route.ab part481)))))
private theorem part483 : Route 6 9 12 3 3 31 23 :=
  (Route.split 6 9 5 7 2 1 1 2 12 19 23 (Route.bc (Route.ab part477)) (Route.bc part482))
private theorem part484 : Route 6 12 15 6 5 37 28 :=
  (Route.split 6 12 6 9 3 3 2 3 14 23 28 (Route.bc part179) (Route.bc part483))
private theorem part485 : Route 11 12 15 11 0 67 52 :=
  (Route.ab (Route.bc (Route.split 12 15 5 6 5 6 30 37 24 28 0 (Route.bc (Route.ab part467)) (Route.bc (Route.ab part484)))))
private theorem part486 : Route 11 14 15 12 0 66 62 :=
  (Route.bc (Route.split 11 15 7 7 6 6 0 0 31 31 66 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part310))))
private theorem part487 : Route 11 15 26 23 0 114 55 :=
  (Route.split 11 15 12 14 11 12 0 0 52 62 55 (Route.bc part485) (Route.bc part486))
private theorem part488 : Route 11 26 29 41 0 111 96 :=
  (Route.split 11 26 14 15 18 23 0 0 56 55 96 (Route.bc part359) (Route.bc part487))
private theorem part489 : Route 4 6 11 2 28 19 0 :=
  (Route.bc (Route.split 4 11 3 3 1 1 14 14 0 0 19 (Route.bc (Route.ab part289)) (Route.bc (Route.ab part289))))
private theorem part490 : Route 4 11 13 3 65 0 18 :=
  (Route.split 4 11 6 7 2 1 28 37 0 0 18 (Route.bc part489) (Route.bc part414))
private theorem part491 : Route 4 11 14 2 74 0 19 :=
  (Route.split 4 11 7 7 1 1 37 37 0 0 19 (Route.bc part414) (Route.bc part414))
private theorem part492 : Route 4 11 27 5 139 0 16 :=
  (Route.split 4 11 13 14 3 2 65 74 0 0 16 part490 part491)
private theorem part493 : Route 8 11 27 10 134 0 32 :=
  (Route.ab (Route.bc (Route.split 11 27 4 4 5 5 0 0 16 16 134 (Route.bc (Route.ab part492)) (Route.bc (Route.ab part492)))))
private theorem part494 : Route 11 15 27 18 0 126 61 :=
  (Route.bc (Route.split 11 27 7 8 8 10 0 0 29 32 126 (Route.bc (Route.ab part311)) (Route.bc (Route.ab part493))))
private theorem part495 : Route 11 27 29 37 0 115 107 :=
  (Route.split 11 27 14 15 19 18 0 0 54 61 107 (Route.bc part453) (Route.bc part494))
private theorem part496 : Route 11 29 53 78 0 203 74 :=
  (Route.split 11 29 26 27 41 37 0 0 96 107 74 (Route.bc part488) (Route.bc part495))
private theorem part497 : Route 11 53 57 152 0 147 129 :=
  (Route.split 11 53 28 29 74 78 0 0 73 74 129 (Route.bc part455) (Route.bc part496))
private theorem part498 : Route 11 53 107 281 0 281 0 :=
  (Route.split 11 53 50 57 129 152 0 0 134 147 0 (Route.bc part317) part497)
private theorem part499 : Route 11 106 107 562 0 0 0 :=
  (Route.bc (Route.split 11 107 53 53 281 281 0 0 0 0 0 (Route.bc part498) (Route.bc part498)))
theorem route_11_106_107 : Route 11 106 107 562 0 0 0 := part499
private theorem part500 : Route 1 2 8 0 8 0 1 :=
  (Route.split 1 2 4 4 0 0 4 4 0 0 1 part180 part180)
private theorem part501 : Route 2 2 8 0 0 8 2 :=
  (Route.bc (Route.split 2 8 1 1 0 0 0 0 1 1 8 (Route.bc (Route.ab part500)) (Route.bc (Route.ab part500))))
private theorem part502 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part293 part458)
private theorem part503 : Route 2 2 17 0 1 16 2 :=
  (Route.split 2 2 8 9 0 0 0 1 8 8 2 part501 part502)
private theorem part504 : Route 2 4 17 0 2 16 4 :=
  (Route.bc (Route.split 2 17 2 2 0 0 1 1 2 2 16 (Route.bc part503) (Route.bc part503)))
private theorem part505 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part46 part58)
private theorem part506 : Route 2 2 9 1 0 8 1 :=
  (Route.split 2 2 4 5 0 1 0 0 4 4 1 part293 part505)
private theorem part507 : Route 2 2 17 1 1 15 1 :=
  (Route.split 2 2 8 9 0 1 1 0 7 8 1 part294 part506)
private theorem part508 : Route 2 4 17 1 2 15 3 :=
  (Route.bc (Route.split 2 17 2 2 0 1 1 1 2 1 15 (Route.bc part503) (Route.bc part507)))
private theorem part509 : Route 2 8 17 1 4 15 7 :=
  (Route.bc (Route.split 2 17 4 4 0 1 2 2 4 3 15 (Route.bc part504) (Route.bc part508)))
private theorem part510 : Route 4 8 17 2 3 30 14 :=
  (Route.ab (Route.bc (Route.split 8 17 2 2 1 1 15 15 7 7 3 (Route.bc (Route.ab part509)) (Route.bc (Route.ab part509)))))
private theorem part511 : Route 1 4 10 0 20 0 2 :=
  (Route.bc (Route.split 1 10 2 2 0 0 10 10 1 1 0 (Route.bc part110) (Route.bc part110)))
private theorem part512 : Route 2 4 10 0 20 0 4 :=
  (Route.ab (Route.bc (Route.split 4 10 1 1 0 0 0 0 2 2 20 (Route.bc (Route.ab part511)) (Route.bc (Route.ab part511)))))
private theorem part513 : Route 2 7 10 0 35 0 7 :=
  (Route.bc (Route.split 2 10 3 4 0 0 15 20 3 4 0 (Route.bc part112) (Route.bc part512)))
private theorem part514 : Route 4 7 10 0 35 0 14 :=
  (Route.ab (Route.bc (Route.split 7 10 2 2 0 0 0 0 7 7 35 (Route.bc (Route.ab part513)) (Route.bc (Route.ab part513)))))
private theorem part515 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 5 5 0 1 6 6 1 0 2 part344 part459)
private theorem part516 : Route 2 4 10 1 21 1 2 :=
  (Route.split 2 4 4 6 0 1 10 11 0 1 2 part395 part144)
private theorem part517 : Route 2 7 10 2 33 0 4 :=
  (Route.bc (Route.split 2 10 3 4 1 1 12 21 2 2 0 (Route.bc part515) (Route.bc part516)))
private theorem part518 : Route 4 7 10 2 33 0 11 :=
  (Route.ab (Route.bc (Route.split 7 10 2 2 0 2 0 0 7 4 33 (Route.bc (Route.ab part513)) (Route.bc (Route.ab part517)))))
private theorem part519 : Route 7 8 10 2 0 33 25 :=
  (Route.bc (Route.split 7 10 4 4 0 2 0 0 14 11 33 (Route.bc (Route.ab part514)) (Route.bc (Route.ab part518))))
private theorem part520 : Route 7 8 17 3 2 55 24 :=
  (Route.split 7 8 7 10 1 2 2 0 22 33 24 (Route.bc part430) part519)
private theorem part521 : Route 8 11 17 5 85 0 38 :=
  (Route.bc (Route.split 8 17 4 7 2 3 30 55 14 24 0 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part520))))
private theorem part522 : Route 4 5 8 0 20 0 10 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 0 0 0 5 5 20 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part49)))))
private theorem part523 : Route 5 8 8 1 1 18 19 :=
  (Route.split 5 8 4 4 0 1 0 1 10 8 19 (Route.bc (Route.ab part522)) (Route.bc (Route.ab part62)))
private theorem part524 : Route 5 8 11 1 4 25 18 :=
  (Route.split 5 8 3 8 0 1 3 1 6 19 18 (Route.bc (Route.ab part464)) (Route.bc part523))
private theorem part525 : Route 5 8 19 2 5 44 17 :=
  (Route.split 5 8 8 11 1 1 1 4 19 25 17 (Route.bc part523) part524)
private theorem part526 : Route 4 4 6 0 12 12 0 :=
  (Route.bc (Route.split 4 6 2 2 0 0 6 6 0 0 12 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part302))))
private theorem part527 : Route 4 5 6 1 13 11 0 :=
  (Route.bc (Route.split 4 6 2 3 0 1 6 7 0 0 11 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part161))))
private theorem part528 : Route 4 6 9 1 25 0 11 :=
  (Route.split 4 6 4 5 0 1 12 13 0 0 11 (Route.bc part526) (Route.bc part527))
private theorem part529 : Route 6 8 9 2 0 24 22 :=
  (Route.bc (Route.split 6 9 4 4 1 1 0 0 11 11 24 (Route.bc (Route.ab part528)) (Route.bc (Route.ab part528))))
private theorem part530 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part109))))
private theorem part531 : Route 2 2 10 0 1 9 2 :=
  (Route.split 2 2 5 5 0 0 0 1 5 4 2 part530 part458)
private theorem part532 : Route 2 4 10 0 2 9 4 :=
  (Route.bc (Route.split 2 10 2 2 0 0 1 1 2 2 9 (Route.bc part531) (Route.bc part531)))
private theorem part533 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 5 5 0 1 1 0 4 4 1 part458 part505)
private theorem part534 : Route 2 4 10 1 2 8 3 :=
  (Route.bc (Route.split 2 10 2 2 0 1 1 1 2 1 8 (Route.bc part531) (Route.bc part533)))
private theorem part535 : Route 2 8 10 1 4 8 7 :=
  (Route.bc (Route.split 2 10 4 4 0 1 2 2 4 3 8 (Route.bc part532) (Route.bc part534)))
private theorem part536 : Route 4 8 10 2 3 16 14 :=
  (Route.ab (Route.bc (Route.split 8 10 2 2 1 1 8 8 7 7 3 (Route.bc (Route.ab part535)) (Route.bc (Route.ab part535)))))
private theorem part537 : Route 6 8 10 3 2 24 21 :=
  (Route.ab (Route.bc (Route.split 8 10 2 4 1 2 8 16 7 14 2 (Route.bc (Route.ab part535)) (Route.bc (Route.ab part536)))))
private theorem part538 : Route 6 8 19 5 2 48 19 :=
  (Route.split 6 8 9 10 2 3 0 2 24 24 19 part529 part537)
private theorem part539 : Route 8 11 19 7 92 0 36 :=
  (Route.bc (Route.split 8 19 5 6 2 5 44 48 17 19 0 (Route.bc (Route.ab part525)) (Route.bc (Route.ab part538))))
private theorem part540 : Route 8 11 36 12 177 0 31 :=
  (Route.split 8 11 17 19 5 7 85 92 0 0 31 part521 part539)
private theorem part541 : Route 2 2 11 0 11 11 0 :=
  (Route.split 2 2 5 6 0 0 5 6 5 6 0 part47 part303)
private theorem part542 : Route 2 4 11 0 22 11 0 :=
  (Route.bc (Route.split 2 11 2 2 0 0 11 11 0 0 11 (Route.bc part541) (Route.bc part541)))
private theorem part543 : Route 2 8 11 0 44 11 0 :=
  (Route.bc (Route.split 2 11 4 4 0 0 22 22 0 0 11 (Route.bc part542) (Route.bc part542)))
private theorem part544 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part41 part344)
private theorem part545 : Route 2 5 9 0 20 1 5 :=
  (Route.bc (Route.split 2 9 2 3 0 0 8 12 2 3 1 (Route.bc (Route.ab part502)) (Route.bc part544)))
private theorem part546 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 part41 part459)
private theorem part547 : Route 2 6 9 1 24 0 5 :=
  (Route.bc (Route.split 2 9 3 3 0 1 12 12 3 2 0 (Route.bc part544) (Route.bc part546)))
private theorem part548 : Route 2 9 11 1 44 10 0 :=
  (Route.split 2 9 5 6 0 1 20 24 5 5 0 (Route.bc part545) (Route.bc part547))
private theorem part549 : Route 2 11 17 1 88 0 10 :=
  (Route.split 2 11 8 9 0 1 44 44 0 0 10 (Route.bc part543) (Route.bc part548))
private theorem part550 : Route 1 5 6 0 15 3 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 6 9 0 0 3 (Route.bc part155) (Route.bc part125)))
private theorem part551 : Route 1 6 10 0 30 0 3 :=
  (Route.split 1 6 5 5 0 0 15 15 0 0 3 (Route.bc part550) (Route.bc part550))
private theorem part552 : Route 2 6 10 0 30 0 6 :=
  (Route.ab (Route.bc (Route.split 6 10 1 1 0 0 0 0 3 3 30 (Route.bc (Route.ab part551)) (Route.bc (Route.ab part551)))))
private theorem part553 : Route 2 10 11 0 55 11 0 :=
  (Route.split 2 10 5 6 0 0 25 30 5 6 0 (Route.bc part113) (Route.bc part552))
private theorem part554 : Route 2 11 19 1 99 0 10 :=
  (Route.split 2 11 9 10 1 0 44 55 0 0 10 (Route.bc part548) (Route.bc part553))
private theorem part555 : Route 2 11 36 2 187 0 9 :=
  (Route.split 2 11 17 19 1 1 88 99 0 0 9 part549 part554)
private theorem part556 : Route 4 11 36 4 185 0 18 :=
  (Route.ab (Route.bc (Route.split 11 36 2 2 2 2 0 0 9 9 185 (Route.bc (Route.ab part555)) (Route.bc (Route.ab part555)))))
private theorem part557 : Route 1 5 5 0 20 0 1 :=
  (Route.split 1 5 2 3 0 0 8 12 0 0 1 (Route.bc part234) (Route.bc part235))
private theorem part558 : Route 2 5 5 0 20 0 2 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 1 1 20 (Route.bc (Route.ab part557)) (Route.bc (Route.ab part557)))))
private theorem part559 : Route 4 5 5 0 20 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 0 2 2 20 (Route.bc (Route.ab part558)) (Route.bc (Route.ab part558)))))
private theorem part560 : Route 2 5 5 0 20 1 1 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 1 1 0 20 (Route.bc (Route.ab part557)) (Route.bc (Route.ab (Route.bc part557))))))
private theorem part561 : Route 4 5 5 0 20 1 3 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 2 1 20 (Route.bc (Route.ab part558)) (Route.bc (Route.ab part560)))))
private theorem part562 : Route 5 5 8 0 1 7 20 :=
  (Route.split 5 5 4 4 0 0 0 1 4 3 20 (Route.bc (Route.ab part559)) (Route.bc (Route.ab part561)))
private theorem part563 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part2) (Route.bc part2)))
private theorem part564 : Route 2 2 3 0 0 6 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 3 3 0 0 0 (Route.bc (Route.ab part563)) (Route.bc (Route.ab part563)))))
private theorem part565 : Route 2 2 6 0 3 9 0 :=
  (Route.split 2 2 3 3 0 0 0 3 6 3 0 part564 part13)
private theorem part566 : Route 2 4 6 0 18 3 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 9 9 0 0 3 (Route.bc (Route.ab part565)) (Route.bc (Route.ab part565))))
private theorem part567 : Route 2 6 8 0 36 0 3 :=
  (Route.split 2 6 4 4 0 0 18 18 0 0 3 (Route.bc part566) (Route.bc part566))
private theorem part568 : Route 1 2 6 0 10 1 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 5 5 0 0 1 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6))))
private theorem part569 : Route 1 4 6 0 20 1 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 10 10 0 0 1 (Route.bc part568) (Route.bc part568)))
private theorem part570 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part68) (Route.bc part57))
private theorem part571 : Route 1 4 6 1 15 0 0 :=
  (Route.split 1 4 3 3 0 1 9 6 0 0 0 (Route.bc part406) (Route.bc part570))
private theorem part572 : Route 1 6 8 1 35 0 0 :=
  (Route.split 1 6 4 4 0 1 20 15 0 0 0 (Route.bc part569) (Route.bc part571))
private theorem part573 : Route 3 6 8 1 35 0 3 :=
  (Route.ab (Route.bc (Route.split 6 8 1 2 1 0 0 0 0 3 35 (Route.bc (Route.ab part572)) (Route.bc (Route.ab part567)))))
private theorem part574 : Route 5 6 8 1 35 0 6 :=
  (Route.ab (Route.bc (Route.split 6 8 2 3 0 1 0 0 3 3 35 (Route.bc (Route.ab part567)) (Route.bc (Route.ab part573)))))
private theorem part575 : Route 5 8 11 1 42 26 0 :=
  (Route.split 5 8 5 6 0 1 7 35 20 6 0 (Route.bc (Route.ab part562)) (Route.bc part574))
private theorem part576 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 3 5 5 3 1 (Route.bc (Route.ab part104)) (Route.bc (Route.ab (Route.bc part104))))
private theorem part577 : Route 3 3 11 1 13 15 0 :=
  (Route.split 3 3 5 6 1 0 5 8 7 8 0 part277 part576)
private theorem part578 : Route 3 9 11 2 43 14 0 :=
  (Route.bc (Route.split 3 11 3 6 1 1 13 30 0 0 14 (Route.bc part577) (Route.bc part248)))
private theorem part579 : Route 5 9 11 3 42 24 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 1 2 10 14 0 0 42 (Route.bc (Route.ab part548)) (Route.bc (Route.ab part578)))))
private theorem part580 : Route 5 11 17 4 84 0 23 :=
  (Route.split 5 11 8 9 1 3 42 42 0 0 23 (Route.bc part575) (Route.bc part579))
private theorem part581 : Route 3 5 11 1 26 14 0 :=
  (Route.bc (Route.split 3 11 2 3 0 1 12 14 0 0 14 (Route.bc (Route.ab part286)) (Route.bc part279)))
private theorem part582 : Route 5 11 11 2 56 0 25 :=
  (Route.split 5 11 3 8 1 1 14 42 0 0 25 (Route.bc (Route.ab part581)) (Route.bc part575))
private theorem part583 : Route 5 11 19 3 98 0 24 :=
  (Route.split 5 11 8 11 1 2 42 56 0 0 24 (Route.bc part575) part582)
private theorem part584 : Route 5 11 36 7 182 0 20 :=
  (Route.split 5 11 17 19 4 3 84 98 0 0 20 part580 part583)
private theorem part585 : Route 9 11 36 11 178 0 38 :=
  (Route.ab (Route.bc (Route.split 11 36 4 5 4 7 0 0 18 20 178 (Route.bc (Route.ab part556)) (Route.bc (Route.ab part584)))))
private theorem part586 : Route 11 17 36 23 0 166 69 :=
  (Route.bc (Route.split 11 36 8 9 12 11 0 0 31 38 166 (Route.bc (Route.ab part540)) (Route.bc (Route.ab part585))))
private theorem part587 : Route 11 18 36 22 0 167 76 :=
  (Route.bc (Route.split 11 36 9 9 11 11 0 0 38 38 167 (Route.bc (Route.ab part585)) (Route.bc (Route.ab part585))))
private theorem part588 : Route 11 35 36 45 0 144 145 :=
  (Route.bc (Route.split 11 36 17 18 23 22 0 0 69 76 144 (Route.bc part586) (Route.bc part587)))
private theorem part589 : Route 3 4 10 1 1 13 5 :=
  (Route.split 3 4 4 6 0 1 0 1 6 7 5 part362 part169)
private theorem part590 : Route 4 5 10 1 22 1 9 :=
  (Route.bc (Route.split 4 10 2 3 0 1 9 13 4 5 1 (Route.bc (Route.ab part532)) (Route.bc (Route.ab part589))))
private theorem part591 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part21)) part165)
private theorem part592 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part68) part69)
private theorem part593 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part592)) (Route.bc (Route.ab part592)))))
private theorem part594 : Route 2 3 10 0 17 2 2 :=
  (Route.split 2 3 5 5 0 0 7 10 2 0 2 part591 part593)
private theorem part595 : Route 2 6 10 1 29 1 4 :=
  (Route.bc (Route.split 2 10 3 3 0 1 17 12 2 2 1 (Route.bc part594) (Route.bc part515)))
private theorem part596 : Route 4 6 10 1 29 1 10 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 0 1 0 1 6 4 29 (Route.bc (Route.ab part552)) (Route.bc (Route.ab part595)))))
private theorem part597 : Route 4 10 11 2 51 19 0 :=
  (Route.split 4 10 5 6 1 1 22 29 9 10 0 (Route.bc part590) (Route.bc part596))
private theorem part598 : Route 4 11 17 3 88 0 18 :=
  (Route.split 4 11 7 10 1 2 37 51 0 0 18 (Route.bc part414) (Route.bc part597))
private theorem part599 : Route 8 11 17 6 85 0 36 :=
  (Route.ab (Route.bc (Route.split 11 17 4 4 3 3 0 0 18 18 85 (Route.bc (Route.ab part598)) (Route.bc (Route.ab part598)))))
private theorem part600 : Route 2 4 12 0 2 11 4 :=
  (Route.bc (Route.split 2 12 2 2 0 0 1 1 2 2 11 (Route.bc part135) (Route.bc part135)))
private theorem part601 : Route 3 4 12 1 1 16 5 :=
  (Route.split 3 4 6 6 0 1 0 1 9 7 5 part93 part169)
private theorem part602 : Route 4 5 12 1 27 1 9 :=
  (Route.bc (Route.split 4 12 2 3 0 1 11 16 4 5 1 (Route.bc (Route.ab part600)) (Route.bc (Route.ab part601))))
private theorem part603 : Route 5 8 12 2 2 26 18 :=
  (Route.bc (Route.split 5 12 4 4 1 1 1 1 9 9 26 (Route.bc (Route.ab part602)) (Route.bc (Route.ab part602))))
private theorem part604 : Route 8 11 12 4 59 0 39 :=
  (Route.bc (Route.split 8 12 5 6 2 2 26 33 18 21 0 (Route.bc (Route.ab part603)) (Route.bc (Route.ab part172))))
private theorem part605 : Route 9 11 12 5 58 0 43 :=
  (Route.split 9 11 6 6 2 3 30 28 0 0 43 (Route.bc (Route.ab part263)) (Route.bc (Route.ab part267)))
private theorem part606 : Route 11 12 17 9 0 82 54 :=
  (Route.split 11 12 8 9 4 5 0 0 39 43 54 (Route.bc (Route.ab part604)) (Route.bc (Route.ab part605)))
private theorem part607 : Route 11 17 20 15 0 90 76 :=
  (Route.split 11 17 8 12 6 9 0 0 36 54 76 (Route.bc (Route.ab part599)) (Route.bc part606))
private theorem part608 : Route 5 8 10 1 1 23 19 :=
  (Route.split 5 8 4 6 0 1 0 1 10 13 19 (Route.bc (Route.ab part522)) (Route.bc part63))
private theorem part609 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part458 part458)
private theorem part610 : Route 2 5 10 0 25 2 4 :=
  (Route.bc (Route.split 2 10 2 3 0 0 8 17 2 2 2 (Route.bc (Route.ab part609)) (Route.bc part594)))
private theorem part611 : Route 4 5 10 0 25 2 9 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 0 0 0 2 5 4 25 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part610)))))
private theorem part612 : Route 5 6 10 0 2 25 14 :=
  (Route.bc (Route.split 5 10 2 4 0 0 0 2 5 9 25 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part611))))
private theorem part613 : Route 5 10 10 0 2 24 25 :=
  (Route.split 5 10 4 6 0 0 0 2 10 14 25 (Route.bc (Route.ab part114)) (Route.bc part612))
private theorem part614 : Route 5 10 18 1 3 44 23 :=
  (Route.split 5 10 8 10 1 0 1 2 19 25 23 (Route.bc part608) (Route.bc part613))
private theorem part615 : Route 2 5 6 0 15 6 0 :=
  (Route.ab (Route.bc (Route.split 5 6 1 1 0 0 3 3 0 0 15 (Route.bc (Route.ab part550)) (Route.bc (Route.ab part550)))))
private theorem part616 : Route 4 5 6 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 6 0 0 15 (Route.bc (Route.ab part615)) (Route.bc (Route.ab part615)))))
private theorem part617 : Route 4 6 10 1 28 0 11 :=
  (Route.split 4 6 5 5 0 1 15 13 0 0 11 (Route.bc part616) (Route.bc part527))
private theorem part618 : Route 6 8 10 2 0 27 22 :=
  (Route.bc (Route.split 6 10 4 4 1 1 0 0 11 11 27 (Route.bc (Route.ab part617)) (Route.bc (Route.ab part617))))
private theorem part619 : Route 5 5 6 0 15 15 0 :=
  (Route.bc (Route.split 5 6 2 3 0 0 6 9 0 0 15 (Route.bc (Route.ab part615)) (Route.bc (Route.ab part343))))
private theorem part620 : Route 5 6 10 0 30 0 15 :=
  (Route.split 5 6 5 5 0 0 15 15 0 0 15 (Route.bc part619) (Route.bc part619))
private theorem part621 : Route 3 6 10 1 29 1 7 :=
  (Route.split 3 6 4 6 1 0 11 18 0 1 7 (Route.bc part161) part132)
private theorem part622 : Route 5 6 10 1 29 1 13 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 0 1 0 1 6 7 29 (Route.bc (Route.ab part552)) (Route.bc (Route.ab part621)))))
private theorem part623 : Route 6 10 10 1 1 28 29 :=
  (Route.split 6 10 5 5 0 1 0 1 15 13 29 (Route.bc (Route.ab part620)) (Route.bc (Route.ab part622)))
private theorem part624 : Route 6 10 18 3 1 51 26 :=
  (Route.split 6 10 8 10 2 1 0 1 22 29 26 (Route.bc part618) (Route.bc part623))
private theorem part625 : Route 10 11 18 4 95 0 49 :=
  (Route.bc (Route.split 10 18 5 6 1 3 44 51 23 26 0 (Route.bc (Route.ab part614)) (Route.bc (Route.ab part624))))
private theorem part626 : Route 5 6 11 1 32 25 0 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 0 1 11 14 0 0 32 (Route.bc (Route.ab part281)) (Route.bc (Route.ab part280)))))
private theorem part627 : Route 5 11 12 2 64 0 24 :=
  (Route.split 5 11 6 6 1 1 32 32 0 0 24 (Route.bc part626) (Route.bc part626))
private theorem part628 : Route 5 11 18 3 96 0 23 :=
  (Route.split 5 11 6 12 1 2 32 64 0 0 23 (Route.bc part626) part627)
private theorem part629 : Route 10 11 18 6 93 0 46 :=
  (Route.ab (Route.bc (Route.split 11 18 5 5 3 3 0 0 23 23 93 (Route.bc (Route.ab part628)) (Route.bc (Route.ab part628)))))
private theorem part630 : Route 11 18 20 10 0 95 89 :=
  (Route.split 11 18 10 10 4 6 0 0 49 46 89 (Route.bc (Route.ab part625)) (Route.bc (Route.ab part629)))
private theorem part631 : Route 11 20 35 25 0 165 80 :=
  (Route.split 11 20 17 18 15 10 0 0 76 89 80 (Route.bc part607) (Route.bc part630))
private theorem part632 : Route 11 35 40 50 0 160 140 :=
  (Route.split 11 35 20 20 25 25 0 0 80 80 140 (Route.bc part631) (Route.bc part631))
private theorem part633 : Route 11 35 76 95 0 304 95 :=
  (Route.split 11 35 36 40 45 50 0 0 144 160 95 part588 part632)
private theorem part634 : Route 11 70 76 190 0 209 190 :=
  (Route.bc (Route.split 11 76 35 35 95 95 0 0 95 95 209 (Route.bc part633) (Route.bc part633)))
private theorem part635 : Route 10 11 36 14 175 0 40 :=
  (Route.ab (Route.bc (Route.split 11 36 5 5 7 7 0 0 20 20 175 (Route.bc (Route.ab part584)) (Route.bc (Route.ab part584)))))
private theorem part636 : Route 11 19 36 25 0 164 78 :=
  (Route.bc (Route.split 11 36 9 10 11 14 0 0 38 40 164 (Route.bc (Route.ab part585)) (Route.bc (Route.ab part635))))
private theorem part637 : Route 11 36 38 50 0 156 139 :=
  (Route.split 11 36 19 19 25 25 0 0 78 78 139 (Route.bc part636) (Route.bc part636))
private theorem part638 : Route 4 11 17 2 87 0 20 :=
  (Route.ab (Route.bc (Route.split 11 17 2 2 1 1 0 0 10 10 87 (Route.bc (Route.ab part549)) (Route.bc (Route.ab part549)))))
private theorem part639 : Route 6 8 11 2 39 31 0 :=
  (Route.bc (Route.split 6 11 3 5 1 1 14 25 0 0 31 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part626))))
private theorem part640 : Route 6 9 11 1 47 32 0 :=
  (Route.bc (Route.split 6 11 4 5 0 1 22 25 0 0 32 (Route.bc (Route.ab part282)) (Route.bc (Route.ab part626))))
private theorem part641 : Route 6 11 17 3 86 0 30 :=
  (Route.split 6 11 8 9 2 1 39 47 0 0 30 (Route.bc part639) (Route.bc part640))
private theorem part642 : Route 10 11 17 5 84 0 50 :=
  (Route.ab (Route.bc (Route.split 11 17 4 6 2 3 0 0 20 30 84 (Route.bc (Route.ab part638)) (Route.bc (Route.ab part641)))))
private theorem part643 : Route 4 11 19 2 98 0 20 :=
  (Route.ab (Route.bc (Route.split 11 19 2 2 1 1 0 0 10 10 98 (Route.bc (Route.ab part554)) (Route.bc (Route.ab part554)))))
private theorem part644 : Route 6 10 11 2 50 31 0 :=
  (Route.bc (Route.split 6 11 5 5 1 1 25 25 0 0 31 (Route.bc (Route.ab part626)) (Route.bc (Route.ab part626))))
private theorem part645 : Route 6 11 19 3 97 0 30 :=
  (Route.split 6 11 9 10 1 2 47 50 0 0 30 (Route.bc part640) (Route.bc part644))
private theorem part646 : Route 10 11 19 5 95 0 50 :=
  (Route.ab (Route.bc (Route.split 11 19 4 6 2 3 0 0 20 30 95 (Route.bc (Route.ab part643)) (Route.bc (Route.ab part645)))))
private theorem part647 : Route 10 11 36 10 179 0 45 :=
  (Route.split 10 11 17 19 5 5 84 95 0 0 45 part642 part646)
private theorem part648 : Route 11 20 36 24 0 165 85 :=
  (Route.bc (Route.split 11 36 10 10 10 14 0 0 45 40 165 (Route.bc (Route.ab part647)) (Route.bc (Route.ab part635))))
private theorem part649 : Route 11 36 39 49 0 163 140 :=
  (Route.split 11 36 19 20 25 24 0 0 78 85 140 (Route.bc part636) (Route.bc part648))
private theorem part650 : Route 11 36 77 99 0 319 90 :=
  (Route.split 11 36 38 39 50 49 0 0 156 163 90 part637 part649)
private theorem part651 : Route 4 11 21 3 111 0 18 :=
  (Route.split 4 11 7 14 1 2 37 74 0 0 18 (Route.bc part414) part491)
private theorem part652 : Route 8 11 21 6 108 0 36 :=
  (Route.ab (Route.bc (Route.split 11 21 4 4 3 3 0 0 18 18 108 (Route.bc (Route.ab part651)) (Route.bc (Route.ab part651)))))
private theorem part653 : Route 5 12 21 3 6 48 26 :=
  (Route.split 5 12 8 13 1 2 1 5 19 29 26 (Route.bc part64) part65)
private theorem part654 : Route 2 6 6 1 15 0 5 :=
  (Route.split 2 6 3 3 0 1 9 6 0 0 5 (Route.bc part152) (Route.bc part352))
private theorem part655 : Route 2 6 12 1 33 0 5 :=
  (Route.split 2 6 6 6 0 1 18 15 0 0 5 part150 part654)
private theorem part656 : Route 4 6 12 2 32 0 10 :=
  (Route.ab (Route.bc (Route.split 6 12 2 2 1 1 0 0 5 5 32 (Route.bc (Route.ab part655)) (Route.bc (Route.ab part655)))))
private theorem part657 : Route 5 6 6 0 18 0 15 :=
  (Route.split 5 6 3 3 0 0 9 9 0 0 15 (Route.bc (Route.ab part343)) (Route.bc (Route.ab part343)))
private theorem part658 : Route 5 6 6 1 15 1 14 :=
  (Route.split 5 6 3 3 0 1 9 6 0 1 14 (Route.bc (Route.ab part343)) (Route.bc (Route.ab part353)))
private theorem part659 : Route 5 6 12 1 33 1 14 :=
  (Route.split 5 6 6 6 0 1 18 15 0 1 14 part657 part658)
private theorem part660 : Route 6 9 12 3 1 31 24 :=
  (Route.bc (Route.split 6 12 4 5 2 1 0 1 10 14 31 (Route.bc (Route.ab part656)) (Route.bc (Route.ab part659))))
private theorem part661 : Route 6 7 12 2 1 32 19 :=
  (Route.split 6 7 6 6 0 2 0 1 18 14 19 (Route.bc part341) (Route.bc part355))
private theorem part662 : Route 6 12 12 3 2 31 33 :=
  (Route.bc (Route.split 6 12 5 7 1 2 1 1 14 19 31 (Route.bc (Route.ab part659)) (Route.bc part661)))
private theorem part663 : Route 6 12 21 6 3 57 28 :=
  (Route.split 6 12 9 12 3 3 1 2 24 33 28 (Route.bc part660) (Route.bc part662))
private theorem part664 : Route 11 12 21 9 0 105 54 :=
  (Route.ab (Route.bc (Route.split 12 21 5 6 3 6 48 57 26 28 0 (Route.bc (Route.ab part653)) (Route.bc (Route.ab part663)))))
private theorem part665 : Route 11 20 21 15 0 99 90 :=
  (Route.bc (Route.split 11 21 8 12 6 9 0 0 36 54 99 (Route.bc (Route.ab part652)) (Route.bc part664)))
private theorem part666 : Route 11 20 38 30 0 175 75 :=
  (Route.split 11 20 17 21 15 15 0 0 76 99 75 (Route.bc part607) part665)
private theorem part667 : Route 11 20 39 25 0 188 80 :=
  (Route.split 11 20 18 21 10 15 0 0 89 99 80 (Route.bc part630) part665)
private theorem part668 : Route 11 20 77 55 0 363 50 :=
  (Route.split 11 20 38 39 30 25 0 0 175 188 50 part666 part667)
private theorem part669 : Route 11 40 77 110 0 308 100 :=
  (Route.bc (Route.split 11 77 20 20 55 55 0 0 50 50 308 (Route.bc part668) (Route.bc part668)))
private theorem part670 : Route 11 76 77 209 0 209 190 :=
  (Route.bc (Route.split 11 77 36 40 99 110 0 0 90 100 209 (Route.bc part650) (Route.bc part669)))
private theorem part671 : Route 11 76 147 399 0 399 0 :=
  (Route.split 11 76 70 77 190 209 0 0 190 209 0 (Route.bc part634) part670)
private theorem part672 : Route 11 147 152 798 0 0 0 :=
  (Route.split 11 147 76 76 399 399 0 0 0 0 0 (Route.bc part671) (Route.bc part671))
theorem route_11_147_152 : Route 11 147 152 798 0 0 0 := part672
private theorem part673 : Route 11 12 12 4 0 60 61 :=
  (Route.split 11 12 6 6 2 2 0 0 30 30 61 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part232)))
private theorem part674 : Route 11 12 24 8 0 120 57 :=
  (Route.split 11 12 12 12 4 4 0 0 60 60 57 part673 part673)
private theorem part675 : Route 11 12 48 16 0 240 49 :=
  (Route.split 11 12 24 24 8 8 0 0 120 120 49 part674 part674)
private theorem part676 : Route 11 12 96 32 0 480 33 :=
  (Route.split 11 12 48 48 16 16 0 0 240 240 33 part675 part675)
private theorem part677 : Route 9 11 12 3 62 0 45 :=
  (Route.split 9 11 6 6 1 2 32 30 0 0 45 (Route.bc (Route.ab part640)) (Route.bc (Route.ab part263)))
private theorem part678 : Route 11 12 15 5 0 75 60 :=
  (Route.split 11 12 6 9 2 3 0 0 30 45 60 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part677)))
private theorem part679 : Route 11 12 27 9 0 135 56 :=
  (Route.split 11 12 12 15 4 5 0 0 60 75 56 part673 part678)
private theorem part680 : Route 11 12 51 17 0 255 48 :=
  (Route.split 11 12 24 27 8 9 0 0 120 135 48 part674 part679)
private theorem part681 : Route 11 12 99 33 0 495 32 :=
  (Route.split 11 12 48 51 16 17 0 0 240 255 32 part675 part680)
private theorem part682 : Route 11 12 195 65 0 975 0 :=
  (Route.split 11 12 96 99 32 33 0 0 480 495 0 part676 part681)
private theorem part683 : Route 11 24 195 130 0 910 0 :=
  (Route.bc (Route.split 11 195 12 12 65 65 0 0 0 0 910 (Route.bc part682) (Route.bc part682)))
private theorem part684 : Route 11 48 195 260 0 780 0 :=
  (Route.bc (Route.split 11 195 24 24 130 130 0 0 0 0 780 (Route.bc part683) (Route.bc part683)))
private theorem part685 : Route 11 96 195 520 0 520 0 :=
  (Route.bc (Route.split 11 195 48 48 260 260 0 0 0 0 520 (Route.bc part684) (Route.bc part684)))
private theorem part686 : Route 11 192 195 1040 0 0 0 :=
  (Route.bc (Route.split 11 195 96 96 520 520 0 0 0 0 0 (Route.bc part685) (Route.bc part685)))
theorem route_11_192_195 : Route 11 192 195 1040 0 0 0 := part686
private theorem part687 : Route 5 6 12 0 0 30 15 :=
  (Route.split 5 6 6 6 0 0 0 0 15 15 15 part95 part95)
private theorem part688 : Route 5 12 12 0 0 30 30 :=
  (Route.split 5 12 6 6 0 0 0 0 15 15 30 (Route.bc part687) (Route.bc part687))
private theorem part689 : Route 5 12 13 1 3 30 29 :=
  (Route.split 5 12 6 7 0 1 0 3 15 15 29 (Route.bc part687) (Route.bc part327))
private theorem part690 : Route 5 12 25 1 3 60 29 :=
  (Route.split 5 12 12 13 0 1 0 3 30 30 29 part688 part689)
private theorem part691 : Route 2 5 13 1 30 0 4 :=
  (Route.split 2 5 6 7 0 1 15 15 0 0 4 part43 part80)
private theorem part692 : Route 2 5 25 1 60 0 4 :=
  (Route.split 2 5 12 13 0 1 30 30 0 0 4 part318 part691)
private theorem part693 : Route 4 5 25 2 59 0 8 :=
  (Route.ab (Route.bc (Route.split 5 25 2 2 1 1 0 0 4 4 59 (Route.bc (Route.ab part692)) (Route.bc (Route.ab part692)))))
private theorem part694 : Route 5 6 25 3 0 58 12 :=
  (Route.bc (Route.split 5 25 2 4 1 2 0 0 4 8 58 (Route.bc (Route.ab part692)) (Route.bc (Route.ab part693))))
private theorem part695 : Route 5 6 17 2 4 39 12 :=
  (Route.split 5 6 7 10 2 0 2 2 14 25 12 part86 part612)
private theorem part696 : Route 5 6 25 3 5 58 11 :=
  (Route.split 5 6 8 17 1 2 1 4 19 39 11 part63 part695)
private theorem part697 : Route 5 12 25 6 5 55 23 :=
  (Route.bc (Route.split 5 25 6 6 3 3 0 5 12 11 55 (Route.bc part694) (Route.bc part696)))
private theorem part698 : Route 5 24 25 7 8 54 52 :=
  (Route.bc (Route.split 5 25 12 12 1 6 3 5 29 23 54 (Route.bc part690) (Route.bc part697)))
private theorem part699 : Route 3 6 10 0 30 0 9 :=
  (Route.split 3 6 5 5 0 0 15 15 0 0 9 (Route.bc part343) (Route.bc part343))
private theorem part700 : Route 6 6 10 1 1 29 16 :=
  (Route.bc (Route.split 6 10 3 3 0 1 0 1 9 7 29 (Route.bc (Route.ab part699)) (Route.bc (Route.ab part621))))
private theorem part701 : Route 6 10 11 1 1 31 29 :=
  (Route.split 6 10 5 6 0 1 0 1 15 16 29 (Route.bc (Route.ab part620)) (Route.bc part700))
private theorem part702 : Route 6 6 11 0 1 32 18 :=
  (Route.split 6 6 5 6 0 0 0 1 15 17 18 (Route.bc (Route.ab part657)) part133)
private theorem part703 : Route 5 6 6 0 18 1 14 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 0 0 0 1 6 8 18 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part132)))))
private theorem part704 : Route 6 6 9 0 1 26 18 :=
  (Route.split 6 6 4 5 0 0 0 1 12 14 18 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part703)))
private theorem part705 : Route 6 9 11 2 2 30 24 :=
  (Route.split 6 9 5 6 2 0 1 1 12 18 24 (Route.bc (Route.ab part477)) (Route.bc part704))
private theorem part706 : Route 6 11 15 2 3 42 30 :=
  (Route.split 6 11 6 9 0 2 1 2 18 24 30 (Route.bc part702) (Route.bc part705))
private theorem part707 : Route 6 11 25 3 4 71 29 :=
  (Route.split 6 11 10 15 1 2 1 3 29 42 29 (Route.bc part701) part706)
private theorem part708 : Route 3 6 10 0 0 15 9 :=
  (Route.split 3 6 4 6 0 0 0 0 6 9 9 (Route.bc part93) part94)
private theorem part709 : Route 6 6 10 0 0 30 18 :=
  (Route.ab (Route.bc (Route.split 6 10 3 3 0 0 15 15 9 9 0 (Route.bc (Route.ab part708)) (Route.bc (Route.ab part708)))))
private theorem part710 : Route 6 7 10 1 1 29 19 :=
  (Route.bc (Route.split 6 10 3 4 0 1 0 1 9 10 29 (Route.bc (Route.ab part699)) (Route.bc (Route.ab part596))))
private theorem part711 : Route 6 10 13 1 1 37 29 :=
  (Route.split 6 10 6 7 0 1 0 1 18 19 29 (Route.bc part709) (Route.bc part710))
private theorem part712 : Route 4 4 6 1 10 11 0 :=
  (Route.bc (Route.split 4 6 2 2 0 1 6 4 0 0 11 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part160))))
private theorem part713 : Route 4 6 7 1 19 0 11 :=
  (Route.split 4 6 3 4 0 1 9 10 0 0 11 (Route.bc (Route.ab part153)) (Route.bc part712))
private theorem part714 : Route 4 6 13 1 37 0 11 :=
  (Route.split 4 6 6 7 0 1 18 19 0 0 11 part151 part713)
private theorem part715 : Route 6 8 13 2 0 36 22 :=
  (Route.bc (Route.split 6 13 4 4 1 1 0 0 11 11 36 (Route.bc (Route.ab part714)) (Route.bc (Route.ab part714))))
private theorem part716 : Route 6 13 15 4 2 40 34 :=
  (Route.split 6 13 7 8 2 2 2 0 18 22 34 (Route.bc part209) (Route.bc part715))
private theorem part717 : Route 6 13 25 5 3 69 33 :=
  (Route.split 6 13 10 15 1 4 1 2 29 40 33 (Route.bc part711) part716)
private theorem part718 : Route 6 24 25 8 7 66 62 :=
  (Route.bc (Route.split 6 25 11 13 3 5 4 3 29 33 66 (Route.bc part707) (Route.bc part717)))
private theorem part719 : Route 11 24 25 15 0 120 114 :=
  (Route.ab (Route.bc (Route.split 24 25 5 6 7 8 54 66 52 62 0 (Route.bc (Route.ab part698)) (Route.bc (Route.ab part718)))))
private theorem part720 : Route 2 5 7 0 15 1 5 :=
  (Route.bc (Route.split 2 7 2 3 0 0 6 9 2 3 1 (Route.bc (Route.ab part77)) (Route.bc part296)))
private theorem part721 : Route 2 7 11 1 33 10 0 :=
  (Route.split 2 7 5 6 0 1 15 18 5 5 0 (Route.bc part720) (Route.bc part342))
private theorem part722 : Route 2 11 13 1 66 0 10 :=
  (Route.split 2 11 6 7 0 1 33 33 0 0 10 (Route.bc part281) (Route.bc part721))
private theorem part723 : Route 1 6 14 0 42 0 3 :=
  (Route.split 1 6 7 7 0 0 21 21 0 0 3 part300 part300)
private theorem part724 : Route 2 6 14 0 42 0 6 :=
  (Route.ab (Route.bc (Route.split 6 14 1 1 0 0 0 0 3 3 42 (Route.bc (Route.ab part723)) (Route.bc (Route.ab part723)))))
private theorem part725 : Route 2 11 14 0 77 0 11 :=
  (Route.bc (Route.split 2 14 5 6 0 0 35 42 5 6 0 (Route.bc part328) (Route.bc part724)))
private theorem part726 : Route 2 11 27 1 143 0 10 :=
  (Route.split 2 11 13 14 1 0 66 77 0 0 10 part722 part725)
private theorem part727 : Route 5 11 16 2 84 0 25 :=
  (Route.split 5 11 8 8 1 1 42 42 0 0 25 (Route.bc part575) (Route.bc part575))
private theorem part728 : Route 5 11 27 4 140 0 23 :=
  (Route.split 5 11 11 16 2 2 56 84 0 0 23 part582 part727)
private theorem part729 : Route 7 11 27 5 139 0 33 :=
  (Route.ab (Route.bc (Route.split 11 27 2 5 1 4 0 0 10 23 139 (Route.bc (Route.ab part726)) (Route.bc (Route.ab part728)))))
private theorem part730 : Route 11 13 27 11 0 133 59 :=
  (Route.bc (Route.split 11 27 6 7 6 5 0 0 26 33 133 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part729))))
private theorem part731 : Route 11 25 27 20 0 124 115 :=
  (Route.bc (Route.split 11 27 12 13 9 11 0 0 56 59 124 (Route.bc part679) (Route.bc part730)))
private theorem part732 : Route 11 25 51 35 0 238 100 :=
  (Route.split 11 25 24 27 15 20 0 0 114 124 100 (Route.bc part719) part731)
private theorem part733 : Route 8 10 11 2 52 41 0 :=
  (Route.bc (Route.split 8 11 5 5 1 1 26 26 0 0 41 (Route.bc (Route.ab part575)) (Route.bc (Route.ab part575))))
private theorem part734 : Route 2 3 10 0 0 10 3 :=
  (Route.split 2 3 5 5 0 0 0 0 5 5 3 part98 part98)
private theorem part735 : Route 2 6 10 0 0 10 6 :=
  (Route.bc (Route.split 2 10 3 3 0 0 0 0 3 3 10 (Route.bc part734) (Route.bc part734)))
private theorem part736 : Route 5 6 10 0 0 25 15 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 0 0 10 15 6 9 0 (Route.bc (Route.ab part735)) (Route.bc (Route.ab part708)))))
private theorem part737 : Route 6 10 11 0 55 33 0 :=
  (Route.split 6 10 5 6 0 0 25 30 15 18 0 (Route.bc (Route.ab part736)) (Route.bc (Route.ab part709)))
private theorem part738 : Route 6 6 11 0 33 33 0 :=
  (Route.split 6 6 5 6 0 0 15 18 15 18 0 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part121)))
private theorem part739 : Route 6 11 11 1 58 0 32 :=
  (Route.split 6 11 5 6 1 0 25 33 0 0 32 (Route.bc (Route.ab part626)) (Route.bc part738))
private theorem part740 : Route 6 11 21 1 113 0 32 :=
  (Route.split 6 11 10 11 0 1 55 58 0 0 32 (Route.bc part737) part739)
private theorem part741 : Route 10 11 21 4 110 0 50 :=
  (Route.ab (Route.bc (Route.split 11 21 4 6 3 1 0 0 18 32 110 (Route.bc (Route.ab part651)) (Route.bc (Route.ab part740)))))
private theorem part742 : Route 10 11 29 6 151 0 48 :=
  (Route.split 10 11 8 21 2 4 41 110 0 0 48 (Route.bc (Route.ab part733)) part741)
private theorem part743 : Route 6 8 11 0 44 33 0 :=
  (Route.bc (Route.split 6 11 4 4 0 0 22 22 0 0 33 (Route.bc (Route.ab part282)) (Route.bc (Route.ab part282))))
private theorem part744 : Route 6 11 15 1 80 0 32 :=
  (Route.split 6 11 7 8 1 0 36 44 0 0 32 (Route.bc part283) (Route.bc part743))
private theorem part745 : Route 8 11 15 3 78 0 40 :=
  (Route.split 8 11 5 10 1 2 26 52 0 0 40 (Route.bc (Route.ab part575)) (Route.bc part733))
private theorem part746 : Route 11 14 15 4 0 77 72 :=
  (Route.bc (Route.split 11 15 6 8 1 3 0 0 32 40 77 (Route.bc (Route.ab part744)) (Route.bc (Route.ab part745))))
private theorem part747 : Route 3 9 11 2 46 13 0 :=
  (Route.bc (Route.split 3 11 4 5 1 1 20 26 0 0 13 (Route.bc part289) (Route.bc part581)))
private theorem part748 : Route 9 9 11 3 45 45 0 :=
  (Route.bc (Route.split 9 11 3 6 2 1 13 32 0 0 45 (Route.bc (Route.ab part747)) (Route.bc (Route.ab part640))))
private theorem part749 : Route 9 11 15 4 77 0 44 :=
  (Route.split 9 11 6 9 1 3 32 45 0 0 44 (Route.bc (Route.ab part640)) (Route.bc part748))
private theorem part750 : Route 11 15 15 5 0 76 76 :=
  (Route.split 11 15 6 9 1 4 0 0 32 44 76 (Route.bc (Route.ab part744)) (Route.bc (Route.ab part749)))
private theorem part751 : Route 11 15 29 9 0 148 72 :=
  (Route.split 11 15 14 15 4 5 0 0 72 76 72 (Route.bc part746) part750)
private theorem part752 : Route 11 25 29 15 0 142 120 :=
  (Route.bc (Route.split 11 29 10 15 6 9 0 0 48 72 142 (Route.bc (Route.ab part742)) (Route.bc part751)))
private theorem part753 : Route 11 25 53 30 0 256 105 :=
  (Route.split 11 25 24 29 15 15 0 0 114 142 105 (Route.bc part719) part752)
private theorem part754 : Route 11 25 104 65 0 494 70 :=
  (Route.split 11 25 51 53 35 30 0 0 238 256 70 part732 part753)
private theorem part755 : Route 11 50 104 130 0 429 140 :=
  (Route.bc (Route.split 11 104 25 25 65 65 0 0 70 70 429 (Route.bc part754) (Route.bc part754)))
private theorem part756 : Route 11 12 15 2 0 79 64 :=
  (Route.bc (Route.split 11 15 6 6 1 1 0 0 32 32 79 (Route.bc (Route.ab part744)) (Route.bc (Route.ab part744))))
private theorem part757 : Route 7 11 12 3 60 0 35 :=
  (Route.split 7 11 4 8 1 2 20 40 0 0 35 (Route.bc (Route.ab part414)) (Route.bc part415))
private theorem part758 : Route 11 12 15 7 0 74 56 :=
  (Route.split 11 12 7 8 3 4 0 0 35 39 56 (Route.bc (Route.ab part757)) (Route.bc (Route.ab part604)))
private theorem part759 : Route 11 15 24 9 0 120 72 :=
  (Route.split 11 15 12 12 2 7 0 0 64 56 72 (Route.bc part756) (Route.bc part758))
private theorem part760 : Route 11 24 30 18 0 144 111 :=
  (Route.split 11 24 15 15 9 9 0 0 72 72 111 (Route.bc part759) (Route.bc part759))
private theorem part761 : Route 11 24 55 33 0 264 96 :=
  (Route.split 11 24 25 30 15 18 0 0 120 144 96 part719 part760)
private theorem part762 : Route 11 48 55 66 0 231 192 :=
  (Route.bc (Route.split 11 55 24 24 33 33 0 0 96 96 231 (Route.bc part761) (Route.bc part761)))
private theorem part763 : Route 11 25 56 35 0 266 100 :=
  (Route.split 11 25 27 29 20 15 0 0 124 142 100 part731 part752)
private theorem part764 : Route 11 15 28 8 0 144 73 :=
  (Route.split 11 15 14 14 4 4 0 0 72 72 73 (Route.bc part746) (Route.bc part746))
private theorem part765 : Route 2 3 7 0 0 7 3 :=
  (Route.split 2 3 3 4 0 0 0 0 3 4 3 part90 part32)
private theorem part766 : Route 3 4 7 0 14 0 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 7 7 3 3 0 (Route.bc (Route.ab part765)) (Route.bc (Route.ab part765))))
private theorem part767 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part90)))
private theorem part768 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 3 4 0 1 6 5 0 1 5 (Route.bc part767) part28)
private theorem part769 : Route 3 4 14 1 25 1 5 :=
  (Route.split 3 4 7 7 0 1 14 11 0 1 5 part766 part768)
private theorem part770 : Route 2 4 14 0 2 13 4 :=
  (Route.bc (Route.split 2 14 2 2 0 0 1 1 2 2 13 (Route.bc part183) (Route.bc part183)))
private theorem part771 : Route 4 4 14 0 2 26 8 :=
  (Route.ab (Route.bc (Route.split 4 14 2 2 0 0 13 13 4 4 2 (Route.bc (Route.ab part770)) (Route.bc (Route.ab part770)))))
private theorem part772 : Route 4 7 14 1 3 25 13 :=
  (Route.bc (Route.split 4 14 3 4 1 0 1 2 5 8 25 (Route.bc (Route.ab part769)) (Route.bc part771)))
private theorem part773 : Route 2 8 14 1 4 12 7 :=
  (Route.bc (Route.split 2 14 4 4 0 1 2 2 4 3 12 (Route.bc part770) (Route.bc part187)))
private theorem part774 : Route 4 8 14 2 3 24 14 :=
  (Route.ab (Route.bc (Route.split 8 14 2 2 1 1 12 12 7 7 3 (Route.bc (Route.ab part773)) (Route.bc (Route.ab part773)))))
private theorem part775 : Route 4 14 15 3 6 27 23 :=
  (Route.split 4 14 7 8 1 2 3 3 13 14 23 (Route.bc part772) (Route.bc part774))
private theorem part776 : Route 3 4 15 0 2 21 6 :=
  (Route.bc (Route.split 3 15 2 2 0 0 1 1 3 3 21 (Route.bc (Route.ab part298)) (Route.bc (Route.ab part298))))
private theorem part777 : Route 3 6 15 0 3 21 9 :=
  (Route.bc (Route.split 3 15 2 4 0 0 1 2 3 6 21 (Route.bc (Route.ab part298)) (Route.bc part776)))
private theorem part778 : Route 3 4 7 2 0 8 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 0 0 2 2 8 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part79))))
private theorem part779 : Route 3 4 15 3 1 18 3 :=
  (Route.split 3 4 7 8 2 1 0 1 8 10 3 part778 part363)
private theorem part780 : Route 3 8 15 3 3 18 9 :=
  (Route.bc (Route.split 3 15 4 4 0 3 2 1 6 3 18 (Route.bc part776) (Route.bc part779)))
private theorem part781 : Route 3 14 15 3 6 18 18 :=
  (Route.bc (Route.split 3 15 6 8 0 3 3 3 9 9 18 (Route.bc part777) (Route.bc part780)))
private theorem part782 : Route 7 14 15 6 3 45 41 :=
  (Route.ab (Route.bc (Route.split 14 15 3 4 3 3 18 27 18 23 3 (Route.bc (Route.ab part781)) (Route.bc (Route.ab part775)))))
private theorem part783 : Route 11 14 15 9 0 72 64 :=
  (Route.ab (Route.bc (Route.split 14 15 4 7 3 6 27 45 23 41 0 (Route.bc (Route.ab part775)) (Route.bc (Route.ab part782)))))
private theorem part784 : Route 11 15 28 13 0 136 68 :=
  (Route.split 11 15 14 14 4 9 0 0 72 64 68 (Route.bc part746) (Route.bc part783))
private theorem part785 : Route 11 15 56 21 0 280 60 :=
  (Route.split 11 15 28 28 8 13 0 0 144 136 60 part764 part784)
private theorem part786 : Route 11 30 56 42 0 259 120 :=
  (Route.bc (Route.split 11 56 15 15 21 21 0 0 60 60 259 (Route.bc part785) (Route.bc part785)))
private theorem part787 : Route 11 55 56 77 0 224 220 :=
  (Route.bc (Route.split 11 56 25 30 35 42 0 0 100 120 224 (Route.bc part763) (Route.bc part786)))
private theorem part788 : Route 11 55 104 143 0 416 154 :=
  (Route.split 11 55 48 56 66 77 0 0 192 224 154 (Route.bc part762) part787)
private theorem part789 : Route 11 104 105 273 0 294 286 :=
  (Route.split 11 104 50 55 130 143 0 0 140 154 286 (Route.bc part755) (Route.bc part788))
private theorem part790 : Route 11 50 56 70 0 231 200 :=
  (Route.bc (Route.split 11 56 25 25 35 35 0 0 100 100 231 (Route.bc part763) (Route.bc part763)))
private theorem part791 : Route 11 56 105 147 0 420 154 :=
  (Route.split 11 56 50 55 70 77 0 0 200 220 154 (Route.bc part790) (Route.bc part787))
private theorem part792 : Route 11 105 112 294 0 308 273 :=
  (Route.split 11 105 56 56 147 147 0 0 154 154 273 (Route.bc part791) (Route.bc part791))
private theorem part793 : Route 11 105 216 567 0 594 0 :=
  (Route.split 11 105 104 112 273 294 0 0 286 308 0 (Route.bc part789) part792)
private theorem part794 : Route 11 55 112 154 0 448 143 :=
  (Route.split 11 55 56 56 77 77 0 0 224 224 143 part787 part787)
private theorem part795 : Route 11 55 216 297 0 864 0 :=
  (Route.split 11 55 104 112 143 154 0 0 416 448 0 part788 part794)
private theorem part796 : Route 11 110 216 594 0 567 0 :=
  (Route.bc (Route.split 11 216 55 55 297 297 0 0 0 0 567 (Route.bc part795) (Route.bc part795)))
private theorem part797 : Route 11 215 216 1161 0 0 0 :=
  (Route.bc (Route.split 11 216 105 110 567 594 0 0 0 0 0 (Route.bc part793) (Route.bc part796)))
theorem route_11_215_216 : Route 11 215 216 1161 0 0 0 := part797

end RectangularH3.SplitRoute26
