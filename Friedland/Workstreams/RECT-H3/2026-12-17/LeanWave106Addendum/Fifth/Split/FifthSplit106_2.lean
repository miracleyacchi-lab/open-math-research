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
private theorem part3 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part2) (Route.bc part2)))
private theorem part4 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part2) (Route.bc part3))
private theorem part5 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part4)) (Route.bc (Route.ab (Route.bc part4))))))
private theorem part6 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part7 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part6)
private theorem part8 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part7))))
private theorem part9 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part7)) (Route.bc part8))
private theorem part10 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part9)))))
private theorem part11 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part10)))
private theorem part12 : Route 3 3 5 0 6 9 0 :=
  (Route.split 3 3 2 3 0 0 3 3 3 6 0 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part11)))
private theorem part13 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part6) (Route.bc part6))
private theorem part14 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part6) part13)
private theorem part15 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part16 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part15)
private theorem part17 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part16) (Route.bc part6))
private theorem part18 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part13)))
private theorem part19 : Route 2 2 3 1 0 2 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 1 1 (Route.bc (Route.ab part13)) part18)
private theorem part20 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part14)) (Route.bc part19))
private theorem part21 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part9)) (Route.bc (Route.ab (Route.bc part9))))))
private theorem part22 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part21)))
private theorem part23 : Route 3 3 5 1 4 8 0 :=
  (Route.split 3 3 2 3 1 0 2 2 2 6 0 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part22)))
private theorem part24 : Route 3 5 6 1 10 0 8 :=
  (Route.split 3 5 3 3 0 1 6 4 0 0 8 (Route.bc part12) (Route.bc part23))
private theorem part25 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part7) (Route.bc part7)))
private theorem part26 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part7) (Route.bc part25))
private theorem part27 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 6 3 1 2 0 (Route.bc part9) (Route.bc part26))
private theorem part28 : Route 1 6 6 0 18 0 3 :=
  (Route.split 1 6 3 3 0 0 9 9 0 0 3 (Route.bc part27) (Route.bc part27))
private theorem part29 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part13)) (Route.bc (Route.ab (Route.bc part13))))
private theorem part30 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part13)) part29)
private theorem part31 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14))))
private theorem part32 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part30 part31)
private theorem part33 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part1) (Route.bc part1))
private theorem part34 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part35 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part33)) part34)
private theorem part36 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part29) (Route.ab (Route.bc part29)))
private theorem part37 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part36) (Route.bc (Route.ab part35)))
private theorem part38 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part35)) part37)
private theorem part39 : Route 2 6 6 0 18 1 5 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 13 2 3 1 (Route.bc (Route.ab part32)) (Route.bc part38)))
private theorem part40 : Route 3 6 6 0 18 1 8 :=
  (Route.ab (Route.bc (Route.split 6 6 1 2 0 0 0 1 3 5 18 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part39)))))
private theorem part41 : Route 3 6 11 1 28 16 0 :=
  (Route.split 3 6 5 6 1 0 10 18 8 8 0 (Route.bc part24) (Route.bc part40))
private theorem part42 : Route 6 6 11 2 27 32 0 :=
  (Route.ab (Route.bc (Route.split 6 11 3 3 1 1 16 16 0 0 27 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41)))))
private theorem part43 : Route 6 9 11 3 48 26 0 :=
  (Route.bc (Route.split 6 11 3 6 1 2 16 32 0 0 26 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part42))))
private theorem part44 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part13) (Route.bc part13))
private theorem part45 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part44) (Route.bc part44))
private theorem part46 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part37)))))
private theorem part47 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part21)))
private theorem part48 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part13 part17)
private theorem part49 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part1 part6)
private theorem part50 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part49))))
private theorem part51 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part48) (Route.bc part50))
private theorem part52 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35)))
private theorem part53 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part52)))))
private theorem part54 : Route 3 4 7 1 12 9 0 :=
  (Route.split 3 4 3 4 0 1 3 9 6 3 0 (Route.bc (Route.ab part47)) (Route.bc part53))
private theorem part55 : Route 3 4 11 1 20 14 0 :=
  (Route.split 3 4 4 7 0 1 8 12 5 9 0 (Route.bc part46) part54)
private theorem part56 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part6 part7)
private theorem part57 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part56) (Route.bc part56)))
private theorem part58 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part56) (Route.bc part57)))
private theorem part59 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58)))))
private theorem part60 : Route 3 5 5 0 15 0 6 :=
  (Route.split 3 5 2 3 0 0 6 9 0 0 6 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part12)))
private theorem part61 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part27)))))
private theorem part62 : Route 3 3 6 0 9 9 0 :=
  (Route.split 3 3 3 3 0 0 3 6 6 3 0 (Route.bc (Route.ab part11)) (Route.bc (Route.ab (Route.bc part11))))
private theorem part63 : Route 3 5 6 0 15 9 0 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 9 0 0 9 (Route.bc (Route.ab part61)) (Route.bc part62)))
private theorem part64 : Route 3 5 11 0 30 15 0 :=
  (Route.split 3 5 5 6 0 0 15 15 6 9 0 (Route.bc part60) part63)
private theorem part65 : Route 3 9 11 1 50 14 0 :=
  (Route.bc (Route.split 3 11 4 5 1 0 20 30 0 0 14 (Route.bc part55) (Route.bc part64)))
private theorem part66 : Route 6 9 11 2 49 28 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 1 1 14 14 0 0 49 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part65)))))
private theorem part67 : Route 9 11 12 5 54 0 46 :=
  (Route.split 9 11 6 6 3 2 26 28 0 0 46 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part66)))
private theorem part68 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part14)) (Route.bc part34))
private theorem part69 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part68))))
private theorem part70 : Route 3 3 5 1 5 7 0 :=
  (Route.split 3 3 2 3 1 0 2 3 2 5 0 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part69)))
private theorem part71 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 5 3 3 5 1 (Route.bc (Route.ab (Route.bc part69))) (Route.bc (Route.ab part69)))
private theorem part72 : Route 3 3 11 1 13 15 0 :=
  (Route.split 3 3 5 6 1 0 5 8 7 8 0 part70 part71)
private theorem part73 : Route 3 6 11 2 26 14 0 :=
  (Route.bc (Route.split 3 11 3 3 1 1 13 13 0 0 14 (Route.bc part72) (Route.bc part72)))
private theorem part74 : Route 3 3 6 0 1 5 6 :=
  (Route.split 3 3 3 3 0 0 1 0 2 3 6 part22 part11)
private theorem part75 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part1 part7)
private theorem part76 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part75))))
private theorem part77 : Route 1 3 5 0 12 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 4 8 0 0 1 (Route.bc (Route.ab part75)) (Route.bc part76)))
private theorem part78 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part6) part17)
private theorem part79 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part7)) (Route.bc part78))
private theorem part80 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part8) part79)
private theorem part81 : Route 1 5 6 1 20 0 0 :=
  (Route.split 1 5 3 3 0 1 12 8 0 0 0 (Route.bc part77) (Route.bc part80))
private theorem part82 : Route 1 2 2 0 4 0 0 :=
  (Route.split 1 2 1 1 0 0 2 2 0 0 0 (Route.bc (Route.ab part1)) (Route.bc (Route.ab part1)))
private theorem part83 : Route 2 2 2 0 0 0 4 :=
  (Route.split 2 2 1 1 0 0 0 0 0 0 4 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part82)))
private theorem part84 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part83) part34)
private theorem part85 : Route 2 4 5 0 14 3 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 7 7 0 0 3 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part84))))
private theorem part86 : Route 2 5 6 0 21 0 3 :=
  (Route.split 2 5 2 4 0 0 7 14 0 0 3 (Route.bc (Route.ab part84)) (Route.bc part85))
private theorem part87 : Route 3 5 6 1 20 0 3 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 1 0 0 0 0 3 20 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part86)))))
private theorem part88 : Route 3 6 8 1 25 9 0 :=
  (Route.split 3 6 3 5 0 1 5 20 6 3 0 (Route.bc (Route.ab part74)) (Route.bc part87))
private theorem part89 : Route 3 6 11 1 30 15 0 :=
  (Route.split 3 6 3 8 0 1 5 25 6 9 0 (Route.bc (Route.ab part74)) part88)
private theorem part90 : Route 3 11 12 3 56 0 13 :=
  (Route.split 3 11 6 6 2 1 26 30 0 0 13 (Route.bc part73) (Route.bc part89))
private theorem part91 : Route 6 11 12 6 53 0 26 :=
  (Route.ab (Route.bc (Route.split 11 12 3 3 3 3 0 0 13 13 53 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part90)))))
private theorem part92 : Route 2 3 6 0 0 6 3 :=
  (Route.split 2 3 3 3 0 0 0 0 3 3 3 part5 part5)
private theorem part93 : Route 3 4 6 0 12 0 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 3 3 0 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part92))))
private theorem part94 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part19)))
private theorem part95 : Route 3 4 6 1 11 1 4 :=
  (Route.split 3 4 2 4 1 0 3 8 0 1 4 (Route.bc (Route.ab part94)) part46)
private theorem part96 : Route 4 6 6 1 1 10 11 :=
  (Route.split 4 6 3 3 0 1 0 1 6 4 11 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part95)))
private theorem part97 : Route 4 6 6 0 0 12 12 :=
  (Route.split 4 6 3 3 0 0 0 0 6 6 12 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part93)))
private theorem part98 : Route 4 6 12 1 1 22 11 :=
  (Route.split 4 6 6 6 1 0 1 0 10 12 11 part96 part97)
private theorem part99 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part31) part20)
private theorem part100 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part57) (Route.bc part58))
private theorem part101 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part13)))
private theorem part102 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part101 part30)
private theorem part103 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part34) part68)
private theorem part104 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part102)) (Route.bc part103)))
private theorem part105 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part104)))))
private theorem part106 : Route 3 5 7 1 14 10 0 :=
  (Route.split 3 5 2 5 1 0 4 10 2 8 0 (Route.bc (Route.ab part99)) (Route.bc part105))
private theorem part107 : Route 3 3 5 0 0 5 6 :=
  (Route.split 3 3 2 3 0 0 0 0 2 3 6 (Route.bc (Route.ab part10)) part11)
private theorem part108 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part31) part5)
private theorem part109 : Route 3 4 5 0 10 0 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 5 3 3 0 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part108))))
private theorem part110 : Route 3 5 7 0 15 12 0 :=
  (Route.split 3 5 3 4 0 0 5 10 6 6 0 (Route.bc (Route.ab part107)) (Route.bc part109))
private theorem part111 : Route 5 6 7 1 22 14 0 :=
  (Route.bc (Route.split 5 7 3 3 1 0 10 12 0 0 14 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part110))))
private theorem part112 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part14) (Route.bc part14))
private theorem part113 : Route 1 3 7 0 9 4 0 :=
  (Route.split 1 3 3 4 0 0 3 6 2 2 0 (Route.bc part26) part112)
private theorem part114 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part6 part6)
private theorem part115 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part7 part114)
private theorem part116 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part115) (Route.bc part115)))
private theorem part117 : Route 1 4 7 0 12 4 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 6 6 0 0 4 (Route.bc part116) (Route.bc part116)))
private theorem part118 : Route 1 7 7 0 21 0 4 :=
  (Route.split 1 7 3 4 0 0 9 12 0 0 4 (Route.bc part113) (Route.bc part117))
private theorem part119 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part34) (Route.bc part34))
private theorem part120 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part68 part119)
private theorem part121 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part101 part29)
private theorem part122 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part31 part121)
private theorem part123 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part122))))
private theorem part124 : Route 2 7 7 0 21 1 7 :=
  (Route.bc (Route.split 2 7 3 4 0 0 9 12 3 4 1 (Route.bc part120) (Route.bc part123)))
private theorem part125 : Route 3 7 7 0 21 1 11 :=
  (Route.ab (Route.bc (Route.split 7 7 1 2 0 0 0 1 4 7 21 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part124)))))
private theorem part126 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))
private theorem part127 : Route 3 3 7 0 9 12 0 :=
  (Route.split 3 3 3 4 0 0 3 6 6 6 0 (Route.bc (Route.ab part11)) part126)
private theorem part128 : Route 1 3 7 0 12 3 0 :=
  (Route.split 1 3 3 4 0 0 6 6 1 2 0 (Route.bc part9) part112)
private theorem part129 : Route 2 3 7 0 12 6 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 3 3 0 0 12 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part128)))))
private theorem part130 : Route 3 4 7 0 12 12 0 :=
  (Route.bc (Route.split 3 7 2 2 0 0 6 6 0 0 12 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part129))))
private theorem part131 : Route 3 7 7 0 21 0 12 :=
  (Route.split 3 7 3 4 0 0 9 12 0 0 12 (Route.bc part127) (Route.bc part130))
private theorem part132 : Route 6 7 7 0 21 1 23 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 0 0 1 0 11 12 21 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part131)))))
private theorem part133 : Route 6 7 12 1 35 1 22 :=
  (Route.split 6 7 5 7 1 0 14 21 0 1 22 (Route.bc (Route.ab part111)) part132)
private theorem part134 : Route 6 11 12 2 57 0 33 :=
  (Route.bc (Route.split 6 12 4 7 1 1 22 35 11 22 0 (Route.bc (Route.ab part98)) (Route.bc part133)))
private theorem part135 : Route 11 12 12 8 0 51 59 :=
  (Route.bc (Route.split 11 12 6 6 6 2 0 0 26 33 51 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part134))))
private theorem part136 : Route 11 12 21 13 0 105 46 :=
  (Route.split 11 12 9 12 5 8 0 0 46 59 46 (Route.bc (Route.ab part67)) (Route.bc part135))
private theorem part137 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part101)) part34)
private theorem part138 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part139 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part138)) part6)
private theorem part140 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part139) (Route.bc part7)))
private theorem part141 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part140)) (Route.bc part34))
private theorem part142 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part31)) (Route.bc part141))
private theorem part143 : Route 2 5 5 0 13 0 5 :=
  (Route.split 2 5 2 3 0 0 5 8 0 0 5 (Route.bc part137) (Route.bc part142))
private theorem part144 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part102) (Route.bc part102)))
private theorem part145 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8))))
private theorem part146 : Route 2 3 4 0 4 0 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 0 4 (Route.bc part145) (Route.bc part145))
private theorem part147 : Route 3 3 4 1 1 3 4 :=
  (Route.split 3 3 1 3 1 0 0 1 0 3 4 (Route.bc (Route.ab part79)) part69)
private theorem part148 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part146)) (Route.bc part147))
private theorem part149 : Route 4 5 5 1 12 1 7 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 8 4 3 1 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part148))))
private theorem part150 : Route 5 5 6 1 1 12 12 :=
  (Route.split 5 5 2 4 0 1 0 1 5 7 12 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part149)))
private theorem part151 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part78)) (Route.bc part34))
private theorem part152 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part68) (Route.bc part151))
private theorem part153 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 5 2 3 6 1 (Route.bc (Route.ab (Route.bc part69))) (Route.bc (Route.ab part22)))
private theorem part154 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part153))))
private theorem part155 : Route 5 6 6 1 15 1 14 :=
  (Route.split 5 6 3 3 0 1 9 6 0 1 14 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part154)))
private theorem part156 : Route 5 6 11 2 27 26 0 :=
  (Route.split 5 6 5 6 1 1 12 15 12 14 0 (Route.bc (Route.ab part150)) (Route.bc part155))
private theorem part157 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part70)))
private theorem part158 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part141)) part69)
private theorem part159 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part7) (Route.bc part140))
private theorem part160 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part138)
private theorem part161 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part160)
private theorem part162 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part161) (Route.bc (Route.ab part7))))
private theorem part163 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part8) (Route.bc part162))
private theorem part164 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part119))))
private theorem part165 : Route 3 3 5 0 1 8 4 :=
  (Route.split 3 3 1 4 0 0 0 1 2 6 4 (Route.bc (Route.ab part159)) part164)
private theorem part166 : Route 3 5 6 0 14 9 1 :=
  (Route.split 3 5 3 3 0 0 6 8 5 4 1 (Route.bc (Route.ab part158)) (Route.bc (Route.ab part165)))
private theorem part167 : Route 3 5 11 1 27 14 0 :=
  (Route.split 3 5 5 6 1 0 13 14 5 9 0 (Route.bc part157) part166)
private theorem part168 : Route 5 6 11 2 28 26 0 :=
  (Route.bc (Route.split 5 11 3 3 1 1 14 14 0 0 26 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part167))))
private theorem part169 : Route 5 11 12 4 55 0 24 :=
  (Route.split 5 11 6 6 2 2 27 28 0 0 24 (Route.bc part156) (Route.bc part168))
private theorem part170 : Route 10 11 12 8 51 0 48 :=
  (Route.ab (Route.bc (Route.split 11 12 5 5 4 4 0 0 24 24 51 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169)))))
private theorem part171 : Route 11 12 22 16 0 107 43 :=
  (Route.split 11 12 10 12 8 8 0 0 48 59 43 (Route.bc (Route.ab part170)) (Route.bc part135))
private theorem part172 : Route 11 12 43 29 0 212 30 :=
  (Route.split 11 12 21 22 13 16 0 0 105 107 30 part136 part171)
private theorem part173 : Route 1 1 5 0 3 3 0 :=
  (Route.split 1 1 2 3 0 0 1 2 1 2 0 part6 part139)
private theorem part174 : Route 1 2 5 0 5 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 2 0 0 3 (Route.bc part173) (Route.bc part56)))
private theorem part175 : Route 2 2 5 0 5 6 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 0 3 3 0 0 5 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part174)))))
private theorem part176 : Route 2 4 5 0 11 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 6 0 0 5 (Route.bc part137) (Route.bc (Route.ab part175))))
private theorem part177 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part56))))
private theorem part178 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part177))))
private theorem part179 : Route 2 4 5 0 8 6 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 0 0 6 (Route.bc part178) (Route.bc part178)))
private theorem part180 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part6) (Route.bc part160))
private theorem part181 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part180)) (Route.bc part29))
private theorem part182 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part181) (Route.bc part34))
private theorem part183 : Route 2 4 5 0 8 5 1 :=
  (Route.split 2 4 2 3 0 0 3 5 2 3 1 (Route.bc (Route.ab part121)) (Route.bc part182))
private theorem part184 : Route 4 4 5 0 8 11 1 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 0 6 5 0 1 8 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part183)))))
private theorem part185 : Route 4 5 6 0 13 1 11 :=
  (Route.split 4 5 2 4 0 0 5 8 0 1 11 (Route.bc (Route.ab part176)) (Route.bc part184))
private theorem part186 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part31) (Route.bc part19))
private theorem part187 : Route 3 4 6 1 11 7 0 :=
  (Route.split 3 4 2 4 1 0 3 8 2 5 0 (Route.bc (Route.ab part186)) (Route.bc part46))
private theorem part188 : Route 3 4 6 0 12 9 0 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 0 0 9 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part61))))
private theorem part189 : Route 4 6 6 1 16 0 11 :=
  (Route.split 4 6 3 3 1 0 7 9 0 0 11 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part188)))
private theorem part190 : Route 4 6 11 1 29 22 0 :=
  (Route.split 4 6 5 6 0 1 13 16 11 11 0 (Route.bc part185) (Route.bc part189))
private theorem part191 : Route 6 9 11 3 48 27 0 :=
  (Route.bc (Route.split 6 11 4 5 1 2 22 26 0 0 27 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part168))))
private theorem part192 : Route 9 11 12 6 53 0 45 :=
  (Route.split 9 11 6 6 3 3 27 26 0 0 45 (Route.bc (Route.ab part191)) (Route.bc (Route.ab part43)))
private theorem part193 : Route 11 12 21 14 0 104 45 :=
  (Route.split 11 12 9 12 6 8 0 0 45 59 45 (Route.bc (Route.ab part192)) (Route.bc part135))
private theorem part194 : Route 11 12 43 30 0 211 29 :=
  (Route.split 11 12 21 22 14 16 0 0 104 107 29 part193 part171)
private theorem part195 : Route 11 24 43 59 0 182 59 :=
  (Route.bc (Route.split 11 43 12 12 29 30 0 0 30 29 182 (Route.bc part172) (Route.bc part194)))
private theorem part196 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part26)))))
private theorem part197 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part196)) (Route.bc part69))
private theorem part198 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part10)) part22)
private theorem part199 : Route 3 5 6 0 13 9 1 :=
  (Route.split 3 5 3 3 0 0 9 4 3 6 1 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part198)))
private theorem part200 : Route 3 5 11 1 26 14 0 :=
  (Route.split 3 5 5 6 1 0 13 13 5 9 0 (Route.bc part157) part199)
private theorem part201 : Route 3 10 11 1 56 14 0 :=
  (Route.bc (Route.split 3 11 5 5 1 0 26 30 0 0 14 (Route.bc part200) (Route.bc part64)))
private theorem part202 : Route 3 3 11 0 15 18 0 :=
  (Route.split 3 3 5 6 0 0 6 9 9 9 0 part12 part62)
private theorem part203 : Route 3 3 11 1 14 14 0 :=
  (Route.split 3 3 5 6 1 0 7 7 5 9 0 (Route.ab part70) part153)
private theorem part204 : Route 3 6 11 1 32 14 0 :=
  (Route.bc (Route.split 3 11 3 3 0 1 18 14 0 0 14 (Route.bc (Route.ab part202)) (Route.bc part203)))
private theorem part205 : Route 3 11 11 2 58 0 13 :=
  (Route.split 3 11 5 6 1 1 26 32 0 0 13 (Route.bc part200) (Route.bc part204))
private theorem part206 : Route 3 11 21 3 114 0 12 :=
  (Route.split 3 11 10 11 1 2 56 58 0 0 12 (Route.bc part201) part205)
private theorem part207 : Route 6 11 21 6 111 0 24 :=
  (Route.ab (Route.bc (Route.split 11 21 3 3 3 3 0 0 12 12 111 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part206)))))
private theorem part208 : Route 11 12 21 12 0 105 48 :=
  (Route.bc (Route.split 11 21 6 6 6 6 0 0 24 24 105 (Route.bc (Route.ab part207)) (Route.bc (Route.ab part207))))
private theorem part209 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part34) part151)
private theorem part210 : Route 2 5 5 1 10 0 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 6 2 2 0 (Route.bc (Route.ab part102)) (Route.bc part209)))
private theorem part211 : Route 2 2 4 0 2 6 0 :=
  (Route.bc (Route.split 2 4 1 1 0 0 1 1 0 0 6 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part50))))
private theorem part212 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part49) (Route.bc part49)))
private theorem part213 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part29) (Route.bc part29))
private theorem part214 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part213))))
private theorem part215 : Route 2 4 5 0 13 1 2 :=
  (Route.split 2 4 2 3 0 0 6 7 0 1 2 (Route.bc (Route.ab part211)) (Route.bc part214))
private theorem part216 : Route 2 5 6 0 17 4 1 :=
  (Route.split 2 5 2 4 0 0 4 13 2 2 1 (Route.bc (Route.ab part102)) (Route.bc part215))
private theorem part217 : Route 2 5 11 1 27 8 0 :=
  (Route.split 2 5 5 6 1 0 10 17 4 4 0 (Route.bc part210) part216)
private theorem part218 : Route 4 5 11 2 26 16 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 1 1 8 8 0 0 26 (Route.bc (Route.ab part217)) (Route.bc (Route.ab part217)))))
private theorem part219 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part101 part101)
private theorem part220 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part219 part102)
private theorem part221 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part119 part103)
private theorem part222 : Route 2 5 9 0 20 1 5 :=
  (Route.bc (Route.split 2 9 2 3 0 0 8 12 2 3 1 (Route.bc (Route.ab part220)) (Route.bc part221)))
private theorem part223 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 part119 part209)
private theorem part224 : Route 2 6 9 1 24 0 5 :=
  (Route.bc (Route.split 2 9 3 3 1 0 12 12 2 3 0 (Route.bc part223) (Route.bc part221)))
private theorem part225 : Route 2 9 11 1 44 10 0 :=
  (Route.split 2 9 5 6 0 1 20 24 5 5 0 (Route.bc part222) (Route.bc part224))
private theorem part226 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part7 (Route.ab part7))
private theorem part227 : Route 1 1 11 0 5 6 0 :=
  (Route.split 1 1 5 6 0 0 2 3 3 3 0 part56 part226)
private theorem part228 : Route 1 2 11 0 10 6 0 :=
  (Route.bc (Route.split 1 11 1 1 0 0 5 5 0 0 6 (Route.bc part227) (Route.bc part227)))
private theorem part229 : Route 1 4 11 0 20 6 0 :=
  (Route.bc (Route.split 1 11 2 2 0 0 10 10 0 0 6 (Route.bc part228) (Route.bc part228)))
private theorem part230 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part226) (Route.bc part226)))
private theorem part231 : Route 1 5 6 0 15 3 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 6 9 0 0 3 (Route.bc part230) (Route.bc part27)))
private theorem part232 : Route 1 5 11 0 25 6 0 :=
  (Route.split 1 5 5 6 0 0 10 15 3 3 0 (Route.bc part100) part231)
private theorem part233 : Route 1 9 11 0 45 6 0 :=
  (Route.bc (Route.split 1 11 4 5 0 0 20 25 0 0 6 (Route.bc part229) (Route.bc part232)))
private theorem part234 : Route 3 9 11 1 44 16 0 :=
  (Route.ab (Route.bc (Route.split 9 11 1 2 0 1 6 10 0 0 44 (Route.bc (Route.ab part233)) (Route.bc (Route.ab part225)))))
private theorem part235 : Route 5 9 11 2 43 26 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 1 1 10 16 0 0 43 (Route.bc (Route.ab part225)) (Route.bc (Route.ab part234)))))
private theorem part236 : Route 5 11 13 4 59 0 24 :=
  (Route.split 5 11 4 9 2 2 16 43 0 0 24 (Route.bc (Route.ab part218)) (Route.bc part235))
private theorem part237 : Route 10 11 13 8 55 0 48 :=
  (Route.ab (Route.bc (Route.split 11 13 5 5 4 4 0 0 24 24 55 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part236)))))
private theorem part238 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100)))))
private theorem part239 : Route 4 5 5 0 10 1 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 6 5 10 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part104)))))
private theorem part240 : Route 2 4 6 0 12 6 0 :=
  (Route.split 2 4 3 3 0 0 6 6 3 3 0 (Route.bc part119) (Route.bc part119))
private theorem part241 : Route 4 5 6 1 13 11 0 :=
  (Route.bc (Route.split 4 6 2 3 0 1 6 7 0 0 11 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part187))))
private theorem part242 : Route 4 5 11 1 23 22 0 :=
  (Route.split 4 5 5 6 0 1 10 13 11 11 0 (Route.bc part239) part241)
private theorem part243 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part30)) part21)
private theorem part244 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part243)) (Route.bc part70))
private theorem part245 : Route 3 5 11 2 22 13 0 :=
  (Route.split 3 5 5 6 1 1 8 14 7 6 0 (Route.bc part244) part154)
private theorem part246 : Route 5 7 11 3 35 21 0 :=
  (Route.bc (Route.split 5 11 3 4 2 1 13 22 0 0 21 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part242))))
private theorem part247 : Route 5 11 11 4 57 0 20 :=
  (Route.split 5 11 4 7 1 3 22 35 0 0 20 (Route.bc (Route.ab part242)) (Route.bc part246))
private theorem part248 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part178)) (Route.bc (Route.ab part178))))
private theorem part249 : Route 1 3 5 0 9 2 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 3 6 0 0 2 (Route.bc (Route.ab part56)) (Route.bc part177)))
private theorem part250 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part249)))))
private theorem part251 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part29 part29)
private theorem part252 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part13)) (Route.ab part18))
private theorem part253 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part145)) (Route.bc part252))
private theorem part254 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 2 5 2 1 1 (Route.bc part251) (Route.bc part253))
private theorem part255 : Route 2 5 7 1 16 1 3 :=
  (Route.split 2 5 3 4 0 1 9 7 0 1 3 (Route.bc part250) (Route.bc part254))
private theorem part256 : Route 2 5 11 1 28 1 3 :=
  (Route.split 2 5 4 7 0 1 12 16 0 1 3 (Route.bc part248) part255)
private theorem part257 : Route 4 5 11 2 27 2 6 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 1 1 1 1 3 3 27 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part256)))))
private theorem part258 : Route 2 3 5 0 9 5 0 :=
  (Route.bc (Route.split 2 5 1 2 0 0 3 6 0 0 5 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part175))))
private theorem part259 : Route 3 4 5 0 9 9 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 5 0 0 9 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part258))))
private theorem part260 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part137) (Route.bc part137)))
private theorem part261 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part260) (Route.bc part260))
private theorem part262 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 1 0 7 12 1 0 3 (Route.bc part254) (Route.bc part248))
private theorem part263 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part261)) (Route.bc (Route.ab part262)))))
private theorem part264 : Route 4 5 11 1 28 1 8 :=
  (Route.split 4 5 3 8 0 1 9 19 0 1 8 (Route.bc (Route.ab part259)) part263)
private theorem part265 : Route 5 8 11 3 3 26 14 :=
  (Route.bc (Route.split 5 11 4 4 2 1 2 1 6 8 26 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part264))))
private theorem part266 : Route 2 5 6 0 15 6 0 :=
  (Route.ab (Route.bc (Route.split 5 6 1 1 0 0 3 3 0 0 15 (Route.bc (Route.ab part231)) (Route.bc (Route.ab part231)))))
private theorem part267 : Route 4 5 6 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 6 0 0 15 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part266)))))
private theorem part268 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103))))
private theorem part269 : Route 4 5 6 1 14 9 1 :=
  (Route.split 4 5 3 3 1 0 8 6 3 6 1 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part268)))
private theorem part270 : Route 5 6 8 1 21 1 14 :=
  (Route.split 5 6 4 4 0 1 12 9 0 1 14 (Route.bc (Route.ab part267)) (Route.bc (Route.ab part269)))
private theorem part271 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part34) part119)
private theorem part272 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part30) (Route.bc (Route.ab part145)))
private theorem part273 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 2 4 0 0 4 5 0 2 2 (Route.bc (Route.ab part145)) part272)
private theorem part274 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part273))))
private theorem part275 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part253)))
private theorem part276 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part119)) part275)
private theorem part277 : Route 4 6 6 1 16 1 10 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 7 5 5 1 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part276))))
private theorem part278 : Route 6 6 8 2 2 20 15 :=
  (Route.split 6 6 4 4 1 1 1 1 10 10 15 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part277)))
private theorem part279 : Route 6 8 11 3 3 29 19 :=
  (Route.split 6 8 5 6 1 2 1 2 14 15 19 (Route.bc (Route.ab part270)) (Route.bc part278))
private theorem part280 : Route 8 11 11 6 55 0 33 :=
  (Route.bc (Route.split 8 11 5 6 3 3 26 29 14 19 0 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part279))))
private theorem part281 : Route 11 11 13 10 0 53 51 :=
  (Route.split 11 11 5 8 4 6 0 0 20 33 51 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part280)))
private theorem part282 : Route 11 13 21 18 0 99 45 :=
  (Route.split 11 13 10 11 8 10 0 0 48 51 45 (Route.bc (Route.ab part237)) (Route.bc part281))
private theorem part283 : Route 11 21 25 30 0 93 87 :=
  (Route.split 11 21 12 13 12 18 0 0 48 45 87 (Route.bc part208) (Route.bc part282))
private theorem part284 : Route 2 3 6 0 8 1 3 :=
  (Route.split 2 3 3 3 0 0 5 3 0 1 3 part141 part68)
private theorem part285 : Route 2 5 6 0 13 1 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 5 8 2 3 1 (Route.bc (Route.ab part32)) (Route.bc part284)))
private theorem part286 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part32) (Route.bc part32)))
private theorem part287 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part276))))
private theorem part288 : Route 5 6 6 1 2 12 14 :=
  (Route.bc (Route.split 5 6 2 4 0 1 1 1 5 9 12 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part287))))
private theorem part289 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part139) (Route.bc part140))
private theorem part290 : Route 3 3 3 0 0 5 5 :=
  (Route.split 3 3 1 2 0 0 0 0 2 3 5 (Route.bc (Route.ab part289)) (Route.bc (Route.ab part141)))
private theorem part291 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part138 part160)
private theorem part292 : Route 1 2 3 0 1 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 0 2 (Route.bc part291) (Route.bc part7)))
private theorem part293 : Route 2 3 3 0 4 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 2 2 1 2 1 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part30))))
private theorem part294 : Route 3 3 3 0 1 4 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 4 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part293))))
private theorem part295 : Route 3 3 6 0 1 9 5 :=
  (Route.split 3 3 3 3 0 0 0 1 5 4 5 part290 part294)
private theorem part296 : Route 3 3 6 1 1 8 3 :=
  (Route.split 3 3 2 4 1 0 0 1 2 6 3 (Route.bc (Route.ab part151)) part164)
private theorem part297 : Route 3 6 6 1 2 8 8 :=
  (Route.split 3 6 3 3 0 1 1 1 5 3 8 (Route.bc part295) (Route.bc part296))
private theorem part298 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part151))))
private theorem part299 : Route 3 3 6 1 1 7 4 :=
  (Route.split 3 3 3 3 1 0 0 1 3 4 4 part298 part294)
private theorem part300 : Route 3 3 6 0 1 8 5 :=
  (Route.split 3 3 3 3 0 0 0 1 5 3 5 part290 part69)
private theorem part301 : Route 3 6 6 1 2 7 9 :=
  (Route.bc (Route.split 3 6 3 3 1 0 1 1 4 5 7 (Route.bc part299) (Route.bc part300)))
private theorem part302 : Route 6 6 6 2 1 15 17 :=
  (Route.ab (Route.bc (Route.split 6 6 3 3 1 1 8 7 8 9 1 (Route.bc (Route.ab part297)) (Route.bc (Route.ab part301)))))
private theorem part303 : Route 6 6 11 3 27 31 0 :=
  (Route.split 6 6 5 6 1 2 12 15 14 17 0 (Route.bc (Route.ab part288)) (Route.bc (Route.ab part302)))
private theorem part304 : Route 6 11 11 5 57 0 25 :=
  (Route.split 6 11 5 6 2 3 26 31 0 0 25 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part303)))
private theorem part305 : Route 6 11 11 4 58 0 25 :=
  (Route.split 6 11 5 6 2 2 26 32 0 0 25 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part42)))
private theorem part306 : Route 11 11 12 9 0 50 53 :=
  (Route.split 11 11 6 6 5 4 0 0 25 25 53 (Route.bc (Route.ab part304)) (Route.bc (Route.ab part305)))
private theorem part307 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part177) (Route.bc part249))
private theorem part308 : Route 2 5 5 0 15 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 2 2 15 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part307)))))
private theorem part309 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part84)) (Route.bc part243))
private theorem part310 : Route 4 5 5 0 15 1 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 4 3 15 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part309)))))
private theorem part311 : Route 4 5 11 1 28 18 0 :=
  (Route.split 4 5 5 6 0 1 15 13 7 11 0 (Route.bc part310) part241)
private theorem part312 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10)))
private theorem part313 : Route 3 4 6 1 1 10 3 :=
  (Route.split 3 4 3 3 0 1 0 1 6 4 3 (Route.bc part312) (Route.bc part147))
private theorem part314 : Route 4 6 6 1 19 1 8 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 10 5 3 1 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part313))))
private theorem part315 : Route 4 6 11 2 31 17 0 :=
  (Route.split 4 6 5 6 1 1 12 19 9 8 0 (Route.bc part287) (Route.bc part314))
private theorem part316 : Route 4 11 11 3 59 0 16 :=
  (Route.split 4 11 5 6 1 2 28 31 0 0 16 (Route.bc part311) (Route.bc part315))
private theorem part317 : Route 6 9 11 2 43 32 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 1 1 16 16 0 0 43 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part234)))))
private theorem part318 : Route 9 11 11 4 58 0 41 :=
  (Route.split 9 11 5 6 2 2 26 32 0 0 41 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part317)))
private theorem part319 : Route 11 11 13 7 0 57 55 :=
  (Route.split 11 11 4 9 3 4 0 0 16 41 55 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part318)))
private theorem part320 : Route 11 11 25 16 0 107 46 :=
  (Route.split 11 11 12 13 9 7 0 0 50 57 46 part306 part319)
private theorem part321 : Route 11 22 25 32 0 91 92 :=
  (Route.bc (Route.split 11 25 11 11 16 16 0 0 46 46 91 (Route.bc part320) (Route.bc part320)))
private theorem part322 : Route 11 25 43 62 0 179 61 :=
  (Route.split 11 25 21 22 30 32 0 0 87 92 61 (Route.bc part283) (Route.bc part321))
private theorem part323 : Route 11 43 49 121 0 120 120 :=
  (Route.split 11 43 24 25 59 62 0 0 59 61 120 (Route.bc part195) (Route.bc part322))
private theorem part324 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part13 part14)
private theorem part325 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part324)) (Route.bc (Route.ab part324))))
private theorem part326 : Route 2 2 11 0 1 10 2 :=
  (Route.split 2 2 5 6 0 0 0 1 5 5 2 part325 part32)
private theorem part327 : Route 2 4 11 0 20 1 4 :=
  (Route.bc (Route.split 2 11 2 2 0 0 10 10 2 2 1 (Route.bc (Route.ab part326)) (Route.bc (Route.ab part326))))
private theorem part328 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part253))))
private theorem part329 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part126) (Route.bc part328))
private theorem part330 : Route 3 4 11 1 19 1 5 :=
  (Route.split 3 4 5 6 0 1 10 9 0 1 5 part109 part329)
private theorem part331 : Route 4 5 11 1 2 19 9 :=
  (Route.bc (Route.split 4 11 2 3 0 1 1 1 4 5 19 (Route.bc (Route.ab part327)) (Route.bc (Route.ab part330))))
private theorem part332 : Route 4 7 11 1 3 19 13 :=
  (Route.bc (Route.split 4 11 2 5 0 1 1 2 4 9 19 (Route.bc (Route.ab part327)) (Route.bc part331)))
private theorem part333 : Route 3 5 7 1 2 6 8 :=
  (Route.split 3 5 3 4 0 1 1 1 3 3 8 (Route.bc part197) (Route.bc part148))
private theorem part334 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part101 part19)
private theorem part335 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part102))))
private theorem part336 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31)))
private theorem part337 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part338 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part337)
private theorem part339 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part338) (Route.bc (Route.ab part161))))
private theorem part340 : Route 1 3 3 0 1 0 3 :=
  (Route.bc (Route.split 1 3 1 2 0 0 0 1 1 2 0 (Route.bc part338) (Route.bc part339)))
private theorem part341 : Route 3 3 4 0 5 6 1 :=
  (Route.split 3 3 1 3 0 0 0 5 3 3 1 (Route.bc (Route.ab part340)) (Route.bc (Route.ab (Route.bc part69))))
private theorem part342 : Route 3 4 5 0 9 1 6 :=
  (Route.split 3 4 2 3 0 0 4 5 0 1 6 (Route.bc (Route.ab part336)) (Route.bc part341))
private theorem part343 : Route 4 5 5 1 1 8 9 :=
  (Route.bc (Route.split 4 5 2 3 1 0 0 1 3 6 8 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part342))))
private theorem part344 : Route 4 5 7 2 1 12 7 :=
  (Route.split 4 5 2 5 1 1 0 1 3 9 7 (Route.bc (Route.ab part335)) (Route.bc part343))
private theorem part345 : Route 5 7 7 3 18 0 15 :=
  (Route.bc (Route.split 5 7 3 4 1 2 6 12 8 7 0 (Route.bc (Route.ab part333)) (Route.bc (Route.ab part344))))
private theorem part346 : Route 7 7 11 3 1 38 18 :=
  (Route.split 7 7 5 6 3 0 0 1 15 23 18 (Route.bc (Route.ab part345)) (Route.bc (Route.ab part132)))
private theorem part347 : Route 7 11 11 4 57 0 31 :=
  (Route.bc (Route.split 7 11 4 7 1 3 19 38 13 18 0 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part346))))
private theorem part348 : Route 11 11 12 8 0 51 53 :=
  (Route.split 11 11 5 7 4 4 0 0 20 31 53 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part347)))
private theorem part349 : Route 11 12 22 16 0 106 43 :=
  (Route.split 11 12 11 11 8 8 0 0 53 53 43 (Route.bc part348) (Route.bc part348))
private theorem part350 : Route 11 12 43 29 0 211 30 :=
  (Route.split 11 12 21 22 13 16 0 0 105 106 30 part136 part349)
private theorem part351 : Route 11 12 43 30 0 210 29 :=
  (Route.split 11 12 21 22 14 16 0 0 104 106 29 part193 part349)
private theorem part352 : Route 11 24 43 59 0 181 59 :=
  (Route.bc (Route.split 11 43 12 12 29 30 0 0 30 29 181 (Route.bc part350) (Route.bc part351)))
private theorem part353 : Route 3 7 11 1 38 14 0 :=
  (Route.bc (Route.split 3 11 3 4 0 1 18 20 0 0 14 (Route.bc (Route.ab part202)) (Route.bc part55)))
private theorem part354 : Route 6 7 11 2 37 28 0 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 1 1 14 14 0 0 37 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part353)))))
private theorem part355 : Route 6 11 11 3 59 0 27 :=
  (Route.split 6 11 4 7 1 2 22 37 0 0 27 (Route.bc (Route.ab part190)) (Route.bc part354))
private theorem part356 : Route 11 11 12 7 0 52 55 :=
  (Route.split 11 11 6 6 3 4 0 0 27 25 55 (Route.bc (Route.ab part355)) (Route.bc (Route.ab part305)))
private theorem part357 : Route 11 12 22 15 0 108 44 :=
  (Route.split 11 12 11 11 8 7 0 0 53 55 44 (Route.bc part348) (Route.bc part356))
private theorem part358 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part13 part162)
private theorem part359 : Route 2 3 5 0 2 4 3 :=
  (Route.bc (Route.split 2 5 1 2 0 0 1 1 1 2 4 (Route.bc (Route.ab part358)) (Route.bc part102)))
private theorem part360 : Route 3 3 5 1 1 7 3 :=
  (Route.split 3 3 2 3 0 1 1 0 3 4 3 (Route.bc (Route.ab part293)) (Route.bc part298))
private theorem part361 : Route 3 5 5 1 11 1 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 4 7 3 3 1 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part360))))
private theorem part362 : Route 3 5 11 2 25 12 0 :=
  (Route.split 3 5 5 6 1 1 11 14 6 6 0 (Route.bc part361) part154)
private theorem part363 : Route 5 6 11 3 26 24 0 :=
  (Route.bc (Route.split 5 11 3 3 1 2 14 12 0 0 24 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part362))))
private theorem part364 : Route 6 11 11 5 56 0 24 :=
  (Route.split 6 11 5 6 3 2 24 32 0 0 24 (Route.bc (Route.ab part363)) (Route.bc (Route.ab part42)))
private theorem part365 : Route 11 11 13 9 0 55 52 :=
  (Route.split 11 11 6 7 5 4 0 0 24 31 52 (Route.bc (Route.ab part364)) (Route.bc (Route.ab part347)))
private theorem part366 : Route 11 13 22 16 0 107 48 :=
  (Route.split 11 13 11 11 9 7 0 0 52 55 48 (Route.bc part365) (Route.bc part319))
private theorem part367 : Route 11 22 25 31 0 92 92 :=
  (Route.split 11 22 12 13 15 16 0 0 44 48 92 (Route.bc part357) (Route.bc part366))
private theorem part368 : Route 11 25 43 61 0 179 62 :=
  (Route.split 11 25 21 22 30 31 0 0 87 92 62 (Route.bc part283) (Route.bc part367))
private theorem part369 : Route 11 43 49 120 0 121 120 :=
  (Route.split 11 43 24 25 59 61 0 0 59 62 120 (Route.bc part352) (Route.bc part368))
private theorem part370 : Route 11 49 86 241 0 240 0 :=
  (Route.split 11 49 43 43 121 120 0 0 120 120 0 (Route.bc part323) (Route.bc part369))
private theorem part371 : Route 5 11 11 3 51 0 25 :=
  (Route.split 5 11 2 9 1 2 8 43 0 0 25 (Route.bc (Route.ab part217)) (Route.bc part235))
private theorem part372 : Route 5 11 24 7 110 0 21 :=
  (Route.split 5 11 11 13 3 4 51 59 0 0 21 part371 part236)
private theorem part373 : Route 10 11 24 14 103 0 42 :=
  (Route.ab (Route.bc (Route.split 11 24 5 5 7 7 0 0 21 21 103 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part372)))))
private theorem part374 : Route 11 11 12 8 0 50 54 :=
  (Route.split 11 11 6 6 4 4 0 0 25 25 54 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part305)))
private theorem part375 : Route 11 11 24 15 0 102 47 :=
  (Route.split 11 11 12 12 8 7 0 0 50 52 47 part374 part356)
private theorem part376 : Route 11 21 24 29 0 88 89 :=
  (Route.bc (Route.split 11 24 10 11 14 15 0 0 42 47 88 (Route.bc (Route.ab part373)) (Route.bc part375)))
private theorem part377 : Route 5 5 5 0 1 10 14 :=
  (Route.bc (Route.split 5 5 2 3 0 0 0 1 6 8 10 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part105))))
private theorem part378 : Route 5 5 8 1 1 15 13 :=
  (Route.split 5 5 3 5 1 0 0 1 5 10 13 (Route.bc (Route.ab part157)) part377)
private theorem part379 : Route 5 5 13 1 2 25 13 :=
  (Route.split 5 5 5 8 0 1 1 1 10 15 13 part377 part378)
private theorem part380 : Route 5 5 6 2 0 10 12 :=
  (Route.split 5 5 3 3 1 1 0 0 5 5 12 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part157)))
private theorem part381 : Route 3 4 5 0 8 8 1 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 3 0 1 8 (Route.bc (Route.ab part142)) (Route.bc (Route.ab part243))))
private theorem part382 : Route 4 5 5 0 14 1 8 :=
  (Route.split 4 5 2 3 0 0 6 8 0 1 8 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part381)))
private theorem part383 : Route 5 5 7 1 1 13 13 :=
  (Route.split 5 5 3 4 1 0 0 1 5 8 13 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part382)))
private theorem part384 : Route 5 5 13 3 1 23 11 :=
  (Route.split 5 5 6 7 2 1 0 1 10 13 11 part380 part383)
private theorem part385 : Route 5 10 13 4 3 22 24 :=
  (Route.bc (Route.split 5 13 5 5 1 3 2 1 13 11 22 (Route.bc part379) (Route.bc part384)))
private theorem part386 : Route 5 5 6 1 12 14 1 :=
  (Route.bc (Route.split 5 6 2 3 0 1 6 6 0 1 14 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part154))))
private theorem part387 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part8) part9)
private theorem part388 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part387)))))
private theorem part389 : Route 3 3 5 0 0 10 3 :=
  (Route.split 3 3 2 3 0 0 0 0 4 6 3 (Route.bc (Route.ab part196)) (Route.bc part11))
private theorem part390 : Route 3 5 5 0 0 5 10 :=
  (Route.split 3 5 2 3 0 0 0 0 2 3 10 (Route.bc (Route.ab part388)) (Route.bc part389))
private theorem part391 : Route 5 5 6 0 15 15 0 :=
  (Route.split 5 5 3 3 0 0 5 10 10 5 0 (Route.bc (Route.ab part390)) (Route.bc (Route.ab (Route.bc part390))))
private theorem part392 : Route 5 6 10 1 27 1 14 :=
  (Route.split 5 6 5 5 1 0 12 15 1 0 14 (Route.bc part386) (Route.bc part391))
private theorem part393 : Route 3 6 10 0 28 1 9 :=
  (Route.split 3 6 5 5 0 0 13 15 1 0 9 (Route.bc part199) (Route.bc part63))
private theorem part394 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part25) part26)
private theorem part395 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part394)))))
private theorem part396 : Route 3 4 5 0 0 5 8 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 4 4 5 (Route.bc (Route.ab part395)) (Route.bc (Route.ab part395))))
private theorem part397 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 2 4 0 1 4 5 0 1 1 (Route.bc (Route.ab part145)) part253)
private theorem part398 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part69) (Route.bc part69))
private theorem part399 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part397)) (Route.bc part398)))
private theorem part400 : Route 3 5 10 1 3 17 4 :=
  (Route.split 3 5 4 6 0 1 0 3 8 9 4 (Route.bc part396) part399)
private theorem part401 : Route 3 5 10 1 3 9 8 :=
  (Route.split 3 5 3 7 0 1 1 2 3 6 8 (Route.bc part197) part333)
private theorem part402 : Route 5 6 10 2 26 2 12 :=
  (Route.bc (Route.split 5 10 3 3 1 1 17 9 4 8 2 (Route.bc (Route.ab part400)) (Route.bc (Route.ab part401))))
private theorem part403 : Route 6 8 10 2 3 26 21 :=
  (Route.bc (Route.split 6 10 3 5 0 2 1 2 9 12 26 (Route.bc (Route.ab part393)) (Route.bc (Route.ab part402))))
private theorem part404 : Route 6 10 13 3 4 35 25 :=
  (Route.split 6 10 5 8 1 2 1 3 14 21 25 (Route.bc (Route.ab part392)) (Route.bc part403))
private theorem part405 : Route 10 11 13 7 57 0 49 :=
  (Route.bc (Route.split 10 13 5 6 4 3 22 35 24 25 0 (Route.bc (Route.ab part385)) (Route.bc (Route.ab part404))))
private theorem part406 : Route 11 13 21 14 0 104 50 :=
  (Route.split 11 13 10 11 7 7 0 0 49 55 50 (Route.bc (Route.ab part405)) (Route.bc part319))
private theorem part407 : Route 11 21 25 27 0 96 91 :=
  (Route.split 11 21 12 13 13 14 0 0 46 50 91 (Route.bc part136) (Route.bc part406))
private theorem part408 : Route 11 21 49 56 0 184 62 :=
  (Route.split 11 21 24 25 29 27 0 0 88 96 62 part376 part407)
private theorem part409 : Route 10 11 11 6 48 0 50 :=
  (Route.ab (Route.bc (Route.split 11 11 5 5 3 3 0 0 25 25 48 (Route.bc (Route.ab part371)) (Route.bc (Route.ab part371)))))
private theorem part410 : Route 10 11 24 13 105 0 43 :=
  (Route.split 10 11 11 13 6 7 48 57 0 0 43 part409 part405)
private theorem part411 : Route 11 12 24 16 0 102 51 :=
  (Route.split 11 12 12 12 8 8 0 0 51 51 51 part135 part135)
private theorem part412 : Route 11 22 24 29 0 89 94 :=
  (Route.bc (Route.split 11 24 10 12 13 16 0 0 43 51 89 (Route.bc (Route.ab part410)) (Route.bc part411)))
private theorem part413 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part253)))
private theorem part414 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 3 4 0 1 6 5 0 1 5 (Route.bc part126) part413)
private theorem part415 : Route 4 5 7 1 2 11 9 :=
  (Route.bc (Route.split 4 7 2 3 0 1 1 1 4 5 11 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part414))))
private theorem part416 : Route 4 7 7 1 3 11 13 :=
  (Route.bc (Route.split 4 7 2 5 0 1 1 2 4 9 11 (Route.bc (Route.ab part123)) (Route.bc part415)))
private theorem part417 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part15 part138)
private theorem part418 : Route 1 2 2 1 0 0 1 :=
  (Route.split 1 2 1 1 0 1 0 0 0 0 1 (Route.bc part1) (Route.bc part417))
private theorem part419 : Route 2 2 3 1 1 3 0 :=
  (Route.split 2 2 1 2 1 0 0 1 1 2 0 (Route.bc (Route.ab part418)) (Route.bc part29))
private theorem part420 : Route 2 3 3 1 2 0 3 :=
  (Route.split 2 3 1 2 0 1 1 1 0 0 3 (Route.bc (Route.ab part8)) (Route.bc part419))
private theorem part421 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 0 1 1 0 3 3 2 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part420)))
private theorem part422 : Route 3 3 7 1 1 12 2 :=
  (Route.split 3 3 3 4 0 1 0 1 6 6 2 (Route.bc part11) part421)
private theorem part423 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part145)))
private theorem part424 : Route 3 4 4 0 0 4 8 :=
  (Route.split 3 4 2 2 0 0 0 0 2 2 8 (Route.bc (Route.ab part423)) (Route.bc (Route.ab part423)))
private theorem part425 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 1 0 1 0 4 8 3 (Route.bc part147) (Route.bc part424))
private theorem part426 : Route 3 7 7 2 2 5 11 :=
  (Route.split 3 7 3 4 1 1 1 1 2 3 11 (Route.bc part422) (Route.bc part425))
private theorem part427 : Route 7 7 7 3 1 18 22 :=
  (Route.ab (Route.bc (Route.split 7 7 3 4 2 1 5 13 11 11 1 (Route.bc (Route.ab part426)) (Route.bc (Route.ab (Route.bc part416))))))
private theorem part428 : Route 7 7 11 4 29 35 0 :=
  (Route.split 7 7 4 7 1 3 11 18 13 22 0 (Route.bc (Route.ab part416)) (Route.bc (Route.ab part427)))
private theorem part429 : Route 7 11 13 6 57 0 33 :=
  (Route.split 7 11 6 7 2 4 28 29 0 0 33 (Route.bc (Route.ab part354)) (Route.bc part428))
private theorem part430 : Route 11 12 13 10 0 53 57 :=
  (Route.bc (Route.split 11 13 5 7 4 6 0 0 24 33 53 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part429))))
private theorem part431 : Route 11 13 22 18 0 105 45 :=
  (Route.split 11 13 10 12 8 10 0 0 48 57 45 (Route.bc (Route.ab part237)) (Route.bc part430))
private theorem part432 : Route 11 22 25 33 0 89 90 :=
  (Route.split 11 22 12 13 15 18 0 0 44 45 90 (Route.bc part357) (Route.bc part431))
private theorem part433 : Route 11 22 49 62 0 178 61 :=
  (Route.split 11 22 24 25 29 33 0 0 89 89 61 part412 part432)
private theorem part434 : Route 11 43 49 118 0 122 123 :=
  (Route.bc (Route.split 11 49 21 22 56 62 0 0 62 61 122 (Route.bc part408) (Route.bc part433)))
private theorem part435 : Route 3 11 11 1 62 0 14 :=
  (Route.split 3 11 5 6 0 1 30 32 0 0 14 (Route.bc part64) (Route.bc part204))
private theorem part436 : Route 3 11 22 3 120 0 12 :=
  (Route.split 3 11 11 11 2 1 58 62 0 0 12 part205 part435)
private theorem part437 : Route 3 11 43 6 234 0 9 :=
  (Route.split 3 11 21 22 3 3 114 120 0 0 9 part206 part436)
private theorem part438 : Route 6 11 43 12 228 0 18 :=
  (Route.ab (Route.bc (Route.split 11 43 3 3 6 6 0 0 9 9 228 (Route.bc (Route.ab part437)) (Route.bc (Route.ab part437)))))
private theorem part439 : Route 11 12 43 24 0 216 36 :=
  (Route.bc (Route.split 11 43 6 6 12 12 0 0 18 18 216 (Route.bc (Route.ab part438)) (Route.bc (Route.ab part438))))
private theorem part440 : Route 11 24 43 48 0 192 72 :=
  (Route.bc (Route.split 11 43 12 12 24 24 0 0 36 36 192 (Route.bc part439) (Route.bc part439)))
private theorem part441 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part336)))
private theorem part442 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part336)) (Route.bc part328))
private theorem part443 : Route 3 4 9 1 15 1 5 :=
  (Route.split 3 4 4 5 0 1 8 7 0 1 5 part441 part442)
private theorem part444 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part68)))
private theorem part445 : Route 3 4 7 0 15 8 1 :=
  (Route.split 3 4 3 4 0 0 7 8 3 5 1 (Route.bc (Route.ab part444)) (Route.bc part46))
private theorem part446 : Route 3 5 5 0 15 1 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 2 3 15 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part309)))))
private theorem part447 : Route 3 5 7 1 19 7 0 :=
  (Route.split 3 5 2 5 1 0 4 15 2 5 0 (Route.bc (Route.ab part99)) (Route.bc part446))
private theorem part448 : Route 3 7 9 1 34 1 7 :=
  (Route.split 3 7 4 5 0 1 15 19 1 0 7 (Route.bc part445) (Route.bc part447))
private theorem part449 : Route 3 9 11 2 49 12 0 :=
  (Route.split 3 9 4 7 1 1 15 34 5 7 0 (Route.bc part443) (Route.bc part448))
private theorem part450 : Route 3 6 11 2 30 12 0 :=
  (Route.bc (Route.split 3 11 3 3 1 1 15 15 0 0 12 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part72))))
private theorem part451 : Route 3 5 6 1 16 0 5 :=
  (Route.split 3 5 3 3 0 1 9 7 0 0 5 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part70)))
private theorem part452 : Route 3 6 11 1 34 13 0 :=
  (Route.split 3 6 5 6 1 0 16 18 5 8 0 (Route.bc part451) (Route.bc part40))
private theorem part453 : Route 3 11 12 3 64 0 11 :=
  (Route.split 3 11 6 6 2 1 30 34 0 0 11 (Route.bc part450) (Route.bc part452))
private theorem part454 : Route 3 11 21 5 113 0 9 :=
  (Route.split 3 11 9 12 2 3 49 64 0 0 9 (Route.bc part449) part453)
private theorem part455 : Route 6 11 21 10 108 0 18 :=
  (Route.ab (Route.bc (Route.split 11 21 3 3 5 5 0 0 9 9 108 (Route.bc (Route.ab part454)) (Route.bc (Route.ab part454)))))
private theorem part456 : Route 2 5 6 0 15 0 5 :=
  (Route.split 2 5 2 4 0 0 5 10 0 0 5 (Route.bc part137) (Route.bc part260))
private theorem part457 : Route 2 5 10 0 25 0 5 :=
  (Route.split 2 5 4 6 0 0 10 15 0 0 5 (Route.bc part260) part456)
private theorem part458 : Route 4 5 5 2 9 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 0 0 4 4 9 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part210)))))
private theorem part459 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part162)) (Route.bc part30)))
private theorem part460 : Route 2 3 6 0 2 5 3 :=
  (Route.split 2 3 3 3 0 0 0 2 3 2 3 part5 part459)
private theorem part461 : Route 3 5 6 0 15 2 6 :=
  (Route.bc (Route.split 3 6 2 3 0 0 5 10 3 3 2 (Route.bc (Route.ab part460)) (Route.bc (Route.ab part398))))
private theorem part462 : Route 5 5 6 0 2 15 11 :=
  (Route.bc (Route.split 5 6 2 3 0 0 0 2 5 6 15 (Route.bc (Route.ab part456)) (Route.bc (Route.ab part461))))
private theorem part463 : Route 5 5 10 2 2 23 9 :=
  (Route.split 5 5 4 6 2 0 0 2 8 15 9 (Route.bc (Route.ab part458)) part462)
private theorem part464 : Route 5 7 10 2 2 23 14 :=
  (Route.bc (Route.split 5 10 2 5 0 2 0 2 5 9 23 (Route.bc (Route.ab part457)) (Route.bc part463)))
private theorem part465 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part151 part119)
private theorem part466 : Route 2 5 7 1 15 0 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 6 9 2 2 0 (Route.bc (Route.ab part122)) (Route.bc part465)))
private theorem part467 : Route 4 5 7 2 14 0 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 0 0 4 4 14 (Route.bc (Route.ab part466)) (Route.bc (Route.ab part466)))))
private theorem part468 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part31) (Route.bc part34))
private theorem part469 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part5 part468)
private theorem part470 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part68)))
private theorem part471 : Route 3 3 7 0 3 11 3 :=
  (Route.split 3 3 3 4 0 0 1 2 5 6 3 (Route.bc part69) part470)
private theorem part472 : Route 3 5 7 0 16 3 6 :=
  (Route.bc (Route.split 3 7 2 3 0 0 5 11 3 3 3 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part471))))
private theorem part473 : Route 5 5 7 1 3 15 10 :=
  (Route.bc (Route.split 5 7 2 3 1 0 0 3 4 6 15 (Route.bc (Route.ab part466)) (Route.bc (Route.ab part472))))
private theorem part474 : Route 5 7 7 2 3 14 14 :=
  (Route.split 5 7 2 5 1 1 0 3 4 10 14 (Route.bc (Route.ab part466)) (Route.bc part473))
private theorem part475 : Route 5 7 11 4 3 22 12 :=
  (Route.split 5 7 4 7 2 2 0 3 8 14 12 (Route.bc (Route.ab part467)) part474)
private theorem part476 : Route 5 7 21 6 5 45 10 :=
  (Route.split 5 7 10 11 2 4 2 3 23 22 10 part464 part475)
private theorem part477 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part5 part68)
private theorem part478 : Route 2 3 12 0 3 10 3 :=
  (Route.split 2 3 6 6 0 0 0 3 6 4 3 part92 part477)
private theorem part479 : Route 3 4 8 2 18 0 2 :=
  (Route.split 3 4 4 4 1 1 9 9 0 0 2 part53 part53)
private theorem part480 : Route 3 4 12 3 27 0 1 :=
  (Route.split 3 4 4 8 1 2 9 18 0 0 1 part53 part479)
private theorem part481 : Route 3 6 12 3 37 0 4 :=
  (Route.bc (Route.split 3 12 2 4 0 3 10 27 3 1 0 (Route.bc (Route.ab part478)) (Route.bc part480)))
private theorem part482 : Route 3 6 15 3 46 1 4 :=
  (Route.split 3 6 3 12 0 3 9 37 1 0 4 (Route.bc (Route.ab part153)) part481)
private theorem part483 : Route 3 6 18 3 55 2 4 :=
  (Route.split 3 6 3 15 0 3 9 46 1 1 4 (Route.bc (Route.ab part153)) part482)
private theorem part484 : Route 3 6 21 3 64 3 4 :=
  (Route.split 3 6 3 18 0 3 9 55 1 2 4 (Route.bc (Route.ab part153)) part483)
private theorem part485 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part34 part145)
private theorem part486 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc part485) (Route.bc part485)))
private theorem part487 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part444)) (Route.bc (Route.ab part47)))
private theorem part488 : Route 4 5 6 0 16 10 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 7 9 0 1 10 (Route.bc (Route.ab part486)) (Route.bc (Route.ab part487))))
private theorem part489 : Route 4 6 10 1 30 2 9 :=
  (Route.split 4 6 5 5 0 1 16 14 1 1 9 (Route.bc part488) (Route.bc part269))
private theorem part490 : Route 2 3 11 0 15 1 3 :=
  (Route.split 2 3 5 6 0 0 6 9 1 0 3 part103 part271)
private theorem part491 : Route 3 4 11 0 2 15 6 :=
  (Route.bc (Route.split 3 11 2 2 0 0 1 1 3 3 15 (Route.bc (Route.ab part490)) (Route.bc (Route.ab part490))))
private theorem part492 : Route 3 4 5 0 0 10 4 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 2 2 10 (Route.bc (Route.ab part388)) (Route.bc (Route.ab part388))))
private theorem part493 : Route 3 4 11 1 1 20 3 :=
  (Route.split 3 4 5 6 0 1 0 1 10 10 3 part492 part313)
private theorem part494 : Route 4 6 11 1 35 1 9 :=
  (Route.bc (Route.split 4 11 3 3 0 1 15 20 6 3 1 (Route.bc (Route.ab part491)) (Route.bc (Route.ab part493))))
private theorem part495 : Route 4 6 21 2 65 3 8 :=
  (Route.split 4 6 10 11 1 1 30 35 2 1 8 part489 part494)
private theorem part496 : Route 6 7 21 5 6 62 12 :=
  (Route.bc (Route.split 6 21 3 4 3 2 3 3 4 8 62 (Route.bc (Route.ab part484)) (Route.bc (Route.ab part495))))
private theorem part497 : Route 7 11 21 11 107 0 22 :=
  (Route.bc (Route.split 7 21 5 6 6 5 45 62 10 12 0 (Route.bc (Route.ab part476)) (Route.bc (Route.ab part496))))
private theorem part498 : Route 11 13 21 21 0 97 40 :=
  (Route.bc (Route.split 11 21 6 7 10 11 0 0 18 22 97 (Route.bc (Route.ab part455)) (Route.bc (Route.ab part497))))
private theorem part499 : Route 11 21 25 34 0 86 84 :=
  (Route.split 11 21 12 13 13 21 0 0 46 40 84 (Route.bc part136) (Route.bc part498))
private theorem part500 : Route 10 11 11 8 53 0 40 :=
  (Route.ab (Route.bc (Route.split 11 11 5 5 4 4 0 0 20 20 53 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part247)))))
private theorem part501 : Route 11 11 15 12 0 60 49 :=
  (Route.split 11 11 5 10 4 8 0 0 20 40 49 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part500)))
private theorem part502 : Route 11 11 25 20 0 100 41 :=
  (Route.split 11 11 10 15 8 12 0 0 40 60 41 (Route.bc (Route.ab part500)) part501)
private theorem part503 : Route 11 22 25 40 0 80 82 :=
  (Route.bc (Route.split 11 25 11 11 20 20 0 0 41 41 80 (Route.bc part502) (Route.bc part502)))
private theorem part504 : Route 11 25 43 74 0 166 46 :=
  (Route.split 11 25 21 22 34 40 0 0 84 82 46 (Route.bc part499) (Route.bc part503))
private theorem part505 : Route 11 43 49 122 0 118 118 :=
  (Route.split 11 43 24 25 48 74 0 0 72 46 118 (Route.bc part440) (Route.bc part504))
private theorem part506 : Route 11 49 86 240 0 241 0 :=
  (Route.split 11 49 43 43 118 122 0 0 123 118 0 (Route.bc part434) (Route.bc part505))
private theorem part507 : Route 11 86 98 481 0 0 0 :=
  (Route.split 11 86 49 49 241 240 0 0 0 0 0 (Route.bc part370) (Route.bc part506))
theorem route_11_86_98 : Route 11 86 98 481 0 0 0 := part507
private theorem part508 : Route 4 5 9 0 20 2 10 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 0 0 1 1 5 5 20 (Route.bc (Route.ab part222)) (Route.bc (Route.ab part222)))))
private theorem part509 : Route 2 2 10 0 1 9 2 :=
  (Route.split 2 2 5 5 0 0 0 1 5 4 2 part325 part102)
private theorem part510 : Route 2 4 10 0 2 9 4 :=
  (Route.bc (Route.split 2 10 2 2 0 0 1 1 2 2 9 (Route.bc part509) (Route.bc part509)))
private theorem part511 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part119)))
private theorem part512 : Route 3 4 10 1 1 13 5 :=
  (Route.split 3 4 4 6 0 1 0 1 6 7 5 part511 part276)
private theorem part513 : Route 4 5 10 1 22 1 9 :=
  (Route.bc (Route.split 4 10 2 3 0 1 9 13 4 5 1 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part512))))
private theorem part514 : Route 4 5 19 1 42 3 9 :=
  (Route.split 4 5 9 10 0 1 20 22 2 1 9 part508 part513)
private theorem part515 : Route 2 4 6 2 0 4 2 :=
  (Route.split 2 4 3 3 1 1 0 0 2 2 2 (Route.bc part186) (Route.bc part186))
private theorem part516 : Route 4 5 6 2 13 0 7 :=
  (Route.bc (Route.split 4 6 2 3 2 0 4 9 2 5 0 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part274))))
private theorem part517 : Route 4 5 6 0 15 0 10 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 0 0 5 5 15 (Route.bc (Route.ab part456)) (Route.bc (Route.ab part456)))))
private theorem part518 : Route 5 6 8 2 0 17 13 :=
  (Route.split 5 6 4 4 2 0 0 0 7 10 13 (Route.bc (Route.ab part516)) (Route.bc (Route.ab part517)))
private theorem part519 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part29 part30)
private theorem part520 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part26)) (Route.bc (Route.ab (Route.bc part26))))))
private theorem part521 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part145)) part520)
private theorem part522 : Route 2 5 5 0 10 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 0 3 7 2 2 2 (Route.bc (Route.ab part519)) (Route.bc part521)))
private theorem part523 : Route 3 5 5 0 10 2 7 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 2 3 4 10 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part522)))))
private theorem part524 : Route 5 5 6 0 3 15 10 :=
  (Route.split 5 5 3 3 0 0 2 1 7 8 10 (Route.bc (Route.ab part523)) (Route.bc (Route.ab part105)))
private theorem part525 : Route 5 6 6 2 0 12 13 :=
  (Route.split 5 6 2 4 0 2 0 0 5 7 13 (Route.bc (Route.ab part456)) (Route.bc (Route.ab part516)))
private theorem part526 : Route 5 6 11 2 3 22 13 :=
  (Route.split 5 6 5 6 0 2 3 0 10 12 13 (Route.bc part524) part525)
private theorem part527 : Route 5 6 19 4 3 39 11 :=
  (Route.split 5 6 8 11 2 2 0 3 17 22 11 part518 part526)
private theorem part528 : Route 5 10 19 5 6 38 20 :=
  (Route.bc (Route.split 5 19 4 6 1 4 3 3 9 11 38 (Route.bc (Route.ab part514)) (Route.bc part527)))
private theorem part529 : Route 2 4 6 0 14 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 7 0 0 5 (Route.bc (Route.ab part485)) (Route.bc (Route.ab part485))))
private theorem part530 : Route 4 4 6 0 10 14 0 :=
  (Route.bc (Route.split 4 6 2 2 0 0 5 5 0 0 14 (Route.bc (Route.ab part529)) (Route.bc (Route.ab part529))))
private theorem part531 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 1 0 0 0 1 2 1 part18 part101)
private theorem part532 : Route 2 4 4 1 0 3 3 :=
  (Route.split 2 4 2 2 1 0 0 0 1 2 3 (Route.bc part531) (Route.bc part219))
private theorem part533 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part211)))
private theorem part534 : Route 4 4 4 0 1 5 10 :=
  (Route.split 4 4 2 2 0 0 0 1 3 2 10 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part533)))
private theorem part535 : Route 4 4 6 1 8 13 0 :=
  (Route.split 4 4 2 4 1 0 3 5 3 10 0 (Route.bc (Route.ab part532)) (Route.bc (Route.ab part534)))
private theorem part536 : Route 4 6 6 1 13 0 13 :=
  (Route.split 4 6 2 4 0 1 5 8 0 0 13 (Route.bc (Route.ab part529)) (Route.bc part535))
private theorem part537 : Route 4 6 10 1 23 0 13 :=
  (Route.split 4 6 4 6 0 1 10 13 0 0 13 (Route.bc part530) part536)
private theorem part538 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part25)) (Route.bc part252))
private theorem part539 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part145)) part538)
private theorem part540 : Route 2 5 6 2 14 2 0 :=
  (Route.split 2 5 3 3 1 1 7 7 1 1 0 (Route.bc part539) (Route.bc part539))
private theorem part541 : Route 5 6 6 2 12 1 14 :=
  (Route.split 5 6 2 4 2 0 2 10 0 1 14 (Route.bc (Route.ab part540)) (Route.bc (Route.ab part488)))
private theorem part542 : Route 5 6 10 2 22 2 14 :=
  (Route.split 5 6 4 6 0 2 10 12 1 1 14 (Route.bc (Route.ab part488)) part541)
private theorem part543 : Route 6 9 10 3 2 21 27 :=
  (Route.bc (Route.split 6 10 4 5 1 2 0 2 13 14 21 (Route.bc (Route.ab part537)) (Route.bc (Route.ab part542))))
private theorem part544 : Route 2 6 6 1 18 1 3 :=
  (Route.bc (Route.split 2 6 3 3 1 0 9 9 1 2 1 (Route.bc part397) (Route.bc part273)))
private theorem part545 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part29) (Route.bc (Route.ab part18)))
private theorem part546 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part29) (Route.ab part545))
private theorem part547 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab part485)) (Route.bc part546)))
private theorem part548 : Route 2 6 6 1 18 0 4 :=
  (Route.split 2 6 2 4 0 1 7 11 0 0 4 (Route.bc (Route.ab part485)) (Route.bc part547))
private theorem part549 : Route 4 6 6 2 17 1 7 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 1 0 3 4 17 (Route.bc (Route.ab part544)) (Route.bc (Route.ab part548)))))
private theorem part550 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part271)) (Route.bc part274))
private theorem part551 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 3 3 0 0 1 0 5 6 3 (Route.bc part69) (Route.bc part11))
private theorem part552 : Route 3 6 6 0 2 6 11 :=
  (Route.split 3 6 3 3 0 0 1 1 3 3 11 (Route.bc part551) (Route.bc part551))
private theorem part553 : Route 6 6 6 0 2 15 19 :=
  (Route.ab (Route.bc (Route.split 6 6 3 3 0 0 9 6 8 11 2 (Route.bc (Route.ab (Route.bc part550))) (Route.bc (Route.ab part552)))))
private theorem part554 : Route 6 6 10 2 3 22 17 :=
  (Route.split 6 6 4 6 2 0 1 2 7 15 17 (Route.bc (Route.ab part549)) part553)
private theorem part555 : Route 6 10 10 3 3 21 30 :=
  (Route.bc (Route.split 6 10 4 6 1 2 0 3 13 17 21 (Route.bc (Route.ab part537)) (Route.bc part554)))
private theorem part556 : Route 6 10 19 6 5 57 18 :=
  (Route.split 6 10 9 10 3 3 2 3 27 30 18 (Route.bc part543) (Route.bc part555))
private theorem part557 : Route 10 11 19 11 95 0 38 :=
  (Route.bc (Route.split 10 19 5 6 5 6 38 57 20 18 0 (Route.bc (Route.ab part528)) (Route.bc (Route.ab part556))))
private theorem part558 : Route 11 19 20 22 0 76 84 :=
  (Route.split 11 19 10 10 11 11 0 0 38 38 84 (Route.bc (Route.ab part557)) (Route.bc (Route.ab part557)))
private theorem part559 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part220) (Route.bc part220)))
private theorem part560 : Route 3 4 9 1 1 16 3 :=
  (Route.split 3 4 4 5 0 1 0 1 8 8 3 (Route.bc part424) part148)
private theorem part561 : Route 4 5 9 1 24 1 7 :=
  (Route.bc (Route.split 4 9 2 3 0 1 8 16 4 3 1 (Route.bc (Route.ab part559)) (Route.bc (Route.ab part560))))
private theorem part562 : Route 5 5 9 0 2 25 10 :=
  (Route.split 5 5 4 5 0 0 1 1 11 14 10 (Route.bc (Route.ab part239)) (Route.bc part377))
private theorem part563 : Route 5 9 9 1 3 17 24 :=
  (Route.split 5 9 4 5 1 0 1 2 7 10 24 (Route.bc (Route.ab part561)) (Route.bc part562))
private theorem part564 : Route 4 6 9 2 23 0 10 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 0 0 5 5 23 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part224)))))
private theorem part565 : Route 5 6 9 1 24 1 14 :=
  (Route.split 5 6 4 5 0 1 12 12 0 1 14 (Route.bc (Route.ab part267)) (Route.bc part386))
private theorem part566 : Route 6 9 9 3 1 22 24 :=
  (Route.bc (Route.split 6 9 4 5 2 1 0 1 10 14 22 (Route.bc (Route.ab part564)) (Route.bc (Route.ab part565))))
private theorem part567 : Route 9 9 11 4 41 46 0 :=
  (Route.split 9 9 5 6 1 3 17 24 24 22 0 (Route.bc (Route.ab part563)) (Route.bc (Route.ab (Route.bc part566))))
private theorem part568 : Route 9 10 11 4 52 41 0 :=
  (Route.bc (Route.split 9 11 5 5 2 2 26 26 0 0 41 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part235))))
private theorem part569 : Route 9 11 19 8 98 0 37 :=
  (Route.split 9 11 9 10 4 4 46 52 0 0 37 (Route.bc (Route.ab part567)) (Route.bc part568))
private theorem part570 : Route 11 19 19 19 0 75 87 :=
  (Route.split 11 19 9 10 8 11 0 0 37 38 87 (Route.bc (Route.ab part569)) (Route.bc (Route.ab part557)))
private theorem part571 : Route 11 19 29 30 0 113 76 :=
  (Route.split 11 19 10 19 11 19 0 0 38 75 76 (Route.bc (Route.ab part557)) part570)
private theorem part572 : Route 11 19 49 52 0 189 54 :=
  (Route.split 11 19 20 29 22 30 0 0 76 113 54 part558 part571)
private theorem part573 : Route 6 11 22 6 117 0 24 :=
  (Route.ab (Route.bc (Route.split 11 22 3 3 3 3 0 0 12 12 117 (Route.bc (Route.ab part436)) (Route.bc (Route.ab part436)))))
private theorem part574 : Route 11 12 22 12 0 111 48 :=
  (Route.bc (Route.split 11 22 6 6 6 6 0 0 24 24 111 (Route.bc (Route.ab part573)) (Route.bc (Route.ab part573))))
private theorem part575 : Route 11 22 25 30 0 93 93 :=
  (Route.split 11 22 12 13 12 18 0 0 48 45 93 (Route.bc part574) (Route.bc part431))
private theorem part576 : Route 11 22 49 59 0 182 64 :=
  (Route.split 11 22 24 25 29 30 0 0 89 93 64 part412 part575)
private theorem part577 : Route 11 41 49 111 0 130 118 :=
  (Route.bc (Route.split 11 49 19 22 52 59 0 0 54 64 130 (Route.bc part572) (Route.bc part576)))
private theorem part578 : Route 11 12 20 13 0 99 46 :=
  (Route.split 11 12 9 11 5 8 0 0 46 53 46 (Route.bc (Route.ab part67)) (Route.bc part348))
private theorem part579 : Route 11 13 20 16 0 96 47 :=
  (Route.split 11 13 10 10 8 8 0 0 48 48 47 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part237)))
private theorem part580 : Route 11 20 25 29 0 93 83 :=
  (Route.split 11 20 12 13 13 16 0 0 46 47 83 (Route.bc part578) (Route.bc part579))
private theorem part581 : Route 5 6 11 2 28 25 0 :=
  (Route.bc (Route.split 5 11 3 3 1 1 14 14 0 0 25 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part200))))
private theorem part582 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part520))))
private theorem part583 : Route 3 3 5 0 3 7 3 :=
  (Route.split 3 3 2 3 0 0 1 2 3 4 3 (Route.bc (Route.ab part68)) (Route.bc part582))
private theorem part584 : Route 2 3 3 2 3 0 0 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 1 0 0 0 0 3 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part79)))))
private theorem part585 : Route 3 3 3 3 0 0 2 :=
  (Route.split 3 3 1 2 1 2 0 0 0 0 2 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part584)))
private theorem part586 : Route 3 3 5 3 0 6 0 :=
  (Route.split 3 3 2 3 0 3 0 0 4 2 0 (Route.bc (Route.ab part196)) (Route.bc part585))
private theorem part587 : Route 3 5 6 3 13 3 0 :=
  (Route.split 3 5 3 3 0 3 7 6 3 0 0 (Route.bc (Route.ab part583)) (Route.bc (Route.ab part586)))
private theorem part588 : Route 5 6 7 3 13 1 13 :=
  (Route.split 5 6 3 4 3 0 3 10 0 1 13 (Route.bc (Route.ab part587)) (Route.bc (Route.ab part488)))
private theorem part589 : Route 5 7 11 4 28 23 0 :=
  (Route.split 5 7 5 6 1 3 15 13 10 13 0 (Route.bc (Route.ab part473)) (Route.bc part588))
private theorem part590 : Route 5 11 13 6 56 0 21 :=
  (Route.split 5 11 6 7 2 4 28 28 0 0 21 (Route.bc part581) (Route.bc part589))
private theorem part591 : Route 10 11 13 12 50 0 42 :=
  (Route.ab (Route.bc (Route.split 11 13 5 5 6 6 0 0 21 21 50 (Route.bc (Route.ab part590)) (Route.bc (Route.ab part590)))))
private theorem part592 : Route 6 11 11 2 61 0 28 :=
  (Route.ab (Route.bc (Route.split 11 11 3 3 1 1 0 0 14 14 61 (Route.bc (Route.ab part435)) (Route.bc (Route.ab part435)))))
private theorem part593 : Route 2 3 5 1 8 2 0 :=
  (Route.split 2 3 2 3 1 0 2 6 1 1 0 (Route.bc (Route.ab part19)) part21)
private theorem part594 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab part593)) (Route.bc (Route.ab part250))))
private theorem part595 : Route 3 5 7 1 12 0 8 :=
  (Route.split 3 5 3 4 0 1 6 6 0 0 8 (Route.bc part12) (Route.bc part594))
private theorem part596 : Route 3 3 7 0 1 6 6 :=
  (Route.split 3 3 3 4 0 0 1 0 2 4 6 part22 part312)
private theorem part597 : Route 3 3 4 0 0 8 3 :=
  (Route.split 3 3 2 2 0 0 0 0 4 4 3 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part196)))
private theorem part598 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 1 0 5 8 3 (Route.bc part69) part597)
private theorem part599 : Route 3 6 7 0 19 1 9 :=
  (Route.bc (Route.split 3 7 3 3 0 0 6 13 6 3 1 (Route.bc (Route.ab part596)) (Route.bc (Route.ab part598))))
private theorem part600 : Route 3 7 11 1 31 17 0 :=
  (Route.split 3 7 5 6 1 0 12 19 8 9 0 (Route.bc part595) (Route.bc part599))
private theorem part601 : Route 6 7 11 2 30 34 0 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 1 1 17 17 0 0 30 (Route.bc (Route.ab part600)) (Route.bc (Route.ab part600)))))
private theorem part602 : Route 7 11 11 6 57 0 26 :=
  (Route.split 7 11 5 6 4 2 23 34 0 0 26 (Route.bc (Route.ab part589)) (Route.bc (Route.ab part601)))
private theorem part603 : Route 11 11 13 8 0 54 55 :=
  (Route.split 11 11 6 7 2 6 0 0 28 26 55 (Route.bc (Route.ab part592)) (Route.bc (Route.ab part602)))
private theorem part604 : Route 11 13 21 20 0 97 42 :=
  (Route.split 11 13 10 11 12 8 0 0 42 55 42 (Route.bc (Route.ab part591)) (Route.bc part603))
private theorem part605 : Route 11 21 25 32 0 90 85 :=
  (Route.split 11 21 12 13 12 20 0 0 48 42 85 (Route.bc part208) (Route.bc part604))
private theorem part606 : Route 11 25 41 61 0 168 61 :=
  (Route.split 11 25 20 21 29 32 0 0 83 85 61 (Route.bc part580) (Route.bc part605))
private theorem part607 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part219))))
private theorem part608 : Route 4 4 5 0 1 9 8 :=
  (Route.split 4 4 2 3 0 0 0 1 4 5 8 (Route.bc (Route.ab part607)) (Route.bc (Route.ab part46)))
private theorem part609 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part31 part31)
private theorem part610 : Route 2 4 6 0 12 0 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 2 2 0 (Route.bc (Route.ab part609)) (Route.bc (Route.ab part609))))
private theorem part611 : Route 4 5 6 1 1 11 8 :=
  (Route.bc (Route.split 4 6 2 3 0 1 0 1 4 4 11 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part95))))
private theorem part612 : Route 4 5 10 1 2 19 8 :=
  (Route.split 4 5 4 6 0 1 1 1 8 11 8 (Route.bc part608) part611)
private theorem part613 : Route 3 4 5 0 1 7 6 :=
  (Route.split 3 4 2 3 0 0 0 1 3 4 6 (Route.bc (Route.ab part119)) (Route.bc part164))
private theorem part614 : Route 3 5 6 1 1 8 6 :=
  (Route.bc (Route.split 3 6 2 3 0 1 0 1 3 3 8 (Route.bc (Route.ab part271)) (Route.bc part296)))
private theorem part615 : Route 3 5 10 1 2 14 6 :=
  (Route.split 3 5 4 6 0 1 1 1 6 8 6 (Route.bc part613) part614)
private theorem part616 : Route 5 7 10 2 33 1 14 :=
  (Route.bc (Route.split 5 10 3 4 1 1 14 19 6 8 1 (Route.bc (Route.ab part615)) (Route.bc (Route.ab part612))))
private theorem part617 : Route 5 10 11 3 52 22 0 :=
  (Route.split 5 10 4 7 1 2 19 33 8 14 0 (Route.bc (Route.ab part612)) (Route.bc part616))
private theorem part618 : Route 2 5 7 0 15 1 5 :=
  (Route.bc (Route.split 2 7 2 3 0 0 6 9 2 3 1 (Route.bc (Route.ab part122)) (Route.bc part120)))
private theorem part619 : Route 2 6 7 1 18 0 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 9 9 3 2 0 (Route.bc part120) (Route.bc part465)))
private theorem part620 : Route 2 7 11 1 33 10 0 :=
  (Route.split 2 7 5 6 0 1 15 18 5 5 0 (Route.bc part618) (Route.bc part619))
private theorem part621 : Route 4 7 11 2 32 20 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 1 1 10 10 0 0 32 (Route.bc (Route.ab part620)) (Route.bc (Route.ab part620)))))
private theorem part622 : Route 6 7 11 3 31 30 0 :=
  (Route.bc (Route.split 6 11 3 4 1 2 14 17 0 0 30 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part315))))
private theorem part623 : Route 7 10 11 5 50 29 0 :=
  (Route.bc (Route.split 7 11 4 6 2 3 20 30 0 0 29 (Route.bc (Route.ab part621)) (Route.bc (Route.ab part622))))
private theorem part624 : Route 10 11 12 8 51 0 47 :=
  (Route.split 10 11 5 7 3 5 22 29 0 0 47 (Route.bc (Route.ab part617)) (Route.bc (Route.ab part623)))
private theorem part625 : Route 11 12 19 13 0 93 46 :=
  (Route.split 11 12 9 10 5 8 0 0 46 47 46 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part624)))
private theorem part626 : Route 4 5 5 0 10 0 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 0 6 6 10 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part238)))))
private theorem part627 : Route 2 5 5 0 3 4 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 1 2 2 3 4 (Route.bc part102) (Route.bc part359)))
private theorem part628 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part79)) part147)
private theorem part629 : Route 3 5 5 2 1 3 7 :=
  (Route.bc (Route.split 3 5 2 3 0 2 0 1 4 3 3 (Route.bc (Route.ab part395)) (Route.bc part628)))
private theorem part630 : Route 5 5 5 2 1 8 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 0 2 5 3 4 7 1 (Route.bc (Route.ab (Route.bc part627))) (Route.bc (Route.ab part629)))))
private theorem part631 : Route 5 5 9 2 1 23 8 :=
  (Route.split 5 5 4 5 0 2 0 1 12 11 8 (Route.bc (Route.ab part626)) (Route.bc part630))
private theorem part632 : Route 5 9 9 3 2 15 22 :=
  (Route.split 5 9 4 5 1 2 1 1 7 8 22 (Route.bc (Route.ab part561)) (Route.bc part631))
private theorem part633 : Route 5 9 13 4 3 22 21 :=
  (Route.split 5 9 4 9 1 3 1 2 7 15 21 (Route.bc (Route.ab part561)) part632)
private theorem part634 : Route 3 3 9 0 1 8 6 :=
  (Route.split 3 3 4 5 0 0 0 1 4 4 6 part312 part198)
private theorem part635 : Route 3 3 9 0 1 17 3 :=
  (Route.split 3 3 4 5 0 0 0 1 8 9 3 part597 part197)
private theorem part636 : Route 3 6 9 0 25 1 9 :=
  (Route.bc (Route.split 3 9 3 3 0 0 8 17 6 3 1 (Route.bc (Route.ab part634)) (Route.bc (Route.ab part635))))
private theorem part637 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part181)))
private theorem part638 : Route 2 3 5 0 9 1 2 :=
  (Route.split 2 3 2 3 0 0 4 5 0 1 2 (Route.bc (Route.ab part145)) part637)
private theorem part639 : Route 3 5 5 0 2 5 9 :=
  (Route.split 3 5 2 3 0 0 1 1 2 3 9 (Route.bc (Route.ab part638)) (Route.bc part197))
private theorem part640 : Route 3 5 9 1 3 8 8 :=
  (Route.split 3 5 4 5 1 0 1 2 3 5 8 (Route.bc part148) part639)
private theorem part641 : Route 2 3 9 1 15 1 1 :=
  (Route.split 2 3 4 5 0 1 8 7 0 1 1 part423 part539)
private theorem part642 : Route 3 3 9 0 2 16 3 :=
  (Route.split 3 3 4 5 0 0 1 1 7 9 3 part444 part197)
private theorem part643 : Route 3 5 9 1 3 15 4 :=
  (Route.bc (Route.split 3 9 2 3 1 0 1 2 1 3 15 (Route.bc (Route.ab part641)) (Route.bc part642)))
private theorem part644 : Route 5 6 9 2 23 2 12 :=
  (Route.bc (Route.split 5 9 3 3 1 1 8 15 8 4 2 (Route.bc (Route.ab part640)) (Route.bc (Route.ab part643))))
private theorem part645 : Route 6 8 9 2 3 23 21 :=
  (Route.bc (Route.split 6 9 3 5 0 2 1 2 9 12 23 (Route.bc (Route.ab part636)) (Route.bc (Route.ab part644))))
private theorem part646 : Route 6 9 13 3 4 35 22 :=
  (Route.split 6 9 5 8 1 2 1 3 14 21 22 (Route.bc (Route.ab part565)) (Route.bc part645))
private theorem part647 : Route 9 11 13 7 57 0 43 :=
  (Route.bc (Route.split 9 13 5 6 4 3 22 35 21 22 0 (Route.bc (Route.ab part633)) (Route.bc (Route.ab part646))))
private theorem part648 : Route 11 13 19 14 0 92 50 :=
  (Route.split 11 13 9 10 7 7 0 0 43 49 50 (Route.bc (Route.ab part647)) (Route.bc (Route.ab part405)))
private theorem part649 : Route 11 19 25 27 0 96 79 :=
  (Route.split 11 19 12 13 13 14 0 0 46 50 79 (Route.bc part625) (Route.bc part648))
private theorem part650 : Route 11 25 41 57 0 172 66 :=
  (Route.split 11 25 19 22 27 30 0 0 79 93 66 (Route.bc part649) (Route.bc part575))
private theorem part651 : Route 11 41 50 118 0 127 111 :=
  (Route.split 11 41 25 25 61 57 0 0 61 66 111 (Route.bc part606) (Route.bc part650))
private theorem part652 : Route 11 41 99 229 0 257 0 :=
  (Route.split 11 41 49 50 111 118 0 0 130 127 0 part577 part651)
private theorem part653 : Route 6 6 11 2 28 31 0 :=
  (Route.bc (Route.split 6 11 3 3 1 1 14 14 0 0 31 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part204))))
private theorem part654 : Route 6 9 11 3 42 30 0 :=
  (Route.bc (Route.split 6 11 3 6 1 2 14 28 0 0 30 (Route.bc (Route.ab part204)) (Route.bc part653)))
private theorem part655 : Route 9 11 11 5 56 0 40 :=
  (Route.split 9 11 5 6 2 3 26 30 0 0 40 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part654)))
private theorem part656 : Route 11 11 14 9 0 60 52 :=
  (Route.split 11 11 5 9 4 5 0 0 20 40 52 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part655)))
private theorem part657 : Route 11 11 24 17 0 100 44 :=
  (Route.split 11 11 10 14 8 9 0 0 40 60 44 (Route.bc (Route.ab part500)) part656)
private theorem part658 : Route 11 21 24 31 0 86 86 :=
  (Route.bc (Route.split 11 24 10 11 14 17 0 0 42 44 86 (Route.bc (Route.ab part373)) (Route.bc part657)))
private theorem part659 : Route 9 11 12 6 52 0 45 :=
  (Route.split 9 11 6 6 3 3 26 26 0 0 45 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))
private theorem part660 : Route 9 11 24 11 106 0 40 :=
  (Route.split 9 11 12 12 5 6 54 52 0 0 40 part67 part659)
private theorem part661 : Route 11 14 24 18 0 99 61 :=
  (Route.bc (Route.split 11 24 5 9 7 11 0 0 21 40 99 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part660))))
private theorem part662 : Route 11 24 25 35 0 105 82 :=
  (Route.split 11 24 11 14 17 18 0 0 44 61 82 (Route.bc part657) (Route.bc part661))
private theorem part663 : Route 11 24 46 66 0 191 51 :=
  (Route.split 11 24 21 25 31 35 0 0 86 105 51 (Route.bc part658) part662)
private theorem part664 : Route 2 9 11 0 45 12 0 :=
  (Route.ab (Route.bc (Route.split 9 11 1 1 0 0 6 6 0 0 45 (Route.bc (Route.ab part233)) (Route.bc (Route.ab part233)))))
private theorem part665 : Route 5 9 11 1 44 28 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 0 1 12 16 0 0 44 (Route.bc (Route.ab part664)) (Route.bc (Route.ab part234)))))
private theorem part666 : Route 3 4 5 0 8 9 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 4 0 0 9 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part250))))
private theorem part667 : Route 3 5 5 0 10 0 9 :=
  (Route.split 3 5 2 3 0 0 4 6 0 0 9 (Route.bc (Route.ab part250)) (Route.bc part12))
private theorem part668 : Route 3 5 9 0 18 0 9 :=
  (Route.split 3 5 4 5 0 0 8 10 0 0 9 (Route.bc part666) part667)
private theorem part669 : Route 3 6 9 0 27 0 9 :=
  (Route.split 3 6 4 5 0 0 12 15 0 0 9 (Route.bc part188) (Route.bc part63))
private theorem part670 : Route 3 9 11 0 45 18 0 :=
  (Route.split 3 9 5 6 0 0 18 27 9 9 0 (Route.bc part668) (Route.bc part669))
private theorem part671 : Route 6 9 11 1 44 34 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 1 0 16 18 0 0 44 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part670)))))
private theorem part672 : Route 9 11 11 2 62 0 43 :=
  (Route.split 9 11 5 6 1 1 28 34 0 0 43 (Route.bc (Route.ab part665)) (Route.bc (Route.ab part671)))
private theorem part673 : Route 3 5 8 1 14 0 8 :=
  (Route.split 3 5 4 4 1 0 6 8 0 0 8 (Route.bc part594) (Route.bc part666))
private theorem part674 : Route 4 4 5 0 8 12 0 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 4 0 0 12 (Route.bc (Route.ab part248)) (Route.bc (Route.ab part248))))
private theorem part675 : Route 4 5 8 0 24 0 8 :=
  (Route.split 4 5 4 4 0 0 12 12 0 0 8 (Route.bc (Route.ab part674)) (Route.bc (Route.ab part674)))
private theorem part676 : Route 4 5 8 1 23 1 6 :=
  (Route.split 4 5 3 5 1 0 8 15 0 1 6 (Route.bc (Route.ab part594)) part310)
private theorem part677 : Route 5 8 8 1 1 14 23 :=
  (Route.split 5 8 4 4 0 1 0 1 8 6 23 (Route.bc (Route.ab part675)) (Route.bc (Route.ab part676)))
private theorem part678 : Route 5 8 11 2 1 31 13 :=
  (Route.split 5 8 3 8 1 1 0 1 8 23 13 (Route.bc (Route.ab part673)) (Route.bc part677))
private theorem part679 : Route 3 3 11 0 1 10 6 :=
  (Route.split 3 3 5 6 0 0 0 1 5 5 6 part107 part74)
private theorem part680 : Route 3 3 11 0 1 21 3 :=
  (Route.split 3 3 5 6 0 0 0 1 10 11 3 part389 part551)
private theorem part681 : Route 3 6 11 0 31 1 9 :=
  (Route.bc (Route.split 3 11 3 3 0 0 10 21 6 3 1 (Route.bc (Route.ab part679)) (Route.bc (Route.ab part680))))
private theorem part682 : Route 5 6 7 1 18 1 14 :=
  (Route.split 5 6 3 4 0 1 9 9 0 1 14 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part269)))
private theorem part683 : Route 5 6 11 1 30 1 14 :=
  (Route.split 5 6 4 7 0 1 12 18 0 1 14 (Route.bc (Route.ab part267)) part682)
private theorem part684 : Route 6 8 11 1 2 30 23 :=
  (Route.bc (Route.split 6 11 3 5 0 1 1 1 9 14 30 (Route.bc (Route.ab part681)) (Route.bc (Route.ab part683))))
private theorem part685 : Route 8 11 11 3 61 0 36 :=
  (Route.bc (Route.split 8 11 5 6 2 1 31 30 13 23 0 (Route.bc (Route.ab part678)) (Route.bc (Route.ab part684))))
private theorem part686 : Route 11 11 16 6 0 72 58 :=
  (Route.split 11 11 8 8 3 3 0 0 36 36 58 (Route.bc (Route.ab part685)) (Route.bc (Route.ab part685)))
private theorem part687 : Route 11 11 25 8 0 115 56 :=
  (Route.split 11 11 9 16 2 6 0 0 43 72 56 (Route.bc (Route.ab part672)) part686)
private theorem part688 : Route 2 3 6 0 12 4 0 :=
  (Route.split 2 3 3 3 0 0 6 6 2 2 0 (Route.bc part10) (Route.bc part10))
private theorem part689 : Route 2 2 6 0 4 8 0 :=
  (Route.split 2 2 3 3 0 0 2 2 4 4 0 part145 part145)
private theorem part690 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part29) part36)
private theorem part691 : Route 2 4 6 0 13 4 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 8 5 0 1 4 (Route.bc (Route.ab part689)) (Route.bc (Route.ab part690))))
private theorem part692 : Route 2 6 7 0 25 1 4 :=
  (Route.split 2 6 3 4 0 0 12 13 0 1 4 (Route.bc part688) (Route.bc part691))
private theorem part693 : Route 2 7 11 1 40 8 0 :=
  (Route.split 2 7 5 6 1 0 15 25 4 4 0 (Route.bc part466) (Route.bc part692))
private theorem part694 : Route 4 9 11 1 44 22 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 0 1 12 10 0 0 44 (Route.bc (Route.ab part664)) (Route.bc (Route.ab part225)))))
private theorem part695 : Route 7 9 11 1 44 40 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 4 0 1 18 22 0 0 44 (Route.bc (Route.ab part670)) (Route.bc (Route.ab part694)))))
private theorem part696 : Route 7 11 11 2 52 0 39 :=
  (Route.split 7 11 2 9 1 1 8 44 0 0 39 (Route.bc (Route.ab part693)) (Route.bc part695))
private theorem part697 : Route 11 11 12 5 0 64 49 :=
  (Route.split 11 11 5 7 3 2 0 0 25 39 49 (Route.bc (Route.ab part371)) (Route.bc (Route.ab part696)))
private theorem part698 : Route 3 6 11 0 36 15 0 :=
  (Route.bc (Route.split 3 11 3 3 0 0 18 18 0 0 15 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part202))))
private theorem part699 : Route 3 11 12 1 68 0 14 :=
  (Route.split 3 11 6 6 1 0 32 36 0 0 14 (Route.bc part204) (Route.bc part698))
private theorem part700 : Route 6 11 12 2 67 0 28 :=
  (Route.ab (Route.bc (Route.split 11 12 3 3 1 1 0 0 14 14 67 (Route.bc (Route.ab part699)) (Route.bc (Route.ab part699)))))
private theorem part701 : Route 2 2 12 0 1 11 2 :=
  (Route.split 2 2 6 6 0 0 1 0 5 6 2 part32 part609)
private theorem part702 : Route 2 4 12 0 2 11 4 :=
  (Route.bc (Route.split 2 12 2 2 0 0 1 1 2 2 11 (Route.bc part701) (Route.bc part701)))
private theorem part703 : Route 3 4 6 0 0 12 4 :=
  (Route.split 3 4 3 3 0 0 0 0 6 6 4 (Route.bc part312) (Route.bc part312))
private theorem part704 : Route 3 4 12 1 1 22 3 :=
  (Route.split 3 4 6 6 1 0 1 0 10 12 3 part313 part703)
private theorem part705 : Route 4 5 12 1 33 1 7 :=
  (Route.bc (Route.split 4 12 2 3 0 1 11 22 4 3 1 (Route.bc (Route.ab part702)) (Route.bc (Route.ab part704))))
private theorem part706 : Route 5 8 12 2 2 32 14 :=
  (Route.bc (Route.split 5 12 4 4 1 1 1 1 7 7 32 (Route.bc (Route.ab part705)) (Route.bc (Route.ab part705))))
private theorem part707 : Route 3 4 6 0 0 9 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 0 3 3 9 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part271))))
private theorem part708 : Route 4 6 6 0 18 0 12 :=
  (Route.bc (Route.split 4 6 3 3 0 0 9 9 6 6 0 (Route.bc (Route.ab part707)) (Route.bc (Route.ab part707))))
private theorem part709 : Route 4 6 12 1 34 0 11 :=
  (Route.split 4 6 6 6 0 1 18 16 0 0 11 part708 part189)
private theorem part710 : Route 2 6 6 0 18 0 6 :=
  (Route.split 2 6 3 3 0 0 9 9 0 0 6 (Route.bc part61) (Route.bc part61))
private theorem part711 : Route 4 6 6 0 18 1 11 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 0 1 6 5 18 (Route.bc (Route.ab part710)) (Route.bc (Route.ab part39)))))
private theorem part712 : Route 4 6 12 1 34 2 10 :=
  (Route.split 4 6 6 6 0 1 18 16 1 1 10 part711 part277)
private theorem part713 : Route 6 8 12 2 2 33 21 :=
  (Route.bc (Route.split 6 12 4 4 1 1 0 2 11 10 33 (Route.bc (Route.ab part709)) (Route.bc (Route.ab part712))))
private theorem part714 : Route 8 11 12 4 65 0 35 :=
  (Route.bc (Route.split 8 12 5 6 2 2 32 33 14 21 0 (Route.bc (Route.ab part706)) (Route.bc (Route.ab part713))))
private theorem part715 : Route 11 12 14 6 0 63 63 :=
  (Route.split 11 12 6 8 2 4 0 0 28 35 63 (Route.bc (Route.ab part700)) (Route.bc (Route.ab part714)))
private theorem part716 : Route 11 12 25 11 0 112 58 :=
  (Route.split 11 12 11 14 5 6 0 0 49 63 58 (Route.bc part697) part715)
private theorem part717 : Route 11 23 25 19 0 104 114 :=
  (Route.bc (Route.split 11 25 11 12 8 11 0 0 56 58 104 (Route.bc part687) (Route.bc part716)))
private theorem part718 : Route 5 9 11 3 42 24 0 :=
  (Route.bc (Route.split 5 11 3 6 1 2 14 28 0 0 24 (Route.bc (Route.ab part200)) (Route.bc part581)))
private theorem part719 : Route 3 9 11 2 43 14 0 :=
  (Route.bc (Route.split 3 11 3 6 1 1 13 30 0 0 14 (Route.bc part72) (Route.bc part89)))
private theorem part720 : Route 6 9 11 4 41 28 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 2 2 14 14 0 0 41 (Route.bc (Route.ab part719)) (Route.bc (Route.ab part719)))))
private theorem part721 : Route 9 11 11 7 52 0 38 :=
  (Route.split 9 11 5 6 3 4 24 28 0 0 38 (Route.bc (Route.ab part718)) (Route.bc (Route.ab part720)))
private theorem part722 : Route 9 11 12 7 58 0 38 :=
  (Route.split 9 11 6 6 4 3 28 30 0 0 38 (Route.bc (Route.ab part720)) (Route.bc (Route.ab part654)))
private theorem part723 : Route 9 11 23 14 110 0 31 :=
  (Route.split 9 11 11 12 7 7 52 58 0 0 31 part721 part722)
private theorem part724 : Route 2 4 10 0 4 8 4 :=
  (Route.split 2 4 5 5 0 0 2 2 4 4 4 part144 part144)
private theorem part725 : Route 3 4 10 1 3 14 4 :=
  (Route.split 3 4 4 6 1 0 1 2 5 9 4 (Route.bc part275) part274)
private theorem part726 : Route 4 5 10 1 22 3 8 :=
  (Route.bc (Route.split 4 10 2 3 0 1 8 14 4 4 3 (Route.bc (Route.ab part724)) (Route.bc (Route.ab part725))))
private theorem part727 : Route 5 8 10 2 4 21 17 :=
  (Route.bc (Route.split 5 10 4 4 1 1 3 1 8 9 21 (Route.bc (Route.ab part726)) (Route.bc (Route.ab part513))))
private theorem part728 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part219 part121)
private theorem part729 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part121 part531)
private theorem part730 : Route 2 4 8 1 2 6 3 :=
  (Route.bc (Route.split 2 8 2 2 0 1 1 1 2 1 6 (Route.bc part728) (Route.bc part729)))
private theorem part731 : Route 2 6 8 1 3 6 5 :=
  (Route.bc (Route.split 2 8 2 4 0 1 1 2 2 3 6 (Route.bc part728) (Route.bc part730)))
private theorem part732 : Route 3 6 8 2 2 10 6 :=
  (Route.split 3 6 4 4 1 1 1 1 5 5 6 (Route.bc part276) (Route.bc part276))
private theorem part733 : Route 5 6 8 3 1 16 11 :=
  (Route.ab (Route.bc (Route.split 6 8 2 3 1 2 6 10 5 6 1 (Route.bc (Route.ab part731)) (Route.bc (Route.ab part732)))))
private theorem part734 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part30 part121)
private theorem part735 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part10 part272)
private theorem part736 : Route 2 5 7 0 16 2 4 :=
  (Route.bc (Route.split 2 7 2 3 0 0 5 11 2 2 2 (Route.bc (Route.ab part734)) (Route.bc part735)))
private theorem part737 : Route 4 5 7 1 15 2 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 1 2 0 4 4 15 (Route.bc (Route.ab part736)) (Route.bc (Route.ab part466)))))
private theorem part738 : Route 5 7 8 3 2 16 13 :=
  (Route.split 5 7 4 4 1 2 2 0 8 8 13 (Route.bc (Route.ab part737)) (Route.bc (Route.ab part467)))
private theorem part739 : Route 5 8 13 6 3 24 13 :=
  (Route.split 5 8 6 7 3 3 1 2 11 13 13 (Route.bc part733) (Route.bc part738))
private theorem part740 : Route 5 8 23 8 7 45 11 :=
  (Route.split 5 8 10 13 2 6 4 3 21 24 11 part727 part739)
private theorem part741 : Route 5 6 8 2 18 2 13 :=
  (Route.split 5 6 4 4 1 1 9 9 1 1 13 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part269)))
private theorem part742 : Route 6 6 8 1 2 19 18 :=
  (Route.split 6 6 2 6 1 0 0 2 4 15 18 (Route.bc (Route.ab part548)) part553)
private theorem part743 : Route 6 8 11 3 4 31 17 :=
  (Route.split 6 8 5 6 2 1 2 2 13 18 17 (Route.bc (Route.ab part741)) (Route.bc part742))
private theorem part744 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 1 0 3 3 0 1 2 part151 part68)
private theorem part745 : Route 2 3 12 1 15 1 2 :=
  (Route.split 2 3 6 6 0 1 9 6 0 1 2 part271 part744)
private theorem part746 : Route 2 3 6 0 12 0 2 :=
  (Route.split 2 3 3 3 0 0 6 6 0 0 2 part10 part10)
private theorem part747 : Route 2 3 12 0 21 2 2 :=
  (Route.split 2 3 6 6 0 0 9 12 2 0 2 part273 part746)
private theorem part748 : Route 2 6 12 1 36 1 4 :=
  (Route.bc (Route.split 2 12 3 3 1 0 15 21 2 2 1 (Route.bc part745) (Route.bc part747)))
private theorem part749 : Route 4 6 12 2 35 2 8 :=
  (Route.ab (Route.bc (Route.split 6 12 2 2 1 1 1 1 4 4 35 (Route.bc (Route.ab part748)) (Route.bc (Route.ab part748)))))
private theorem part750 : Route 6 8 12 4 4 33 16 :=
  (Route.bc (Route.split 6 12 4 4 2 2 2 2 8 8 33 (Route.bc (Route.ab part749)) (Route.bc (Route.ab part749))))
private theorem part751 : Route 6 8 23 7 8 64 13 :=
  (Route.split 6 8 11 12 3 4 4 4 31 33 13 part743 part750)
private theorem part752 : Route 8 11 23 15 109 0 24 :=
  (Route.bc (Route.split 8 23 5 6 8 7 45 64 11 13 0 (Route.bc (Route.ab part740)) (Route.bc (Route.ab part751))))
private theorem part753 : Route 11 16 23 30 0 94 48 :=
  (Route.bc (Route.split 11 23 8 8 15 15 0 0 24 24 94 (Route.bc (Route.ab part752)) (Route.bc (Route.ab part752))))
private theorem part754 : Route 11 23 25 44 0 79 80 :=
  (Route.split 11 23 9 16 14 30 0 0 31 48 80 (Route.bc (Route.ab part723)) (Route.bc part753))
private theorem part755 : Route 11 25 46 63 0 194 60 :=
  (Route.split 11 25 23 23 19 44 0 0 114 80 60 (Route.bc part717) (Route.bc part754))
private theorem part756 : Route 11 46 49 129 0 111 128 :=
  (Route.split 11 46 24 25 66 63 0 0 51 60 128 (Route.bc part663) (Route.bc part755))
private theorem part757 : Route 6 11 13 5 59 0 28 :=
  (Route.split 6 11 6 7 2 3 28 31 0 0 28 (Route.bc part653) (Route.bc part622))
private theorem part758 : Route 3 5 5 1 10 0 7 :=
  (Route.split 3 5 2 3 0 1 5 5 0 0 7 (Route.bc (Route.ab part142)) (Route.bc part70))
private theorem part759 : Route 3 5 7 1 15 0 7 :=
  (Route.split 3 5 2 5 0 1 5 10 0 0 7 (Route.bc (Route.ab part142)) part758)
private theorem part760 : Route 3 7 11 1 34 16 0 :=
  (Route.split 3 7 5 6 1 0 15 19 7 9 0 (Route.bc part759) (Route.bc part599))
private theorem part761 : Route 3 11 13 2 62 0 15 :=
  (Route.split 3 11 6 7 1 1 28 34 0 0 15 (Route.bc part41) (Route.bc part760))
private theorem part762 : Route 6 11 13 4 60 0 30 :=
  (Route.ab (Route.bc (Route.split 11 13 3 3 2 2 0 0 15 15 60 (Route.bc (Route.ab part761)) (Route.bc (Route.ab part761)))))
private theorem part763 : Route 11 12 13 9 0 55 58 :=
  (Route.bc (Route.split 11 13 6 6 5 4 0 0 28 30 55 (Route.bc (Route.ab part757)) (Route.bc (Route.ab part762))))
private theorem part764 : Route 11 12 25 17 0 106 50 :=
  (Route.split 11 12 12 13 8 9 0 0 51 55 50 part135 part763)
private theorem part765 : Route 11 24 25 34 0 89 100 :=
  (Route.bc (Route.split 11 25 12 12 17 17 0 0 50 50 89 (Route.bc part764) (Route.bc part764)))
private theorem part766 : Route 11 25 46 64 0 193 59 :=
  (Route.split 11 25 22 24 30 34 0 0 93 100 59 (Route.bc part575) (Route.bc part765))
private theorem part767 : Route 11 46 50 128 0 118 129 :=
  (Route.split 11 46 25 25 64 64 0 0 59 59 129 (Route.bc part766) (Route.bc part766))
private theorem part768 : Route 11 46 99 257 0 229 0 :=
  (Route.split 11 46 49 50 129 128 0 0 111 118 0 part756 part767)
private theorem part769 : Route 11 87 99 486 0 0 0 :=
  (Route.bc (Route.split 11 99 41 46 229 257 0 0 0 0 0 (Route.bc part652) (Route.bc part768)))
theorem route_11_87_99 : Route 11 87 99 486 0 0 0 := part769
private theorem part770 : Route 11 22 50 61 0 185 62 :=
  (Route.split 11 22 25 25 31 30 0 0 92 93 62 part367 part575)
private theorem part771 : Route 11 22 50 62 0 184 61 :=
  (Route.split 11 22 25 25 31 31 0 0 92 92 61 part367 part367)
private theorem part772 : Route 11 44 50 123 0 123 123 :=
  (Route.bc (Route.split 11 50 22 22 61 62 0 0 62 61 123 (Route.bc part770) (Route.bc part771)))
private theorem part773 : Route 11 50 88 246 0 246 0 :=
  (Route.split 11 50 44 44 123 123 0 0 123 123 0 (Route.bc part772) (Route.bc part772))
private theorem part774 : Route 11 88 100 492 0 0 0 :=
  (Route.split 11 88 50 50 246 246 0 0 0 0 0 (Route.bc part773) (Route.bc part773))
theorem route_11_88_100 : Route 11 88 100 492 0 0 0 := part774
private theorem part775 : Route 11 25 44 60 0 186 63 :=
  (Route.split 11 25 22 22 30 30 0 0 93 93 63 (Route.bc part575) (Route.bc part575))
private theorem part776 : Route 11 12 23 16 0 112 43 :=
  (Route.split 11 12 11 12 8 8 0 0 53 59 43 (Route.bc part348) (Route.bc part135))
private theorem part777 : Route 11 12 13 10 0 54 56 :=
  (Route.bc (Route.split 11 13 6 6 5 5 0 0 28 28 54 (Route.bc (Route.ab part757)) (Route.bc (Route.ab part757))))
private theorem part778 : Route 11 13 23 17 0 111 47 :=
  (Route.split 11 13 11 12 7 10 0 0 55 56 47 (Route.bc part319) (Route.bc part777))
private theorem part779 : Route 11 23 25 33 0 90 95 :=
  (Route.split 11 23 12 13 16 17 0 0 43 47 95 (Route.bc part776) (Route.bc part778))
private theorem part780 : Route 11 25 45 63 0 188 60 :=
  (Route.split 11 25 22 23 30 33 0 0 93 95 60 (Route.bc part575) (Route.bc part779))
private theorem part781 : Route 11 25 89 123 0 374 0 :=
  (Route.split 11 25 44 45 60 63 0 0 186 188 0 part775 part780)
private theorem part782 : Route 11 50 89 246 0 251 0 :=
  (Route.bc (Route.split 11 89 25 25 123 123 0 0 0 0 251 (Route.bc part781) (Route.bc part781)))
private theorem part783 : Route 11 13 44 31 0 215 33 :=
  (Route.split 11 13 21 23 14 17 0 0 104 111 33 part406 part778)
private theorem part784 : Route 11 13 45 33 0 218 31 :=
  (Route.split 11 13 22 23 16 17 0 0 107 111 31 part366 part778)
private theorem part785 : Route 11 13 89 64 0 433 0 :=
  (Route.split 11 13 44 45 31 33 0 0 215 218 0 part783 part784)
private theorem part786 : Route 11 26 89 128 0 369 0 :=
  (Route.bc (Route.split 11 89 13 13 64 64 0 0 0 0 369 (Route.bc part785) (Route.bc part785)))
private theorem part787 : Route 11 51 89 251 0 246 0 :=
  (Route.bc (Route.split 11 89 25 26 123 128 0 0 0 0 246 (Route.bc part781) (Route.bc part786)))
private theorem part788 : Route 11 89 101 497 0 0 0 :=
  (Route.split 11 89 50 51 246 251 0 0 0 0 0 (Route.bc part782) (Route.bc part787))
theorem route_11_89_101 : Route 11 89 101 497 0 0 0 := part788
private theorem part789 : Route 11 25 90 123 0 380 0 :=
  (Route.split 11 25 44 46 60 63 0 0 186 194 0 part775 part755)
private theorem part790 : Route 11 13 22 14 0 110 50 :=
  (Route.split 11 13 11 11 7 7 0 0 55 55 50 (Route.bc part319) (Route.bc part319))
private theorem part791 : Route 11 13 45 31 0 221 33 :=
  (Route.split 11 13 22 23 14 17 0 0 110 111 33 part790 part778)
private theorem part792 : Route 11 13 90 64 0 439 0 :=
  (Route.split 11 13 45 45 31 33 0 0 221 218 0 part791 part784)
private theorem part793 : Route 11 26 90 128 0 375 0 :=
  (Route.bc (Route.split 11 90 13 13 64 64 0 0 0 0 375 (Route.bc part792) (Route.bc part792)))
private theorem part794 : Route 11 51 90 251 0 252 0 :=
  (Route.bc (Route.split 11 90 25 26 123 128 0 0 0 0 252 (Route.bc part789) (Route.bc part793)))
private theorem part795 : Route 1 2 3 0 4 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 3 1 0 1 0 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part161))))
private theorem part796 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part138)))
private theorem part797 : Route 1 2 2 0 1 0 2 :=
  (Route.split 1 2 1 1 0 0 1 0 0 0 2 (Route.bc part796) (Route.bc part1))
private theorem part798 : Route 2 2 3 0 1 4 1 :=
  (Route.split 2 2 1 2 0 0 0 1 2 2 1 (Route.bc (Route.ab part797)) (Route.bc part29))
private theorem part799 : Route 2 3 3 0 1 2 4 :=
  (Route.split 2 3 1 2 0 0 0 1 1 1 4 (Route.bc (Route.ab part795)) (Route.bc part798))
private theorem part800 : Route 3 3 5 1 6 7 0 :=
  (Route.split 3 3 2 3 0 1 2 4 4 3 0 (Route.bc (Route.ab part799)) (Route.bc (Route.ab (Route.bc part298))))
private theorem part801 : Route 3 3 11 1 14 15 0 :=
  (Route.split 3 3 5 6 1 0 6 8 7 8 0 part800 part71)
private theorem part802 : Route 3 6 11 1 33 14 0 :=
  (Route.bc (Route.split 3 11 3 3 1 0 15 18 0 0 14 (Route.bc (Route.ab part801)) (Route.bc (Route.ab part202))))
private theorem part803 : Route 3 11 12 2 66 0 13 :=
  (Route.split 3 11 6 6 1 1 33 33 0 0 13 (Route.bc part802) (Route.bc part802))
private theorem part804 : Route 3 11 23 4 124 0 11 :=
  (Route.split 3 11 11 12 2 2 58 66 0 0 11 part205 part803)
private theorem part805 : Route 3 11 45 7 244 0 8 :=
  (Route.split 3 11 22 23 3 4 120 124 0 0 8 part436 part804)
private theorem part806 : Route 3 11 11 2 60 0 13 :=
  (Route.split 3 11 5 6 1 1 27 33 0 0 13 (Route.bc part167) (Route.bc part802))
private theorem part807 : Route 3 11 22 4 120 0 11 :=
  (Route.split 3 11 11 11 2 2 60 60 0 0 11 part806 part806)
private theorem part808 : Route 3 11 45 8 244 0 7 :=
  (Route.split 3 11 22 23 4 4 120 124 0 0 7 part807 part804)
private theorem part809 : Route 3 11 90 15 488 0 0 :=
  (Route.split 3 11 45 45 7 8 244 244 0 0 0 part805 part808)
private theorem part810 : Route 6 11 90 30 473 0 0 :=
  (Route.ab (Route.bc (Route.split 11 90 3 3 15 15 0 0 0 0 473 (Route.bc (Route.ab part809)) (Route.bc (Route.ab part809)))))
private theorem part811 : Route 11 12 90 60 0 443 0 :=
  (Route.bc (Route.split 11 90 6 6 30 30 0 0 0 0 443 (Route.bc (Route.ab part810)) (Route.bc (Route.ab part810))))
private theorem part812 : Route 11 25 90 124 0 379 0 :=
  (Route.bc (Route.split 11 90 12 13 60 64 0 0 0 0 379 (Route.bc part811) (Route.bc part792)))
private theorem part813 : Route 11 51 90 252 0 251 0 :=
  (Route.bc (Route.split 11 90 25 26 124 128 0 0 0 0 251 (Route.bc part812) (Route.bc part793)))
private theorem part814 : Route 11 90 102 503 0 0 0 :=
  (Route.split 11 90 51 51 251 252 0 0 0 0 0 (Route.bc part794) (Route.bc part813))
theorem route_11_90_102 : Route 11 90 102 503 0 0 0 := part814
private theorem part815 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part30 part19)
private theorem part816 : Route 2 5 6 1 13 1 3 :=
  (Route.bc (Route.split 2 6 2 3 1 0 4 9 1 2 1 (Route.bc (Route.ab part815)) (Route.bc part273)))
private theorem part817 : Route 4 5 6 0 14 2 9 :=
  (Route.bc (Route.split 4 6 2 3 0 0 5 9 4 5 2 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part274))))
private theorem part818 : Route 5 6 6 1 3 12 13 :=
  (Route.split 5 6 2 4 1 0 1 2 3 9 13 (Route.bc (Route.ab part816)) (Route.bc (Route.ab part817)))
private theorem part819 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part30) (Route.bc part30))
private theorem part820 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part30) part819)
private theorem part821 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 1 0 0 0 2 3 2 part20 part5)
private theorem part822 : Route 2 6 6 1 3 4 5 :=
  (Route.split 2 6 3 3 0 1 3 0 2 2 5 (Route.bc part820) (Route.bc part821))
private theorem part823 : Route 4 6 6 2 2 9 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 5 4 4 5 2 (Route.bc (Route.ab (Route.bc part822))) (Route.bc (Route.ab part822)))))
private theorem part824 : Route 6 6 6 3 1 13 14 :=
  (Route.ab (Route.bc (Route.split 6 6 2 4 1 2 4 9 5 9 1 (Route.bc (Route.ab part822)) (Route.bc (Route.ab part823)))))
private theorem part825 : Route 6 6 11 4 25 27 0 :=
  (Route.split 6 6 5 6 1 3 12 13 13 14 0 (Route.bc (Route.ab part818)) (Route.bc (Route.ab part824)))
private theorem part826 : Route 6 11 12 6 59 0 23 :=
  (Route.split 6 11 6 6 2 4 32 27 0 0 23 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part825)))
private theorem part827 : Route 6 11 21 9 107 0 20 :=
  (Route.split 6 11 9 12 3 6 48 59 0 0 20 (Route.bc part43) part826)
private theorem part828 : Route 9 10 11 5 50 40 0 :=
  (Route.bc (Route.split 9 11 5 5 3 2 24 26 0 0 40 (Route.bc (Route.ab part718)) (Route.bc (Route.ab part235))))
private theorem part829 : Route 9 11 21 10 106 0 35 :=
  (Route.split 9 11 10 11 5 5 50 56 0 0 35 (Route.bc part828) part655)
private theorem part830 : Route 11 15 21 19 0 97 55 :=
  (Route.bc (Route.split 11 21 6 9 9 10 0 0 20 35 97 (Route.bc (Route.ab part827)) (Route.bc (Route.ab part829))))
private theorem part831 : Route 11 11 15 8 0 66 54 :=
  (Route.split 11 11 6 9 4 4 0 0 25 41 54 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part318)))
private theorem part832 : Route 11 15 22 16 0 108 58 :=
  (Route.split 11 15 11 11 8 8 0 0 54 54 58 (Route.bc part831) (Route.bc part831))
private theorem part833 : Route 11 15 43 35 0 205 39 :=
  (Route.split 11 15 21 22 19 16 0 0 97 108 39 part830 part832)
private theorem part834 : Route 11 27 43 59 0 181 75 :=
  (Route.bc (Route.split 11 43 12 15 24 35 0 0 36 39 181 (Route.bc part439) (Route.bc part833)))
private theorem part835 : Route 11 43 54 118 0 150 122 :=
  (Route.split 11 43 27 27 59 59 0 0 75 75 122 (Route.bc part834) (Route.bc part834))
private theorem part836 : Route 11 43 103 240 0 268 0 :=
  (Route.split 11 43 49 54 122 118 0 0 118 150 0 part505 part835)
private theorem part837 : Route 3 11 15 2 72 0 15 :=
  (Route.split 3 11 6 9 1 1 28 44 0 0 15 (Route.bc part41) (Route.bc part234))
private theorem part838 : Route 6 11 15 4 70 0 30 :=
  (Route.ab (Route.bc (Route.split 11 15 3 3 2 2 0 0 15 15 70 (Route.bc (Route.ab part837)) (Route.bc (Route.ab part837)))))
private theorem part839 : Route 3 4 11 0 21 18 0 :=
  (Route.split 3 4 5 6 0 0 9 12 9 9 0 part259 part188)
private theorem part840 : Route 4 6 11 1 32 20 0 :=
  (Route.bc (Route.split 4 11 3 3 1 0 14 18 0 0 20 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part839))))
private theorem part841 : Route 6 8 11 3 37 30 0 :=
  (Route.bc (Route.split 6 11 4 4 2 1 17 20 0 0 30 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part840))))
private theorem part842 : Route 6 11 15 6 68 0 27 :=
  (Route.split 6 11 7 8 3 3 31 37 0 0 27 (Route.bc part622) (Route.bc part841))
private theorem part843 : Route 11 12 15 10 0 64 57 :=
  (Route.bc (Route.split 11 15 6 6 4 6 0 0 30 27 64 (Route.bc (Route.ab part838)) (Route.bc (Route.ab part842))))
private theorem part844 : Route 11 12 27 18 0 115 49 :=
  (Route.split 11 12 12 15 8 10 0 0 51 64 49 part135 part843)
private theorem part845 : Route 11 12 51 34 0 217 33 :=
  (Route.split 11 12 24 27 16 18 0 0 102 115 33 part411 part844)
private theorem part846 : Route 3 4 12 1 21 1 5 :=
  (Route.split 3 4 6 6 1 0 9 12 1 0 5 part329 part93)
private theorem part847 : Route 4 4 6 0 1 11 8 :=
  (Route.split 4 4 3 3 0 0 0 1 6 5 8 (Route.bc (Route.ab part441)) (Route.bc (Route.ab part46)))
private theorem part848 : Route 4 4 12 0 2 22 8 :=
  (Route.split 4 4 6 6 0 0 1 1 11 11 8 part847 part847)
private theorem part849 : Route 4 7 12 1 3 21 13 :=
  (Route.bc (Route.split 4 12 3 4 1 0 1 2 5 8 21 (Route.bc (Route.ab part846)) (Route.bc part848)))
private theorem part850 : Route 3 6 7 1 2 6 10 :=
  (Route.split 3 6 3 4 0 1 1 1 3 3 10 (Route.bc part551) (Route.bc part313))
private theorem part851 : Route 2 3 3 2 0 1 1 :=
  (Route.split 2 3 1 2 1 1 0 0 0 1 1 (Route.bc (Route.ab part78)) (Route.bc part19))
private theorem part852 : Route 3 3 4 2 3 4 0 :=
  (Route.split 3 3 2 2 0 2 2 1 3 1 0 (Route.bc (Route.ab part459)) (Route.bc (Route.ab part851)))
private theorem part853 : Route 3 4 6 2 9 0 4 :=
  (Route.split 3 4 3 3 0 2 6 3 0 0 4 (Route.bc part126) (Route.bc part852))
private theorem part854 : Route 4 6 7 2 1 12 9 :=
  (Route.split 4 6 3 4 2 0 0 1 4 8 9 (Route.bc (Route.ab part853)) (Route.bc part847))
private theorem part855 : Route 6 7 7 3 18 0 19 :=
  (Route.bc (Route.split 6 7 3 4 1 2 6 12 10 9 0 (Route.bc (Route.ab part850)) (Route.bc (Route.ab part854))))
private theorem part856 : Route 7 7 12 3 1 42 18 :=
  (Route.split 7 7 6 6 0 3 1 0 23 19 18 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part855)))
private theorem part857 : Route 7 11 12 4 63 0 31 :=
  (Route.bc (Route.split 7 12 4 7 1 3 21 42 13 18 0 (Route.bc (Route.ab part849)) (Route.bc (Route.ab part856))))
private theorem part858 : Route 9 11 12 5 62 0 40 :=
  (Route.split 9 11 6 6 3 2 30 32 0 0 40 (Route.bc (Route.ab part654)) (Route.bc (Route.ab part317)))
private theorem part859 : Route 11 12 16 9 0 71 58 :=
  (Route.split 11 12 7 9 4 5 0 0 31 40 58 (Route.bc (Route.ab part857)) (Route.bc (Route.ab part858)))
private theorem part860 : Route 11 12 28 17 0 122 50 :=
  (Route.split 11 12 12 16 8 9 0 0 51 71 50 part135 part859)
private theorem part861 : Route 11 12 52 33 0 224 34 :=
  (Route.split 11 12 24 28 16 17 0 0 102 122 34 part411 part860)
private theorem part862 : Route 11 12 103 67 0 441 0 :=
  (Route.split 11 12 51 52 34 33 0 0 217 224 0 part845 part861)
private theorem part863 : Route 11 24 103 134 0 374 0 :=
  (Route.bc (Route.split 11 103 12 12 67 67 0 0 0 0 374 (Route.bc part862) (Route.bc part862)))
private theorem part864 : Route 11 48 103 268 0 240 0 :=
  (Route.bc (Route.split 11 103 24 24 134 134 0 0 0 0 240 (Route.bc part863) (Route.bc part863)))
private theorem part865 : Route 11 91 103 508 0 0 0 :=
  (Route.bc (Route.split 11 103 43 48 240 268 0 0 0 0 0 (Route.bc part836) (Route.bc part864)))
theorem route_11_91_103 : Route 11 91 103 508 0 0 0 := part865
private theorem part866 : Route 11 12 23 15 0 114 44 :=
  (Route.split 11 12 11 12 7 8 0 0 55 59 44 (Route.bc part356) (Route.bc part135))
private theorem part867 : Route 1 3 5 0 7 3 0 :=
  (Route.split 1 3 2 3 0 0 3 4 1 2 0 (Route.bc part14) (Route.bc part159))
private theorem part868 : Route 2 3 5 0 7 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 7 (Route.bc (Route.ab part867)) (Route.bc (Route.ab part867)))))
private theorem part869 : Route 3 5 5 1 13 0 6 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 6 (Route.bc (Route.ab part868)) (Route.bc (Route.ab part800)))
private theorem part870 : Route 3 5 6 0 15 8 1 :=
  (Route.split 3 5 3 3 0 0 9 6 3 5 1 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part158)))
private theorem part871 : Route 3 5 11 1 28 14 0 :=
  (Route.split 3 5 5 6 1 0 13 15 6 8 0 (Route.bc part869) part870)
private theorem part872 : Route 5 7 11 2 32 27 0 :=
  (Route.bc (Route.split 5 11 3 4 1 1 14 18 0 0 27 (Route.bc (Route.ab part871)) (Route.bc (Route.ab part311))))
private theorem part873 : Route 7 11 11 5 57 0 29 :=
  (Route.split 7 11 5 6 2 3 27 30 0 0 29 (Route.bc (Route.ab part872)) (Route.bc (Route.ab part622)))
private theorem part874 : Route 11 11 13 8 0 56 54 :=
  (Route.split 11 11 6 7 3 5 0 0 27 29 54 (Route.bc (Route.ab part355)) (Route.bc (Route.ab part873)))
private theorem part875 : Route 11 13 23 17 0 112 47 :=
  (Route.split 11 13 11 12 8 9 0 0 54 58 47 (Route.bc part874) (Route.bc part763))
private theorem part876 : Route 11 23 25 32 0 91 97 :=
  (Route.split 11 23 12 13 15 17 0 0 44 47 97 (Route.bc part866) (Route.bc part875))
private theorem part877 : Route 11 13 23 16 0 113 48 :=
  (Route.split 11 13 11 12 7 9 0 0 55 58 48 (Route.bc part319) (Route.bc part763))
private theorem part878 : Route 3 11 12 2 64 0 13 :=
  (Route.split 3 11 6 6 1 1 32 32 0 0 13 (Route.bc part204) (Route.bc part204))
private theorem part879 : Route 3 11 23 3 126 0 12 :=
  (Route.split 3 11 11 12 1 2 62 64 0 0 12 part435 part878)
private theorem part880 : Route 1 2 6 0 6 0 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 0 1 part14 part14)
private theorem part881 : Route 1 2 11 0 11 0 1 :=
  (Route.split 1 2 5 6 0 0 5 6 0 0 1 part324 part880)
private theorem part882 : Route 2 2 11 0 0 11 2 :=
  (Route.bc (Route.split 2 11 1 1 0 0 0 0 1 1 11 (Route.bc (Route.ab part881)) (Route.bc (Route.ab part881))))
private theorem part883 : Route 2 2 12 1 1 10 1 :=
  (Route.split 2 2 6 6 0 1 0 1 6 4 1 part609 part815)
private theorem part884 : Route 2 2 23 1 1 21 1 :=
  (Route.split 2 2 11 12 0 1 0 1 11 10 1 part882 part883)
private theorem part885 : Route 1 3 6 0 12 0 1 :=
  (Route.split 1 3 3 3 0 0 6 6 0 0 1 part9 part9)
private theorem part886 : Route 1 3 11 0 22 0 1 :=
  (Route.split 1 3 5 6 0 0 10 12 0 0 1 part387 part885)
private theorem part887 : Route 2 3 11 0 22 0 2 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 0 0 1 1 22 (Route.bc (Route.ab part886)) (Route.bc (Route.ab part886)))))
private theorem part888 : Route 2 3 23 0 43 2 2 :=
  (Route.split 2 3 11 12 0 0 22 21 0 2 2 part887 part747)
private theorem part889 : Route 2 5 23 1 64 1 3 :=
  (Route.bc (Route.split 2 23 2 3 1 0 21 43 1 2 1 (Route.bc (Route.ab part884)) (Route.bc part888)))
private theorem part890 : Route 2 6 11 0 30 1 6 :=
  (Route.bc (Route.split 2 11 3 3 0 0 15 15 3 3 1 (Route.bc part490) (Route.bc part490)))
private theorem part891 : Route 2 6 6 1 15 0 5 :=
  (Route.split 2 6 3 3 0 1 9 6 0 0 5 (Route.bc part61) (Route.bc part152))
private theorem part892 : Route 2 6 12 1 33 0 5 :=
  (Route.split 2 6 6 6 1 0 15 18 0 0 5 part891 part710)
private theorem part893 : Route 2 6 23 1 63 1 5 :=
  (Route.split 2 6 11 12 0 1 30 33 1 0 5 part890 part892)
private theorem part894 : Route 2 11 23 2 127 0 8 :=
  (Route.bc (Route.split 2 23 5 6 1 1 64 63 3 5 0 (Route.bc part889) (Route.bc part893)))
private theorem part895 : Route 4 11 23 4 125 0 16 :=
  (Route.ab (Route.bc (Route.split 11 23 2 2 2 2 0 0 8 8 125 (Route.bc (Route.ab part894)) (Route.bc (Route.ab part894)))))
private theorem part896 : Route 7 11 23 7 122 0 28 :=
  (Route.ab (Route.bc (Route.split 11 23 3 4 3 4 0 0 12 16 122 (Route.bc (Route.ab part879)) (Route.bc (Route.ab part895)))))
private theorem part897 : Route 6 7 11 2 33 32 0 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 1 1 16 16 0 0 33 (Route.bc (Route.ab part760)) (Route.bc (Route.ab part760)))))
private theorem part898 : Route 7 11 12 4 64 0 31 :=
  (Route.split 7 11 6 6 2 2 32 32 0 0 31 (Route.bc (Route.ab part897)) (Route.bc (Route.ab part897)))
private theorem part899 : Route 7 11 23 8 121 0 27 :=
  (Route.split 7 11 11 12 4 4 57 64 0 0 27 part347 part898)
private theorem part900 : Route 11 14 23 15 0 114 55 :=
  (Route.bc (Route.split 11 23 7 7 7 8 0 0 28 27 114 (Route.bc (Route.ab part896)) (Route.bc (Route.ab part899))))
private theorem part901 : Route 11 23 27 31 0 103 98 :=
  (Route.split 11 23 13 14 16 15 0 0 48 55 98 (Route.bc part877) (Route.bc part900))
private theorem part902 : Route 11 23 52 63 0 194 66 :=
  (Route.split 11 23 25 27 32 31 0 0 91 103 66 part876 part901)
private theorem part903 : Route 11 23 26 34 0 94 94 :=
  (Route.split 11 23 13 13 17 17 0 0 47 47 94 (Route.bc part778) (Route.bc part778))
private theorem part904 : Route 6 11 12 4 62 0 26 :=
  (Route.split 6 11 6 6 2 2 31 31 0 0 26 (Route.bc (Route.ab part653)) (Route.bc (Route.ab part653)))
private theorem part905 : Route 6 11 23 7 121 0 23 :=
  (Route.split 6 11 11 12 3 4 59 62 0 0 23 part355 part904)
private theorem part906 : Route 7 11 23 8 120 0 27 :=
  (Route.split 7 11 11 12 4 4 57 63 0 0 27 part347 part857)
private theorem part907 : Route 11 13 23 15 0 113 50 :=
  (Route.bc (Route.split 11 23 6 7 7 8 0 0 23 27 113 (Route.bc (Route.ab part905)) (Route.bc (Route.ab part906))))
private theorem part908 : Route 11 23 26 32 0 97 96 :=
  (Route.split 11 23 13 13 17 15 0 0 47 50 96 (Route.bc part778) (Route.bc part907))
private theorem part909 : Route 11 23 52 66 0 191 62 :=
  (Route.split 11 23 26 26 34 32 0 0 94 97 62 part903 part908)
private theorem part910 : Route 11 46 52 129 0 128 128 :=
  (Route.bc (Route.split 11 52 23 23 63 66 0 0 66 62 128 (Route.bc part902) (Route.bc part909)))
private theorem part911 : Route 11 23 25 31 0 92 98 :=
  (Route.split 11 23 12 13 15 16 0 0 44 48 98 (Route.bc part866) (Route.bc part877))
private theorem part912 : Route 11 23 52 62 0 195 67 :=
  (Route.split 11 23 25 27 31 31 0 0 92 103 67 part911 part901)
private theorem part913 : Route 11 46 52 128 0 129 129 :=
  (Route.bc (Route.split 11 52 23 23 62 66 0 0 67 62 129 (Route.bc part912) (Route.bc part909)))
private theorem part914 : Route 11 52 92 257 0 257 0 :=
  (Route.split 11 52 46 46 129 128 0 0 128 129 0 (Route.bc part910) (Route.bc part913))
private theorem part915 : Route 11 92 104 514 0 0 0 :=
  (Route.split 11 92 52 52 257 257 0 0 0 0 0 (Route.bc part914) (Route.bc part914))
theorem route_11_92_104 : Route 11 92 104 514 0 0 0 := part915
private theorem part916 : Route 9 11 11 6 54 0 39 :=
  (Route.split 9 11 5 6 3 3 24 30 0 0 39 (Route.bc (Route.ab part718)) (Route.bc (Route.ab part654)))
private theorem part917 : Route 9 11 22 13 106 0 32 :=
  (Route.split 9 11 11 11 7 6 52 54 0 0 32 part721 part916)
private theorem part918 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part121 part121)
private theorem part919 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part31) (Route.bc part31))
private theorem part920 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part919 part468)
private theorem part921 : Route 2 5 8 0 5 6 5 :=
  (Route.bc (Route.split 2 8 2 3 0 0 2 3 2 3 6 (Route.bc part918) (Route.bc part920)))
private theorem part922 : Route 3 4 5 2 0 5 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 0 0 2 2 5 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part209))))
private theorem part923 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part209))))
private theorem part924 : Route 3 5 8 3 2 8 4 :=
  (Route.split 3 5 4 4 2 1 0 2 4 4 4 (Route.bc part922) (Route.bc part923))
private theorem part925 : Route 5 5 8 3 2 14 9 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 0 3 6 8 5 4 2 (Route.bc (Route.ab part921)) (Route.bc (Route.ab part924)))))
private theorem part926 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part468)) (Route.bc part47))
private theorem part927 : Route 3 5 8 1 4 6 8 :=
  (Route.split 3 5 4 4 0 1 3 1 3 3 8 (Route.bc part926) (Route.bc part148))
private theorem part928 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part19) part68)
private theorem part929 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part928)) (Route.bc part198)))
private theorem part930 : Route 3 5 8 1 4 14 3 :=
  (Route.split 3 5 3 5 0 1 1 3 6 8 3 (Route.bc part198) (Route.bc part929))
private theorem part931 : Route 5 6 8 2 20 3 11 :=
  (Route.bc (Route.split 5 8 3 3 1 1 6 14 8 3 3 (Route.bc (Route.ab part927)) (Route.bc (Route.ab part930))))
private theorem part932 : Route 5 8 11 5 34 20 0 :=
  (Route.split 5 8 5 6 3 2 14 20 9 11 0 (Route.bc (Route.ab part925)) (Route.bc part931))
private theorem part933 : Route 2 3 11 1 14 8 0 :=
  (Route.split 2 3 5 6 0 1 8 6 3 5 0 part243 part152)
private theorem part934 : Route 3 4 11 2 16 13 0 :=
  (Route.bc (Route.split 3 11 2 2 1 1 8 8 0 0 13 (Route.bc (Route.ab part933)) (Route.bc (Route.ab part933))))
private theorem part935 : Route 3 8 11 3 36 12 0 :=
  (Route.bc (Route.split 3 11 4 4 2 1 16 20 0 0 12 (Route.bc part934) (Route.bc part55)))
private theorem part936 : Route 6 8 11 6 33 24 0 :=
  (Route.ab (Route.bc (Route.split 8 11 3 3 3 3 12 12 0 0 33 (Route.bc (Route.ab part935)) (Route.bc (Route.ab part935)))))
private theorem part937 : Route 8 11 11 11 44 0 28 :=
  (Route.split 8 11 5 6 5 6 20 24 0 0 28 (Route.bc (Route.ab part932)) (Route.bc (Route.ab part936)))
private theorem part938 : Route 8 11 22 14 105 0 25 :=
  (Route.split 8 11 11 11 11 3 44 61 0 0 25 part937 part685)
private theorem part939 : Route 11 17 22 27 0 92 57 :=
  (Route.bc (Route.split 11 22 8 9 14 13 0 0 25 32 92 (Route.bc (Route.ab part938)) (Route.bc (Route.ab part917))))
private theorem part940 : Route 11 22 26 40 0 89 79 :=
  (Route.split 11 22 9 17 13 27 0 0 32 57 79 (Route.bc (Route.ab part917)) (Route.bc part939))
private theorem part941 : Route 11 11 12 4 0 56 59 :=
  (Route.split 11 11 6 6 2 2 0 0 28 28 59 (Route.bc (Route.ab part592)) (Route.bc (Route.ab part592)))
private theorem part942 : Route 4 5 5 0 15 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 0 4 4 15 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part308)))))
private theorem part943 : Route 4 5 6 1 15 1 7 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 10 4 3 1 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part313))))
private theorem part944 : Route 4 5 11 1 30 1 7 :=
  (Route.split 4 5 5 6 0 1 15 15 0 1 7 part942 part943)
private theorem part945 : Route 5 8 11 2 2 29 14 :=
  (Route.bc (Route.split 5 11 4 4 1 1 1 1 7 7 29 (Route.bc (Route.ab part944)) (Route.bc (Route.ab part944))))
private theorem part946 : Route 2 5 6 0 15 5 1 :=
  (Route.split 2 5 3 3 0 0 6 9 3 2 1 (Route.bc part103) (Route.bc part638))
private theorem part947 : Route 4 5 6 0 15 11 1 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 5 0 1 15 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part946)))))
private theorem part948 : Route 4 6 11 1 31 2 10 :=
  (Route.split 4 6 5 6 0 1 15 16 1 1 10 (Route.bc part947) part277)
private theorem part949 : Route 4 6 11 1 31 0 11 :=
  (Route.split 4 6 5 6 0 1 15 16 0 0 11 (Route.bc part267) part189)
private theorem part950 : Route 6 8 11 2 2 30 21 :=
  (Route.bc (Route.split 6 11 4 4 1 1 2 0 10 11 30 (Route.bc (Route.ab part948)) (Route.bc (Route.ab part949))))
private theorem part951 : Route 8 11 11 4 59 0 35 :=
  (Route.bc (Route.split 8 11 5 6 2 2 29 30 14 21 0 (Route.bc (Route.ab part945)) (Route.bc (Route.ab part950))))
private theorem part952 : Route 11 11 14 6 0 63 57 :=
  (Route.split 11 11 6 8 2 4 0 0 28 35 57 (Route.bc (Route.ab part592)) (Route.bc (Route.ab part951)))
private theorem part953 : Route 11 11 26 10 0 119 53 :=
  (Route.split 11 11 12 14 4 6 0 0 56 63 53 part941 part952)
private theorem part954 : Route 11 12 12 4 0 56 65 :=
  (Route.split 11 12 6 6 2 2 0 0 28 28 65 (Route.bc (Route.ab part700)) (Route.bc (Route.ab part700)))
private theorem part955 : Route 11 12 26 10 0 119 59 :=
  (Route.split 11 12 12 14 4 6 0 0 56 63 59 part954 part715)
private theorem part956 : Route 11 23 26 20 0 109 112 :=
  (Route.bc (Route.split 11 26 11 12 10 10 0 0 53 59 109 (Route.bc part953) (Route.bc part955)))
private theorem part957 : Route 11 26 45 60 0 191 69 :=
  (Route.split 11 26 22 23 40 20 0 0 79 112 69 (Route.bc part940) (Route.bc part956))
private theorem part958 : Route 4 4 4 0 0 8 8 :=
  (Route.split 4 4 2 2 0 0 0 0 4 4 8 (Route.bc (Route.ab part607)) (Route.bc (Route.ab part607)))
private theorem part959 : Route 4 4 9 0 1 17 8 :=
  (Route.split 4 4 4 5 0 0 0 1 8 9 8 part958 part608)
private theorem part960 : Route 2 2 9 1 0 8 1 :=
  (Route.split 2 2 4 5 0 1 0 0 4 4 1 part219 part334)
private theorem part961 : Route 2 4 9 1 16 0 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 8 8 2 1 0 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part960))))
private theorem part962 : Route 1 1 4 0 0 4 0 :=
  (Route.split 1 1 2 2 0 0 0 0 2 2 0 part1 part1)
private theorem part963 : Route 1 1 9 0 1 8 0 :=
  (Route.split 1 1 4 5 0 0 0 1 4 4 0 part962 part75)
private theorem part964 : Route 1 2 9 0 2 8 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 1 1 0 0 8 (Route.bc part963) (Route.bc part963)))
private theorem part965 : Route 1 3 9 0 3 8 0 :=
  (Route.bc (Route.split 1 9 1 2 0 0 1 2 0 0 8 (Route.bc part963) (Route.bc part964)))
private theorem part966 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part69 part69)
private theorem part967 : Route 3 3 9 0 3 9 5 :=
  (Route.split 3 3 3 6 0 0 1 2 3 6 5 part69 part966)
private theorem part968 : Route 3 4 9 0 17 3 5 :=
  (Route.bc (Route.split 3 9 1 3 0 0 8 9 0 5 3 (Route.bc (Route.ab part965)) (Route.bc (Route.ab part967))))
private theorem part969 : Route 4 5 9 1 3 16 8 :=
  (Route.bc (Route.split 4 9 2 3 1 0 0 3 3 5 16 (Route.bc (Route.ab part961)) (Route.bc (Route.ab part968))))
private theorem part970 : Route 4 9 9 1 4 16 16 :=
  (Route.split 4 9 4 5 0 1 1 3 8 8 16 (Route.bc part959) (Route.bc part969))
private theorem part971 : Route 3 4 9 0 2 12 6 :=
  (Route.bc (Route.split 3 9 2 2 0 0 1 1 3 3 12 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part221))))
private theorem part972 : Route 4 4 4 0 0 6 10 :=
  (Route.split 4 4 2 2 0 0 0 0 3 3 10 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part52)))
private theorem part973 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part35) (Route.bc part35))
private theorem part974 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part973)) (Route.bc (Route.ab part413)))
private theorem part975 : Route 4 4 9 1 1 20 5 :=
  (Route.split 4 4 4 5 0 1 0 1 10 10 5 (Route.bc part972) part974)
private theorem part976 : Route 4 7 9 1 32 1 11 :=
  (Route.bc (Route.split 4 9 3 4 0 1 12 20 6 5 1 (Route.bc (Route.ab part971)) (Route.bc (Route.ab part975))))
private theorem part977 : Route 2 4 5 1 0 4 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 0 0 1 2 4 (Route.bc part334) (Route.bc part325)))
private theorem part978 : Route 4 5 7 1 14 14 0 :=
  (Route.split 4 5 2 5 1 0 4 10 3 11 0 (Route.bc (Route.ab part977)) (Route.bc part239))
private theorem part979 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 3 4 0 1 6 8 3 3 0 (Route.bc part103) (Route.bc part335))
private theorem part980 : Route 5 5 7 2 13 16 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 1 1 6 10 0 0 13 (Route.bc (Route.ab part979)) (Route.bc (Route.ab part106)))))
private theorem part981 : Route 5 7 9 3 30 0 12 :=
  (Route.split 5 7 4 5 1 2 14 16 0 0 12 (Route.bc (Route.ab part978)) (Route.bc (Route.ab part980)))
private theorem part982 : Route 7 9 9 4 1 23 29 :=
  (Route.split 7 9 4 5 1 3 1 0 11 12 29 (Route.bc (Route.ab part976)) (Route.bc (Route.ab part981)))
private theorem part983 : Route 9 9 11 5 39 45 0 :=
  (Route.split 9 9 4 7 1 4 16 23 16 29 0 (Route.bc (Route.ab part970)) (Route.bc (Route.ab part982)))
private theorem part984 : Route 9 11 18 9 80 0 41 :=
  (Route.split 9 11 9 9 4 5 41 39 0 0 41 (Route.bc part567) (Route.bc part983))
private theorem part985 : Route 9 11 27 13 121 0 37 :=
  (Route.split 9 11 9 18 4 9 41 80 0 0 37 (Route.bc part567) part984)
private theorem part986 : Route 11 18 27 26 0 108 74 :=
  (Route.bc (Route.split 11 27 9 9 13 13 0 0 37 37 108 (Route.bc (Route.ab part985)) (Route.bc (Route.ab part985))))
private theorem part987 : Route 9 9 11 3 42 48 0 :=
  (Route.ab (Route.bc (Route.split 9 11 4 5 1 2 22 26 0 0 42 (Route.bc (Route.ab part694)) (Route.bc (Route.ab part235)))))
private theorem part988 : Route 9 11 15 5 70 0 46 :=
  (Route.split 9 11 6 9 2 3 28 42 0 0 46 (Route.bc (Route.ab part66)) (Route.bc part987))
private theorem part989 : Route 9 11 27 10 124 0 41 :=
  (Route.split 9 11 12 15 5 5 54 70 0 0 41 part67 part988)
private theorem part990 : Route 11 18 27 23 0 111 78 :=
  (Route.bc (Route.split 11 27 9 9 13 10 0 0 37 41 111 (Route.bc (Route.ab part985)) (Route.bc (Route.ab part989))))
private theorem part991 : Route 11 27 27 36 0 98 115 :=
  (Route.bc (Route.split 11 27 9 18 13 23 0 0 37 78 98 (Route.bc (Route.ab part985)) (Route.bc part990)))
private theorem part992 : Route 11 27 45 62 0 189 72 :=
  (Route.split 11 27 18 27 26 36 0 0 74 115 72 (Route.bc part986) (Route.bc part991))
private theorem part993 : Route 11 45 53 122 0 141 129 :=
  (Route.split 11 45 26 27 60 62 0 0 69 72 129 (Route.bc part957) (Route.bc part992))
private theorem part994 : Route 9 11 27 14 119 0 36 :=
  (Route.split 9 11 9 18 5 9 39 80 0 0 36 (Route.bc part983) part984)
private theorem part995 : Route 11 18 27 28 0 105 72 :=
  (Route.bc (Route.split 11 27 9 9 14 14 0 0 36 36 105 (Route.bc (Route.ab part994)) (Route.bc (Route.ab part994))))
private theorem part996 : Route 9 11 27 11 122 0 40 :=
  (Route.split 9 11 12 15 6 5 52 70 0 0 40 part659 part988)
private theorem part997 : Route 11 18 27 25 0 108 76 :=
  (Route.bc (Route.split 11 27 9 9 14 11 0 0 36 40 108 (Route.bc (Route.ab part994)) (Route.bc (Route.ab part996))))
private theorem part998 : Route 11 27 27 39 0 94 112 :=
  (Route.bc (Route.split 11 27 9 18 14 25 0 0 36 76 94 (Route.bc (Route.ab part994)) (Route.bc part997)))
private theorem part999 : Route 11 27 45 67 0 184 66 :=
  (Route.split 11 27 18 27 28 39 0 0 72 112 66 (Route.bc part995) (Route.bc part998))
private theorem part1000 : Route 11 45 54 129 0 138 122 :=
  (Route.split 11 45 27 27 67 62 0 0 66 72 122 (Route.bc part999) (Route.bc part992))
private theorem part1001 : Route 11 45 107 251 0 279 0 :=
  (Route.split 11 45 53 54 122 129 0 0 141 138 0 part993 part1000)
private theorem part1002 : Route 11 12 14 8 0 62 59 :=
  (Route.split 11 12 7 7 4 4 0 0 31 31 59 (Route.bc (Route.ab part857)) (Route.bc (Route.ab part857)))
private theorem part1003 : Route 11 12 26 16 0 113 51 :=
  (Route.split 11 12 12 14 8 8 0 0 51 62 51 part135 part1002)
private theorem part1004 : Route 11 24 26 32 0 97 102 :=
  (Route.bc (Route.split 11 26 12 12 16 16 0 0 51 51 97 (Route.bc part1003) (Route.bc part1003)))
private theorem part1005 : Route 7 11 12 4 56 0 35 :=
  (Route.split 7 11 6 6 2 2 28 28 0 0 35 (Route.bc (Route.ab part354)) (Route.bc (Route.ab part354)))
private theorem part1006 : Route 11 12 14 8 0 70 52 :=
  (Route.split 11 12 7 7 4 4 0 0 35 35 52 (Route.bc (Route.ab part1005)) (Route.bc (Route.ab part1005)))
private theorem part1007 : Route 4 4 7 1 0 9 9 :=
  (Route.split 4 4 3 4 1 0 0 0 3 6 9 (Route.bc (Route.ab part53)) part972)
private theorem part1008 : Route 1 2 7 0 8 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part115))))
private theorem part1009 : Route 1 4 7 0 16 3 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 8 8 0 0 3 (Route.bc part1008) (Route.bc part1008)))
private theorem part1010 : Route 1 7 7 0 28 0 3 :=
  (Route.split 1 7 3 4 0 0 12 16 0 0 3 (Route.bc part128) (Route.bc part1009))
private theorem part1011 : Route 2 7 7 0 28 0 6 :=
  (Route.ab (Route.bc (Route.split 7 7 1 1 0 0 0 0 3 3 28 (Route.bc (Route.ab part1010)) (Route.bc (Route.ab part1010)))))
private theorem part1012 : Route 1 3 4 0 9 1 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 3 6 0 0 1 (Route.bc (Route.ab part49)) (Route.bc part50)))
private theorem part1013 : Route 2 3 4 0 9 2 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 1 1 0 0 9 (Route.bc (Route.ab part1012)) (Route.bc (Route.ab part1012)))))
private theorem part1014 : Route 2 4 7 0 19 1 2 :=
  (Route.split 2 4 3 4 0 0 9 10 0 1 2 (Route.bc part1013) part533)
private theorem part1015 : Route 2 7 7 0 28 1 5 :=
  (Route.bc (Route.split 2 7 3 4 0 0 9 19 3 2 1 (Route.bc part120) (Route.bc part1014)))
private theorem part1016 : Route 4 7 7 0 28 1 11 :=
  (Route.ab (Route.bc (Route.split 7 7 2 2 0 0 0 1 6 5 28 (Route.bc (Route.ab part1011)) (Route.bc (Route.ab part1015)))))
private theorem part1017 : Route 4 7 11 1 37 20 0 :=
  (Route.split 4 7 4 7 1 0 9 28 9 11 0 (Route.bc (Route.ab part1007)) (Route.bc part1016))
private theorem part1018 : Route 7 9 11 4 41 34 0 :=
  (Route.bc (Route.split 7 11 4 5 1 3 20 21 0 0 34 (Route.bc (Route.ab part1017)) (Route.bc (Route.ab part246))))
private theorem part1019 : Route 7 11 14 7 62 0 31 :=
  (Route.split 7 11 5 9 3 4 21 41 0 0 31 (Route.bc (Route.ab part246)) (Route.bc part1018))
private theorem part1020 : Route 3 4 5 1 9 6 0 :=
  (Route.split 3 4 2 3 1 0 3 6 2 4 0 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part164)))
private theorem part1021 : Route 4 4 5 0 10 10 0 :=
  (Route.bc (Route.split 4 5 2 2 0 0 5 5 0 0 10 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part260))))
private theorem part1022 : Route 4 5 7 1 16 0 9 :=
  (Route.split 4 5 3 4 1 0 6 10 0 0 9 (Route.bc (Route.ab part1020)) (Route.bc part1021))
private theorem part1023 : Route 4 6 7 0 23 1 10 :=
  (Route.split 4 6 3 4 0 0 9 14 1 0 10 (Route.bc (Route.ab part487)) (Route.bc (Route.ab part530)))
private theorem part1024 : Route 4 7 11 1 39 19 0 :=
  (Route.split 4 7 5 6 1 0 16 23 9 10 0 (Route.bc part1022) (Route.bc part1023))
private theorem part1025 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part607)) (Route.bc (Route.ab part37)))
private theorem part1026 : Route 4 4 7 0 1 13 8 :=
  (Route.split 4 4 3 4 0 0 0 1 6 7 8 (Route.bc (Route.ab part441)) part1025)
private theorem part1027 : Route 2 4 4 1 6 0 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 3 3 1 2 0 (Route.bc (Route.ab part531)) (Route.bc (Route.ab part121))))
private theorem part1028 : Route 4 4 6 1 1 11 6 :=
  (Route.split 4 4 2 4 1 0 0 1 3 8 6 (Route.bc (Route.ab part1027)) (Route.bc part1025))
private theorem part1029 : Route 4 6 7 1 1 12 11 :=
  (Route.split 4 6 3 4 0 1 0 1 6 6 11 (Route.bc (Route.ab part93)) (Route.bc part1028))
private theorem part1030 : Route 4 7 10 1 2 19 12 :=
  (Route.split 4 7 4 6 0 1 1 1 8 11 12 (Route.bc part1026) (Route.bc part1029))
private theorem part1031 : Route 5 7 7 1 26 0 14 :=
  (Route.split 5 7 3 4 0 1 12 14 0 0 14 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part978)))
private theorem part1032 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part102))))
private theorem part1033 : Route 2 5 7 0 14 7 1 :=
  (Route.split 2 5 3 4 0 0 6 8 3 4 1 (Route.bc part103) (Route.bc part1032))
private theorem part1034 : Route 2 5 5 1 0 4 4 :=
  (Route.split 2 5 2 3 0 1 0 0 2 2 4 (Route.bc part325) (Route.bc part99))
private theorem part1035 : Route 5 5 5 0 1 9 15 :=
  (Route.split 5 5 2 3 0 0 0 1 4 5 15 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part446)))
private theorem part1036 : Route 5 5 7 1 13 19 0 :=
  (Route.split 5 5 2 5 1 0 4 9 4 15 0 (Route.bc (Route.ab part1034)) (Route.bc (Route.ab part1035)))
private theorem part1037 : Route 5 7 7 1 26 1 13 :=
  (Route.split 5 7 2 5 0 1 7 19 1 0 13 (Route.bc (Route.ab part1033)) (Route.bc (Route.ab part1036)))
private theorem part1038 : Route 7 7 10 2 1 27 25 :=
  (Route.split 7 7 5 5 1 1 0 1 14 13 25 (Route.bc (Route.ab part1031)) (Route.bc (Route.ab part1037)))
private theorem part1039 : Route 7 10 11 3 46 37 0 :=
  (Route.split 7 10 4 7 1 2 19 27 12 25 0 (Route.bc (Route.ab part1030)) (Route.bc (Route.ab part1038)))
private theorem part1040 : Route 7 11 14 4 65 0 36 :=
  (Route.split 7 11 4 10 1 3 19 46 0 0 36 (Route.bc (Route.ab part1024)) (Route.bc part1039))
private theorem part1041 : Route 11 14 14 11 0 58 67 :=
  (Route.bc (Route.split 11 14 7 7 7 4 0 0 31 36 58 (Route.bc (Route.ab part1019)) (Route.bc (Route.ab part1040))))
private theorem part1042 : Route 11 14 26 19 0 110 59 :=
  (Route.split 11 14 12 14 8 11 0 0 52 58 59 (Route.bc part1006) part1041)
private theorem part1043 : Route 11 26 26 35 0 94 110 :=
  (Route.bc (Route.split 11 26 12 14 16 19 0 0 51 59 94 (Route.bc part1003) (Route.bc part1042)))
private theorem part1044 : Route 11 26 50 67 0 212 62 :=
  (Route.split 11 26 24 26 32 35 0 0 102 110 62 (Route.bc part1004) (Route.bc part1043))
private theorem part1045 : Route 11 14 23 16 0 112 54 :=
  (Route.bc (Route.split 11 23 7 7 8 8 0 0 27 27 112 (Route.bc (Route.ab part906)) (Route.bc (Route.ab part906))))
private theorem part1046 : Route 11 23 27 33 0 101 95 :=
  (Route.split 11 23 13 14 17 16 0 0 47 54 95 (Route.bc part778) (Route.bc part1045))
private theorem part1047 : Route 11 27 50 69 0 210 65 :=
  (Route.split 11 27 23 27 33 36 0 0 95 115 65 (Route.bc part1046) (Route.bc part991))
private theorem part1048 : Route 11 50 53 136 0 127 143 :=
  (Route.split 11 50 26 27 67 69 0 0 62 65 143 (Route.bc part1044) (Route.bc part1047))
private theorem part1049 : Route 11 12 18 10 0 80 57 :=
  (Route.split 11 12 9 9 5 5 0 0 40 40 57 (Route.bc (Route.ab part858)) (Route.bc (Route.ab part858)))
private theorem part1050 : Route 11 12 30 18 0 131 49 :=
  (Route.split 11 12 12 18 8 10 0 0 51 80 49 part135 part1049)
private theorem part1051 : Route 11 12 54 34 0 233 33 :=
  (Route.split 11 12 24 30 16 18 0 0 102 131 33 part411 part1050)
private theorem part1052 : Route 11 24 54 68 0 199 66 :=
  (Route.bc (Route.split 11 54 12 12 34 34 0 0 33 33 199 (Route.bc part1051) (Route.bc part1051)))
private theorem part1053 : Route 4 11 14 2 67 0 21 :=
  (Route.split 4 11 5 9 1 1 23 44 0 0 21 (Route.bc part242) (Route.bc part694))
private theorem part1054 : Route 8 11 14 4 65 0 42 :=
  (Route.ab (Route.bc (Route.split 11 14 4 4 2 2 0 0 21 21 65 (Route.bc (Route.ab part1053)) (Route.bc (Route.ab part1053)))))
private theorem part1055 : Route 11 14 15 11 0 73 58 :=
  (Route.split 11 14 7 8 7 4 0 0 31 42 58 (Route.bc (Route.ab part1019)) (Route.bc (Route.ab part1054)))
private theorem part1056 : Route 11 14 26 20 0 125 49 :=
  (Route.split 11 14 11 15 9 11 0 0 52 73 49 (Route.bc part656) part1055)
private theorem part1057 : Route 11 26 28 40 0 98 105 :=
  (Route.split 11 26 14 14 20 20 0 0 49 49 105 (Route.bc part1056) (Route.bc part1056))
private theorem part1058 : Route 11 26 54 75 0 192 70 :=
  (Route.split 11 26 26 28 35 40 0 0 94 98 70 part1043 part1057)
private theorem part1059 : Route 11 50 54 143 0 124 136 :=
  (Route.bc (Route.split 11 54 24 26 68 75 0 0 66 70 124 (Route.bc part1052) (Route.bc part1058)))
private theorem part1060 : Route 11 50 107 279 0 251 0 :=
  (Route.split 11 50 53 54 136 143 0 0 127 124 0 part1048 part1059)
private theorem part1061 : Route 11 95 107 530 0 0 0 :=
  (Route.bc (Route.split 11 107 45 50 251 279 0 0 0 0 0 (Route.bc part1001) (Route.bc part1060)))
theorem route_11_95_107 : Route 11 95 107 530 0 0 0 := part1061
private theorem part1062 : Route 11 12 27 17 0 117 50 :=
  (Route.split 11 12 13 14 9 8 0 0 55 62 50 part763 part1002)
private theorem part1063 : Route 11 24 27 34 0 100 100 :=
  (Route.bc (Route.split 11 27 12 12 17 17 0 0 50 50 100 (Route.bc part1062) (Route.bc part1062)))
private theorem part1064 : Route 11 12 24 16 0 118 43 :=
  (Route.split 11 12 12 12 8 8 0 0 59 59 43 (Route.bc part135) (Route.bc part135))
private theorem part1065 : Route 7 11 24 8 126 0 27 :=
  (Route.split 7 11 12 12 4 4 63 63 0 0 27 part857 part857)
private theorem part1066 : Route 5 6 8 1 1 19 13 :=
  (Route.bc (Route.split 5 8 2 4 0 1 0 1 5 8 19 (Route.bc (Route.ab part261)) (Route.bc (Route.ab part263))))
private theorem part1067 : Route 5 8 12 2 2 26 18 :=
  (Route.split 5 8 6 6 1 1 1 1 13 13 18 (Route.bc part1066) (Route.bc part1066))
private theorem part1068 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part30)) (Route.bc part151))
private theorem part1069 : Route 2 5 6 1 13 0 4 :=
  (Route.split 2 5 3 3 0 1 8 5 0 0 4 (Route.bc part142) (Route.bc part1068))
private theorem part1070 : Route 5 6 8 3 0 17 11 :=
  (Route.split 5 6 2 6 1 2 0 0 4 13 11 (Route.bc (Route.ab part1069)) (Route.bc part525))
private theorem part1071 : Route 5 8 12 4 1 24 16 :=
  (Route.split 5 8 6 6 1 3 1 0 13 11 16 (Route.bc part1066) (Route.bc part1070))
private theorem part1072 : Route 5 8 24 6 3 50 14 :=
  (Route.split 5 8 12 12 2 4 2 1 26 24 14 part1067 part1071)
private theorem part1073 : Route 2 6 6 0 21 0 5 :=
  (Route.bc (Route.split 2 6 3 3 0 0 9 12 3 2 0 (Route.bc part271) (Route.bc part746)))
private theorem part1074 : Route 4 6 6 0 21 0 10 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 0 0 5 5 21 (Route.bc (Route.ab part1073)) (Route.bc (Route.ab part1073)))))
private theorem part1075 : Route 6 6 8 0 0 20 21 :=
  (Route.split 6 6 4 4 0 0 0 0 10 10 21 (Route.bc (Route.ab part1074)) (Route.bc (Route.ab part1074)))
private theorem part1076 : Route 6 8 12 1 2 39 19 :=
  (Route.split 6 8 6 6 0 1 0 2 21 18 19 (Route.bc part1075) (Route.bc part742))
private theorem part1077 : Route 6 8 12 2 4 36 18 :=
  (Route.split 6 8 6 6 1 1 2 2 18 18 18 (Route.bc part742) (Route.bc part742))
private theorem part1078 : Route 6 8 24 3 6 75 17 :=
  (Route.split 6 8 12 12 1 2 2 4 39 36 17 part1076 part1077)
private theorem part1079 : Route 8 11 24 9 125 0 31 :=
  (Route.bc (Route.split 8 24 5 6 6 3 50 75 14 17 0 (Route.bc (Route.ab part1072)) (Route.bc (Route.ab part1078))))
private theorem part1080 : Route 11 15 24 17 0 117 58 :=
  (Route.bc (Route.split 11 24 7 8 8 9 0 0 27 31 117 (Route.bc (Route.ab part1065)) (Route.bc (Route.ab part1079))))
private theorem part1081 : Route 11 24 27 33 0 101 101 :=
  (Route.split 11 24 12 15 16 17 0 0 43 58 101 (Route.bc part1064) (Route.bc part1080))
private theorem part1082 : Route 11 24 54 67 0 201 67 :=
  (Route.split 11 24 27 27 34 33 0 0 100 101 67 part1063 part1081)
private theorem part1083 : Route 11 24 108 134 0 402 0 :=
  (Route.split 11 24 54 54 67 67 0 0 201 201 0 part1082 part1082)
private theorem part1084 : Route 11 48 108 268 0 268 0 :=
  (Route.bc (Route.split 11 108 24 24 134 134 0 0 0 0 268 (Route.bc part1083) (Route.bc part1083)))
private theorem part1085 : Route 11 96 108 536 0 0 0 :=
  (Route.bc (Route.split 11 108 48 48 268 268 0 0 0 0 0 (Route.bc part1084) (Route.bc part1084)))
theorem route_11_96_108 : Route 11 96 108 536 0 0 0 := part1085
private theorem part1086 : Route 1 3 11 0 18 5 0 :=
  (Route.split 1 3 5 6 0 0 9 9 2 3 0 part249 part27)
private theorem part1087 : Route 2 3 11 0 18 10 0 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 5 5 0 0 18 (Route.bc (Route.ab part1086)) (Route.bc (Route.ab part1086)))))
private theorem part1088 : Route 3 4 11 0 20 18 0 :=
  (Route.bc (Route.split 3 11 2 2 0 0 10 10 0 0 18 (Route.bc (Route.ab part1087)) (Route.bc (Route.ab part1087))))
private theorem part1089 : Route 4 6 11 0 36 20 0 :=
  (Route.bc (Route.split 4 11 3 3 0 0 18 18 0 0 20 (Route.bc (Route.ab part1088)) (Route.bc (Route.ab part1088))))
private theorem part1090 : Route 4 11 13 1 75 0 19 :=
  (Route.split 4 11 6 7 0 1 36 39 0 0 19 (Route.bc part1089) (Route.bc part1024))
private theorem part1091 : Route 9 11 13 2 74 0 43 :=
  (Route.split 9 11 6 7 1 1 34 40 0 0 43 (Route.bc (Route.ab part671)) (Route.bc (Route.ab part695)))
private theorem part1092 : Route 11 13 13 3 0 62 73 :=
  (Route.split 11 13 4 9 1 2 0 0 19 43 73 (Route.bc (Route.ab part1090)) (Route.bc (Route.ab part1091)))
private theorem part1093 : Route 3 7 11 2 34 13 0 :=
  (Route.bc (Route.split 3 11 3 4 1 1 14 20 0 0 13 (Route.bc part203) (Route.bc part55)))
private theorem part1094 : Route 3 11 13 3 66 0 12 :=
  (Route.split 3 11 6 7 1 2 32 34 0 0 12 (Route.bc part204) (Route.bc part1093))
private theorem part1095 : Route 6 11 13 6 63 0 24 :=
  (Route.ab (Route.bc (Route.split 11 13 3 3 3 3 0 0 12 12 63 (Route.bc (Route.ab part1094)) (Route.bc (Route.ab part1094)))))
private theorem part1096 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30)))
private theorem part1097 : Route 3 4 6 1 13 1 3 :=
  (Route.split 3 4 2 4 0 1 4 9 1 0 3 (Route.bc (Route.ab part1096)) part53)
private theorem part1098 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part121))))
private theorem part1099 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part973)) (Route.bc (Route.ab part1098))))
private theorem part1100 : Route 4 4 6 0 1 14 6 :=
  (Route.split 4 4 2 4 0 0 0 1 5 9 6 (Route.bc (Route.ab part973)) (Route.bc part1099))
private theorem part1101 : Route 4 6 7 1 2 9 13 :=
  (Route.split 4 6 3 4 1 0 1 1 3 6 13 (Route.bc (Route.ab part1097)) (Route.bc part1100))
private theorem part1102 : Route 3 4 7 0 10 3 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 5 5 3 3 3 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part469))))
private theorem part1103 : Route 4 7 7 1 3 9 15 :=
  (Route.bc (Route.split 4 7 3 4 0 1 3 0 6 9 9 (Route.bc (Route.ab part1102)) (Route.bc part1007)))
private theorem part1104 : Route 4 7 13 2 5 28 8 :=
  (Route.split 4 7 6 7 1 1 2 3 13 15 8 (Route.bc part1101) (Route.bc part1103))
private theorem part1105 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part120))))
private theorem part1106 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part973)) part974)
private theorem part1107 : Route 4 7 7 1 24 1 11 :=
  (Route.bc (Route.split 4 7 3 4 0 1 9 15 6 5 1 (Route.bc (Route.ab part1105)) (Route.bc (Route.ab part1106))))
private theorem part1108 : Route 4 5 7 2 13 12 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 6 6 0 0 13 (Route.bc (Route.ab part979)) (Route.bc (Route.ab part979)))))
private theorem part1109 : Route 5 7 7 3 22 0 12 :=
  (Route.split 5 7 3 4 1 2 10 12 0 0 12 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part1108)))
private theorem part1110 : Route 7 7 9 4 1 23 21 :=
  (Route.split 7 7 4 5 1 3 1 0 11 12 21 (Route.bc (Route.ab part1107)) (Route.bc (Route.ab part1109)))
private theorem part1111 : Route 7 7 13 5 2 34 20 :=
  (Route.split 7 7 4 9 1 4 1 1 11 23 20 (Route.bc (Route.ab part1107)) part1110)
private theorem part1112 : Route 7 11 13 7 62 0 28 :=
  (Route.bc (Route.split 7 13 4 7 2 5 28 34 8 20 0 (Route.bc (Route.ab part1104)) (Route.bc (Route.ab part1111))))
private theorem part1113 : Route 11 13 13 13 0 52 56 :=
  (Route.split 11 13 6 7 6 7 0 0 24 28 56 (Route.bc (Route.ab part1095)) (Route.bc (Route.ab part1112)))
private theorem part1114 : Route 11 13 26 16 0 129 49 :=
  (Route.split 11 13 13 13 3 13 0 0 73 56 49 (Route.bc part1092) (Route.bc part1113))
private theorem part1115 : Route 11 26 27 36 0 98 109 :=
  (Route.split 11 26 13 14 16 20 0 0 49 49 109 (Route.bc part1114) (Route.bc part1056))
private theorem part1116 : Route 11 27 52 72 0 218 62 :=
  (Route.split 11 27 26 26 36 36 0 0 109 109 62 (Route.bc part1115) (Route.bc part1115))
private theorem part1117 : Route 11 27 97 134 0 407 0 :=
  (Route.split 11 27 45 52 62 72 0 0 189 218 0 part992 part1116)
private theorem part1118 : Route 11 54 97 268 0 273 0 :=
  (Route.bc (Route.split 11 97 27 27 134 134 0 0 0 0 273 (Route.bc part1117) (Route.bc part1117)))
private theorem part1119 : Route 11 24 28 34 0 105 100 :=
  (Route.bc (Route.split 11 28 12 12 17 17 0 0 50 50 105 (Route.bc part860) (Route.bc part860)))
private theorem part1120 : Route 11 28 48 68 0 200 71 :=
  (Route.split 11 28 24 24 34 34 0 0 100 100 71 (Route.bc part1119) (Route.bc part1119))
private theorem part1121 : Route 6 11 14 6 62 0 27 :=
  (Route.split 6 11 7 7 3 3 31 31 0 0 27 (Route.bc part622) (Route.bc part622))
private theorem part1122 : Route 2 6 11 0 33 11 0 :=
  (Route.split 2 6 5 6 0 0 15 18 5 6 0 (Route.bc part456) (Route.bc part710))
private theorem part1123 : Route 5 6 11 1 32 25 0 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 0 1 11 14 0 0 32 (Route.bc (Route.ab part1122)) (Route.bc (Route.ab part204)))))
private theorem part1124 : Route 6 8 11 2 39 31 0 :=
  (Route.bc (Route.split 6 11 3 5 1 1 14 25 0 0 31 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part1123))))
private theorem part1125 : Route 6 11 14 4 67 0 29 :=
  (Route.split 6 11 6 8 2 2 28 39 0 0 29 (Route.bc part653) (Route.bc part1124))
private theorem part1126 : Route 6 11 28 10 129 0 23 :=
  (Route.split 6 11 14 14 6 4 62 67 0 0 23 part1121 part1125)
private theorem part1127 : Route 11 12 28 20 0 119 46 :=
  (Route.bc (Route.split 11 28 6 6 10 10 0 0 23 23 119 (Route.bc (Route.ab part1126)) (Route.bc (Route.ab part1126))))
private theorem part1128 : Route 7 9 11 2 43 38 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 4 1 1 16 22 0 0 43 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part694)))))
private theorem part1129 : Route 7 11 18 4 86 0 36 :=
  (Route.split 7 11 9 9 2 2 43 43 0 0 36 (Route.bc part1128) (Route.bc part1128))
private theorem part1130 : Route 7 11 28 7 132 0 33 :=
  (Route.split 7 11 10 18 3 4 46 86 0 0 33 (Route.bc part1039) part1129)
private theorem part1131 : Route 11 13 28 17 0 122 56 :=
  (Route.bc (Route.split 11 28 6 7 10 7 0 0 23 33 122 (Route.bc (Route.ab part1126)) (Route.bc (Route.ab part1130))))
private theorem part1132 : Route 11 25 28 37 0 102 102 :=
  (Route.bc (Route.split 11 28 12 13 20 17 0 0 46 56 102 (Route.bc part1127) (Route.bc part1131)))
private theorem part1133 : Route 11 28 49 71 0 202 68 :=
  (Route.split 11 28 24 25 34 37 0 0 100 102 68 (Route.bc part1119) (Route.bc part1132))
private theorem part1134 : Route 11 28 97 139 0 402 0 :=
  (Route.split 11 28 48 49 68 71 0 0 200 202 0 part1120 part1133)
private theorem part1135 : Route 11 55 97 273 0 268 0 :=
  (Route.bc (Route.split 11 97 27 28 134 139 0 0 0 0 268 (Route.bc part1117) (Route.bc part1134)))
private theorem part1136 : Route 11 97 109 541 0 0 0 :=
  (Route.split 11 97 54 55 268 273 0 0 0 0 0 (Route.bc part1118) (Route.bc part1135))
theorem route_11_97_109 : Route 11 97 109 541 0 0 0 := part1136

end RectangularH3.SplitRoute26
