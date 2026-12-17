import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part2 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part3 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part2 (Route.ab part2))
private theorem part4 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part3) (Route.bc part3)))
private theorem part5 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc part4) (Route.bc part4)))
private theorem part6 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part7 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6))))
private theorem part8 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part9 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 2 3 4 3 0 part7 part8)
private theorem part10 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part11 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab (Route.bc part10))))
private theorem part12 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part13 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part12)
private theorem part14 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part13) (Route.bc part1))
private theorem part15 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part10)))
private theorem part16 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 1 0 1 1 1 2 0 (Route.bc (Route.ab part15)) (Route.bc part11))
private theorem part17 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 2 2 1 3 0 (Route.ab (Route.bc part11)) part16)
private theorem part18 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab part9)) (Route.bc part17)))
private theorem part19 : Route 3 4 6 1 11 7 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 3 4 0 0 11 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part18)))))
private theorem part20 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part10)
private theorem part21 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part20)) (Route.bc part8))
private theorem part22 : Route 2 3 6 0 6 6 1 :=
  (Route.split 2 3 3 3 0 0 3 3 3 3 1 (Route.bc part21) (Route.bc part21))
private theorem part23 : Route 3 4 6 0 12 6 2 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 1 1 6 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 4 6 6 1 13 2 11 :=
  (Route.split 4 6 3 3 1 0 7 6 0 2 11 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part23)))
private theorem part25 : Route 2 3 6 0 6 2 3 :=
  (Route.split 2 3 3 3 0 0 3 3 1 1 3 part21 part21)
private theorem part26 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part14)
private theorem part27 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part26)) (Route.bc part8))
private theorem part28 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part21 part27)
private theorem part29 : Route 2 6 6 1 12 1 5 :=
  (Route.bc (Route.split 2 6 3 3 0 1 6 6 3 2 1 (Route.bc part25) (Route.bc part28)))
private theorem part30 : Route 4 6 6 2 11 2 10 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 1 1 5 5 11 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part29)))))
private theorem part31 : Route 4 6 12 3 24 4 9 :=
  (Route.split 4 6 6 6 1 2 13 11 2 2 9 part24 part30)
private theorem part32 : Route 6 8 12 6 8 21 18 :=
  (Route.bc (Route.split 6 12 4 4 3 3 4 4 9 9 21 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31))))
private theorem part33 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part34 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part10)) (Route.ab part15))
private theorem part35 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part33)) (Route.bc part34))
private theorem part36 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part7)) part35)
private theorem part37 : Route 2 5 6 2 14 2 0 :=
  (Route.split 2 5 3 3 1 1 7 7 1 1 0 (Route.bc part36) (Route.bc part36))
private theorem part38 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc part9) (Route.bc part9)))
private theorem part39 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part33))
private theorem part40 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part39)))))
private theorem part41 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part21)))
private theorem part42 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part6))
private theorem part43 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42)))))
private theorem part44 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part42)) (Route.bc (Route.ab (Route.bc part42))))))
private theorem part45 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part44)))
private theorem part46 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part45)))
private theorem part47 : Route 4 5 6 0 16 10 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 7 9 0 1 10 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part46))))
private theorem part48 : Route 5 6 6 2 12 1 14 :=
  (Route.split 5 6 2 4 2 0 2 10 0 1 14 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part47)))
private theorem part49 : Route 6 6 9 3 3 25 11 :=
  (Route.split 6 6 4 5 1 2 2 1 11 14 11 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part48)))
private theorem part50 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc part41) (Route.bc part41))
private theorem part51 : Route 3 4 5 2 2 6 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 1 1 1 1 6 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part36))))
private theorem part52 : Route 3 5 6 3 3 3 5 :=
  (Route.split 3 5 2 4 1 2 1 2 1 2 5 (Route.bc (Route.ab part36)) (Route.bc part51))
private theorem part53 : Route 3 6 9 3 5 12 3 :=
  (Route.split 3 6 4 5 0 3 2 3 7 5 3 (Route.bc part50) (Route.bc part52))
private theorem part54 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part55 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part54)
private theorem part56 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part55)
private theorem part57 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part56) (Route.bc (Route.ab part2))))
private theorem part58 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part6) (Route.bc part57))
private theorem part59 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part8) (Route.bc part8))
private theorem part60 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part59))))
private theorem part61 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21)))
private theorem part62 : Route 3 4 6 0 3 7 6 :=
  (Route.split 3 4 3 3 0 0 1 2 4 3 6 (Route.bc part60) (Route.bc part61))
private theorem part63 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part39)) (Route.bc (Route.ab (Route.bc part39))))))
private theorem part64 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part7)) part63)
private theorem part65 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part8) part27)
private theorem part66 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part65))))
private theorem part67 : Route 3 5 6 1 4 6 6 :=
  (Route.split 3 5 2 4 0 1 2 2 2 4 6 (Route.bc (Route.ab part64)) (Route.bc part66))
private theorem part68 : Route 3 6 9 1 7 12 6 :=
  (Route.split 3 6 4 5 0 1 3 4 6 6 6 (Route.bc part62) (Route.bc part67))
private theorem part69 : Route 6 6 9 4 4 24 9 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 1 12 12 3 6 4 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part68)))))
private theorem part70 : Route 6 9 12 7 7 20 21 :=
  (Route.split 6 9 6 6 3 4 3 4 11 9 21 (Route.bc part49) (Route.bc part69))
private theorem part71 : Route 6 12 17 13 15 39 14 :=
  (Route.split 6 12 8 9 6 7 8 7 18 21 14 (Route.bc part32) (Route.bc part70))
private theorem part72 : Route 6 17 24 26 30 28 26 :=
  (Route.split 6 17 12 12 13 13 15 15 14 14 26 (Route.bc part71) (Route.bc part71))
private theorem part73 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part7)) (Route.bc part34))
private theorem part74 : Route 3 4 4 2 2 2 4 :=
  (Route.split 3 4 2 2 1 1 1 1 1 1 4 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part73)))
private theorem part75 : Route 3 4 6 3 3 3 3 :=
  (Route.split 3 4 2 4 1 2 1 2 1 2 3 (Route.bc (Route.ab part73)) part74)
private theorem part76 : Route 3 6 8 3 5 10 3 :=
  (Route.split 3 6 4 4 0 3 2 3 7 3 3 (Route.bc part50) (Route.bc part75))
private theorem part77 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 2 1 6 7 3 part61 part41)
private theorem part78 : Route 3 6 8 0 6 13 6 :=
  (Route.bc (Route.split 3 8 3 3 0 0 3 3 3 3 13 (Route.bc part77) (Route.bc part77)))
private theorem part79 : Route 3 8 12 3 11 9 10 :=
  (Route.split 3 8 6 6 3 0 5 6 3 6 10 (Route.bc part76) (Route.bc part78))
private theorem part80 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part10)) part11)
private theorem part81 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part80 part80)
private theorem part82 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part26))))
private theorem part83 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part80 part82)
private theorem part84 : Route 2 2 12 1 3 8 1 :=
  (Route.split 2 2 6 6 0 1 2 1 4 4 1 part81 part83)
private theorem part85 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20))))
private theorem part86 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part80 part85)
private theorem part87 : Route 2 2 12 0 3 9 2 :=
  (Route.split 2 2 6 6 0 0 1 2 5 4 2 part86 part81)
private theorem part88 : Route 2 4 12 1 6 8 3 :=
  (Route.bc (Route.split 2 12 2 2 1 0 3 3 1 2 8 (Route.bc part84) (Route.bc part87)))
private theorem part89 : Route 4 4 12 2 5 16 6 :=
  (Route.ab (Route.bc (Route.split 4 12 2 2 1 1 8 8 3 3 5 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part88)))))
private theorem part90 : Route 4 8 12 4 10 14 12 :=
  (Route.bc (Route.split 4 12 4 4 2 2 5 5 6 6 14 (Route.bc part89) (Route.bc part89)))
private theorem part91 : Route 7 8 12 7 7 23 22 :=
  (Route.ab (Route.bc (Route.split 8 12 3 4 3 4 9 14 10 12 7 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part90)))))
private theorem part92 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part59 part59)
private theorem part93 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part82) (Route.bc part8))
private theorem part94 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part33) (Route.bc part33))
private theorem part95 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94)))))
private theorem part96 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part95))))
private theorem part97 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part80) (Route.bc (Route.ab part7)))
private theorem part98 : Route 3 4 4 0 4 4 5 :=
  (Route.split 3 4 2 2 0 0 2 2 2 2 5 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part97)))
private theorem part99 : Route 3 4 8 1 5 11 3 :=
  (Route.split 3 4 4 4 1 0 1 4 6 5 3 (Route.bc part96) (Route.bc part98))
private theorem part100 : Route 3 6 8 1 5 11 6 :=
  (Route.bc (Route.split 3 8 2 4 0 1 0 5 3 3 11 (Route.bc (Route.ab part92)) (Route.bc part99)))
private theorem part101 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part21))))
private theorem part102 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part54)) part1)
private theorem part103 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part102) (Route.bc part2)))
private theorem part104 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part2) (Route.bc part103))
private theorem part105 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part27))))
private theorem part106 : Route 3 3 6 1 1 6 4 :=
  (Route.split 3 3 3 3 0 1 1 0 3 3 4 part101 part105)
private theorem part107 : Route 3 6 8 2 5 10 5 :=
  (Route.split 3 6 3 5 1 1 1 4 4 6 5 (Route.bc part106) (Route.bc part67))
private theorem part108 : Route 3 8 12 3 10 11 9 :=
  (Route.split 3 8 6 6 1 2 5 5 6 5 9 (Route.bc part100) (Route.bc part107))
private theorem part109 : Route 2 2 12 0 4 8 2 :=
  (Route.split 2 2 6 6 0 0 2 2 4 4 2 part81 part81)
private theorem part110 : Route 2 4 12 1 16 3 3 :=
  (Route.bc (Route.split 2 12 2 2 0 1 8 8 2 1 3 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part84))))
private theorem part111 : Route 4 4 12 2 6 15 6 :=
  (Route.bc (Route.split 4 12 2 2 1 1 3 3 3 3 15 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part110))))
private theorem part112 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part113 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part112 part1)
private theorem part114 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part113) (Route.bc part113)))
private theorem part115 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part114)))))
private theorem part116 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part11 part15)
private theorem part117 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part116)))
private theorem part118 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part112) (Route.bc part112))
private theorem part119 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part118)) part8)
private theorem part120 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part119) (Route.bc part119))
private theorem part121 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10)))
private theorem part122 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part121 part11)
private theorem part123 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part122))))
private theorem part124 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part123))))
private theorem part125 : Route 4 4 6 1 2 7 8 :=
  (Route.split 4 4 2 4 1 0 1 1 1 6 8 (Route.bc (Route.ab part117)) part124)
private theorem part126 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 4 2 1 1 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part83))))
private theorem part127 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part119) part120)
private theorem part128 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 3 5 8 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part127))))
private theorem part129 : Route 4 4 12 2 3 15 7 :=
  (Route.split 4 4 6 6 1 1 2 1 7 8 7 part125 part128)
private theorem part130 : Route 4 8 12 4 9 13 13 :=
  (Route.bc (Route.split 4 12 4 4 2 2 6 3 6 7 13 (Route.bc part111) (Route.bc part129)))
private theorem part131 : Route 7 8 12 7 6 24 22 :=
  (Route.ab (Route.bc (Route.split 8 12 3 4 3 4 11 13 9 13 6 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part130)))))
private theorem part132 : Route 7 8 24 14 13 47 15 :=
  (Route.split 7 8 12 12 7 7 7 6 23 24 15 part91 part131)
private theorem part133 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part113) (Route.bc part114)))
private theorem part134 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part80) (Route.bc part34))
private theorem part135 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part134)))))
private theorem part136 : Route 3 4 6 1 3 4 6 :=
  (Route.split 3 4 3 3 0 1 1 2 3 1 6 (Route.bc part41) (Route.bc part135))
private theorem part137 : Route 3 4 12 1 5 10 6 :=
  (Route.split 3 4 6 6 0 1 2 3 6 4 6 part50 part136)
private theorem part138 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part21)) (Route.bc part101))
private theorem part139 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part36)) (Route.bc part138))
private theorem part140 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part80)) part44)
private theorem part141 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 3 1 1 1 7 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part36))))
private theorem part142 : Route 3 5 7 1 6 5 7 :=
  (Route.split 3 5 3 4 0 1 2 4 3 2 7 (Route.bc part138) (Route.bc part141))
private theorem part143 : Route 3 5 12 2 9 9 6 :=
  (Route.split 3 5 5 7 1 1 3 6 4 5 6 part139 part142)
private theorem part144 : Route 3 9 12 3 14 8 12 :=
  (Route.bc (Route.split 3 12 4 5 1 2 5 9 6 6 8 (Route.bc part137) (Route.bc part143)))
private theorem part145 : Route 4 4 6 2 2 7 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 1 1 3 3 7 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part126))))
private theorem part146 : Route 4 4 12 4 4 14 4 :=
  (Route.split 4 4 6 6 2 2 2 2 7 7 4 part145 part145)
private theorem part147 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part85)))
private theorem part148 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part73)))
private theorem part149 : Route 4 4 5 1 2 9 5 :=
  (Route.split 4 4 2 3 0 1 1 1 4 5 5 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part148)))
private theorem part150 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part122 part122)
private theorem part151 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part85) (Route.bc part82))
private theorem part152 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part85) (Route.bc part8))
private theorem part153 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 4 4 1 0 0 3 3 2 2 part151 part152)
private theorem part154 : Route 2 5 8 1 5 5 4 :=
  (Route.bc (Route.split 2 8 2 3 0 1 2 3 2 2 5 (Route.bc part150) (Route.bc part153)))
private theorem part155 : Route 4 5 8 2 4 10 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 1 5 5 4 4 4 (Route.bc (Route.ab part154)) (Route.bc (Route.ab part154)))))
private theorem part156 : Route 4 5 12 3 6 15 7 :=
  (Route.split 4 5 4 8 1 2 2 4 5 10 7 (Route.bc part149) part155)
private theorem part157 : Route 4 9 12 7 10 11 11 :=
  (Route.bc (Route.split 4 12 4 5 4 3 4 6 4 7 11 (Route.bc part146) (Route.bc part156)))
private theorem part158 : Route 7 9 12 10 7 19 23 :=
  (Route.ab (Route.bc (Route.split 9 12 3 4 3 7 8 11 12 11 7 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part157)))))
private theorem part159 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part101 part101)
private theorem part160 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part112)
private theorem part161 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part160) (Route.bc part160)))
private theorem part162 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part160) (Route.bc part161))
private theorem part163 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part162)) (Route.bc (Route.ab (Route.bc part162))))))
private theorem part164 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part163)))
private theorem part165 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part20) (Route.bc part20))
private theorem part166 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part73))))
private theorem part167 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part164) (Route.bc part166))
private theorem part168 : Route 3 6 7 1 15 10 1 :=
  (Route.split 3 6 3 4 0 1 6 9 5 5 1 (Route.bc (Route.ab part159)) (Route.bc part167))
private theorem part169 : Route 6 6 7 2 14 20 2 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 1 1 10 10 1 1 14 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part168)))))
private theorem part170 : Route 6 7 9 3 30 3 13 :=
  (Route.split 6 7 3 6 1 2 10 20 1 2 13 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part169)))
private theorem part171 : Route 7 9 12 6 6 26 27 :=
  (Route.split 7 9 6 6 3 3 3 3 13 13 27 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part170)))
private theorem part172 : Route 7 9 24 16 13 45 17 :=
  (Route.split 7 9 12 12 10 6 7 6 19 26 17 part158 part171)
private theorem part173 : Route 7 17 24 30 26 31 32 :=
  (Route.bc (Route.split 7 24 8 9 14 16 13 13 15 17 31 (Route.bc part132) (Route.bc part172)))
private theorem part174 : Route 13 17 24 56 0 59 58 :=
  (Route.ab (Route.bc (Route.split 17 24 6 7 26 30 28 31 26 32 0 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part173)))))
private theorem part175 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 2 4 0 1 4 5 0 1 1 (Route.bc (Route.ab part7)) part73)
private theorem part176 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part63 part43)
private theorem part177 : Route 2 6 6 1 18 1 3 :=
  (Route.bc (Route.split 2 6 3 3 1 0 9 9 1 2 1 (Route.bc part175) (Route.bc part176)))
private theorem part178 : Route 2 6 6 1 18 0 4 :=
  (Route.split 2 6 2 4 0 1 7 11 0 0 4 (Route.bc (Route.ab part9)) (Route.bc part18))
private theorem part179 : Route 4 6 6 2 17 1 7 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 0 1 4 3 17 (Route.bc (Route.ab part178)) (Route.bc (Route.ab part177)))))
private theorem part180 : Route 6 6 6 3 2 10 16 :=
  (Route.split 6 6 2 4 1 2 1 1 3 7 16 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part179)))
private theorem part181 : Route 6 6 10 5 4 26 8 :=
  (Route.split 6 6 4 6 2 3 2 2 10 16 8 (Route.bc (Route.ab part30)) (Route.bc part180))
private theorem part182 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part21) (Route.bc part27))
private theorem part183 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part44)))
private theorem part184 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 5 2 3 6 1 (Route.bc (Route.ab (Route.bc part101))) (Route.bc (Route.ab part183)))
private theorem part185 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part184))))
private theorem part186 : Route 5 6 6 2 12 2 13 :=
  (Route.split 5 6 3 3 1 1 6 6 1 1 13 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part185)))
private theorem part187 : Route 6 6 10 4 3 27 10 :=
  (Route.split 6 6 5 5 2 2 1 2 14 13 10 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part186)))
private theorem part188 : Route 6 10 12 9 7 18 22 :=
  (Route.split 6 10 6 6 5 4 4 3 8 10 22 (Route.bc part181) (Route.bc part187))
private theorem part189 : Route 6 12 18 15 15 40 12 :=
  (Route.split 6 12 8 10 6 9 8 7 18 22 12 (Route.bc part32) (Route.bc part188))
private theorem part190 : Route 2 3 10 1 14 3 1 :=
  (Route.split 2 3 5 5 1 0 7 7 1 2 1 part36 part64)
private theorem part191 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part73)))
private theorem part192 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part8) part59)
private theorem part193 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part176))))
private theorem part194 : Route 3 4 10 1 3 14 4 :=
  (Route.split 3 4 4 6 1 0 1 2 5 9 4 (Route.bc part191) part193)
private theorem part195 : Route 3 6 10 2 6 13 5 :=
  (Route.bc (Route.split 3 10 2 4 1 1 3 3 1 4 13 (Route.bc (Route.ab part190)) (Route.bc part194)))
private theorem part196 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part11) (Route.bc part11))
private theorem part197 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part196))))
private theorem part198 : Route 2 4 5 0 11 2 2 :=
  (Route.split 2 4 2 3 0 0 4 7 1 1 2 (Route.bc (Route.ab part196)) (Route.bc part197))
private theorem part199 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part148)))
private theorem part200 : Route 4 5 6 1 3 7 10 :=
  (Route.split 4 5 2 4 0 1 2 1 2 5 10 (Route.bc (Route.ab part198)) (Route.bc part199))
private theorem part201 : Route 4 6 10 2 6 20 6 :=
  (Route.split 4 6 5 5 1 1 3 3 10 10 6 (Route.bc part200) (Route.bc part200))
private theorem part202 : Route 6 7 10 4 33 4 11 :=
  (Route.bc (Route.split 6 10 3 4 2 2 13 20 5 6 4 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part201))))
private theorem part203 : Route 7 10 12 8 8 22 29 :=
  (Route.split 7 10 6 6 4 4 4 4 11 11 29 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part202)))
private theorem part204 : Route 7 12 18 15 15 51 15 :=
  (Route.split 7 12 8 10 7 8 7 8 22 29 15 (Route.bc part91) (Route.bc part203))
private theorem part205 : Route 12 13 18 30 91 0 27 :=
  (Route.bc (Route.split 12 18 6 7 15 15 40 51 12 15 0 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part204))))
private theorem part206 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part12 part54)
private theorem part207 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part206)
private theorem part208 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part207) (Route.bc part2)))
private theorem part209 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part208))
private theorem part210 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 1 2 2 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part39)))))
private theorem part211 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 1 0 0 1 3 3 2 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part21)))
private theorem part212 : Route 3 4 6 1 2 5 6 :=
  (Route.split 3 4 3 3 1 0 1 1 2 3 6 (Route.bc part211) (Route.bc part41))
private theorem part213 : Route 4 6 7 2 12 14 1 :=
  (Route.split 4 6 3 4 1 1 5 7 6 8 1 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part125)))
private theorem part214 : Route 4 6 13 3 25 25 0 :=
  (Route.split 4 6 6 7 1 2 13 12 11 14 0 (Route.bc part24) part213)
private theorem part215 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part82)))
private theorem part216 : Route 2 3 7 1 7 6 0 :=
  (Route.split 2 3 3 4 0 1 3 4 3 3 0 (Route.bc part21) part215)
private theorem part217 : Route 2 3 13 1 13 12 0 :=
  (Route.split 2 3 6 7 0 1 6 7 6 6 0 part22 part216)
private theorem part218 : Route 3 4 13 2 24 12 0 :=
  (Route.bc (Route.split 3 13 2 2 1 1 12 12 0 0 12 (Route.bc (Route.ab part217)) (Route.bc (Route.ab part217))))
private theorem part219 : Route 4 6 13 4 24 22 0 :=
  (Route.bc (Route.split 4 13 3 3 2 2 12 12 0 0 22 (Route.bc (Route.ab part218)) (Route.bc (Route.ab part218))))
private theorem part220 : Route 6 8 13 7 47 21 0 :=
  (Route.bc (Route.split 6 13 4 4 3 4 25 22 0 0 21 (Route.bc (Route.ab part214)) (Route.bc (Route.ab part219))))
private theorem part221 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part10 part10)
private theorem part222 : Route 1 4 4 0 8 0 2 :=
  (Route.bc (Route.split 1 4 2 2 0 0 4 4 1 1 0 (Route.bc part221) (Route.bc part221)))
private theorem part223 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part11) (Route.ab (Route.bc part11)))
private theorem part224 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part223) (Route.bc (Route.ab part119)))
private theorem part225 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part222)) (Route.bc (Route.ab part224)))))
private theorem part226 : Route 3 4 7 0 15 8 1 :=
  (Route.split 3 4 3 4 0 0 7 8 3 5 1 (Route.bc (Route.ab part41)) (Route.bc part225))
private theorem part227 : Route 3 4 13 1 26 15 0 :=
  (Route.split 3 4 6 7 1 0 11 15 7 8 0 part19 part226)
private theorem part228 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part54) part54)
private theorem part229 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part228)
private theorem part230 : Route 1 2 3 1 2 0 1 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 1 0 1 0 (Route.bc (Route.ab part207)) (Route.bc part229)))
private theorem part231 : Route 2 2 3 1 0 2 2 :=
  (Route.bc (Route.split 2 3 1 1 1 0 0 0 1 1 2 (Route.bc (Route.ab part230)) (Route.bc (Route.ab part20))))
private theorem part232 : Route 2 3 4 1 4 4 0 :=
  (Route.split 2 3 2 2 1 0 2 2 2 2 0 (Route.bc (Route.ab part231)) (Route.bc (Route.ab part80)))
private theorem part233 : Route 2 3 7 1 7 7 0 :=
  (Route.split 2 3 3 4 0 1 3 4 3 4 0 (Route.bc part21) part232)
private theorem part234 : Route 2 3 13 1 13 13 0 :=
  (Route.split 2 3 6 7 0 1 6 7 6 7 0 part22 part233)
private theorem part235 : Route 3 4 13 2 25 12 0 :=
  (Route.bc (Route.split 3 13 2 2 1 1 13 12 0 0 12 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part217))))
private theorem part236 : Route 4 6 13 3 27 24 0 :=
  (Route.bc (Route.split 4 13 3 3 1 2 15 12 0 0 24 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part235))))
private theorem part237 : Route 6 8 13 6 48 24 0 :=
  (Route.bc (Route.split 6 13 4 4 3 3 24 24 0 0 24 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part236))))
private theorem part238 : Route 8 12 13 13 45 41 0 :=
  (Route.bc (Route.split 8 13 6 6 7 6 21 24 0 0 41 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part237))))
private theorem part239 : Route 6 6 10 4 4 26 10 :=
  (Route.split 6 6 5 5 2 2 2 2 13 13 10 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part186)))
private theorem part240 : Route 6 10 13 8 59 21 0 :=
  (Route.split 6 10 6 7 4 4 26 33 10 11 0 (Route.bc (Route.ab part239)) (Route.bc part202))
private theorem part241 : Route 10 12 13 16 42 51 0 :=
  (Route.bc (Route.split 10 13 6 6 8 8 21 21 0 0 51 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part240))))
private theorem part242 : Route 12 13 18 29 92 0 29 :=
  (Route.split 12 13 8 10 13 16 41 51 0 0 29 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part241)))
private theorem part243 : Route 13 18 24 59 0 56 62 :=
  (Route.split 13 18 12 12 30 29 0 0 27 29 62 (Route.bc (Route.ab part205)) (Route.bc (Route.ab part242)))
private theorem part244 : Route 13 24 35 115 0 120 0 :=
  (Route.split 13 24 17 18 56 59 0 0 58 62 0 (Route.bc part174) (Route.bc part243))
private theorem part245 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part55))
private theorem part246 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part245)) (Route.bc part11))
private theorem part247 : Route 2 3 4 0 7 1 2 :=
  (Route.split 2 3 2 2 0 0 3 4 1 0 2 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part7)))
private theorem part248 : Route 3 4 5 0 2 5 7 :=
  (Route.split 3 4 2 3 0 0 1 1 2 3 7 (Route.bc (Route.ab part247)) (Route.bc part41))
private theorem part249 : Route 3 5 9 1 5 14 4 :=
  (Route.split 3 5 4 5 0 1 2 3 7 7 4 (Route.bc part248) (Route.bc part139))
private theorem part250 : Route 3 4 7 1 2 6 6 :=
  (Route.split 3 4 3 4 0 1 1 1 3 3 6 (Route.bc part41) part96)
private theorem part251 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part21 part93)
private theorem part252 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part93))))
private theorem part253 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part101 part252)
private theorem part254 : Route 3 5 7 2 4 5 6 :=
  (Route.bc (Route.split 3 7 2 3 1 1 2 2 2 4 5 (Route.bc (Route.ab part251)) (Route.bc part253)))
private theorem part255 : Route 3 7 9 3 6 12 4 :=
  (Route.split 3 7 4 5 1 2 2 4 6 6 4 (Route.bc part250) (Route.bc part254))
private theorem part256 : Route 3 9 12 4 11 8 11 :=
  (Route.split 3 9 5 7 1 3 5 6 4 4 11 (Route.bc part249) (Route.bc part255))
private theorem part257 : Route 3 12 17 7 22 21 5 :=
  (Route.split 3 12 8 9 3 4 11 11 10 11 5 (Route.bc part79) (Route.bc part256))
private theorem part258 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part8) part21)
private theorem part259 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part258)) (Route.bc (Route.ab part258))))
private theorem part260 : Route 3 4 7 1 3 7 5 :=
  (Route.split 3 4 3 4 0 1 2 1 3 4 5 (Route.bc part61) part191)
private theorem part261 : Route 3 4 12 1 5 13 5 :=
  (Route.split 3 4 5 7 0 1 2 3 6 7 5 part259 part260)
private theorem part262 : Route 3 5 12 2 8 12 5 :=
  (Route.split 3 5 6 6 1 1 4 4 6 6 5 part67 part67)
private theorem part263 : Route 3 9 12 3 13 11 10 :=
  (Route.bc (Route.split 3 12 4 5 1 2 5 8 5 5 11 (Route.bc part261) (Route.bc part262)))
private theorem part264 : Route 3 12 17 6 23 19 8 :=
  (Route.split 3 12 8 9 3 3 10 13 9 10 8 (Route.bc part108) (Route.bc part263))
private theorem part265 : Route 6 12 17 13 16 40 13 :=
  (Route.ab (Route.bc (Route.split 12 17 3 3 7 6 21 19 5 8 16 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part264)))))
private theorem part266 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part80 part122)
private theorem part267 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part82 part122)
private theorem part268 : Route 2 4 7 1 10 1 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 5 5 2 1 1 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part267))))
private theorem part269 : Route 2 6 7 1 15 1 5 :=
  (Route.bc (Route.split 2 7 2 4 0 1 5 10 2 3 1 (Route.bc (Route.ab part266)) (Route.bc part268)))
private theorem part270 : Route 2 6 13 2 27 2 4 :=
  (Route.split 2 6 6 7 1 1 12 15 1 1 4 part29 part269)
private theorem part271 : Route 4 6 13 4 25 4 8 :=
  (Route.ab (Route.bc (Route.split 6 13 2 2 2 2 2 2 4 4 25 (Route.bc (Route.ab part270)) (Route.bc (Route.ab part270)))))
private theorem part272 : Route 6 8 13 8 8 21 16 :=
  (Route.bc (Route.split 6 13 4 4 4 4 4 4 8 8 21 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part271))))
private theorem part273 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part59)) part191)
private theorem part274 : Route 4 6 6 1 13 1 12 :=
  (Route.bc (Route.split 4 6 3 3 1 0 7 6 5 7 1 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part50))))
private theorem part275 : Route 6 6 9 3 2 26 11 :=
  (Route.split 6 6 4 5 1 2 1 1 12 14 11 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part48)))
private theorem part276 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part85 part122)
private theorem part277 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part276) (Route.bc part276)))
private theorem part278 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part10 part14)
private theorem part279 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part113))))
private theorem part280 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part278) (Route.bc part279))
private theorem part281 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part119)))
private theorem part282 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part281)))))
private theorem part283 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part115)))
private theorem part284 : Route 4 4 4 0 1 5 10 :=
  (Route.split 4 4 2 2 0 0 0 1 3 2 10 (Route.bc (Route.ab part281)) (Route.bc (Route.ab part283)))
private theorem part285 : Route 4 4 7 1 1 8 9 :=
  (Route.split 4 4 3 4 1 0 0 1 3 5 9 (Route.bc (Route.ab part282)) part284)
private theorem part286 : Route 4 6 7 1 14 1 13 :=
  (Route.bc (Route.split 4 7 2 4 0 1 6 8 4 9 1 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part285))))
private theorem part287 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part63))))
private theorem part288 : Route 3 3 5 0 3 7 3 :=
  (Route.split 3 3 2 3 0 0 1 2 3 4 3 (Route.bc (Route.ab part21)) (Route.bc part287))
private theorem part289 : Route 3 5 7 1 5 7 6 :=
  (Route.split 3 5 3 4 0 1 3 2 3 4 6 (Route.bc part288) (Route.bc part66))
private theorem part290 : Route 5 6 7 3 12 3 12 :=
  (Route.bc (Route.split 5 7 3 3 2 1 5 7 6 6 3 (Route.bc (Route.ab part254)) (Route.bc (Route.ab part289))))
private theorem part291 : Route 6 7 9 4 4 25 11 :=
  (Route.split 6 7 4 5 1 3 1 3 13 12 11 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part290)))
private theorem part292 : Route 6 9 13 7 6 22 22 :=
  (Route.split 6 9 6 7 3 4 2 4 11 11 22 (Route.bc part275) (Route.bc part291))
private theorem part293 : Route 6 13 17 15 14 38 14 :=
  (Route.split 6 13 8 9 8 7 8 6 16 22 14 (Route.bc part272) (Route.bc part292))
private theorem part294 : Route 6 17 25 28 30 27 25 :=
  (Route.split 6 17 12 13 13 15 16 14 13 14 25 (Route.bc part265) (Route.bc part293))
private theorem part295 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part7)))
private theorem part296 : Route 2 3 8 0 13 2 2 :=
  (Route.split 2 3 4 4 0 0 8 5 0 2 2 part295 part97)
private theorem part297 : Route 3 5 8 0 5 13 5 :=
  (Route.bc (Route.split 3 8 2 3 0 0 2 3 2 3 13 (Route.bc (Route.ab part296)) (Route.bc part77)))
private theorem part298 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part121 part80)
private theorem part299 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part15 part80)
private theorem part300 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part298) (Route.bc part299)))
private theorem part301 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part298) (Route.bc part298)))
private theorem part302 : Route 2 5 8 1 4 7 3 :=
  (Route.split 2 5 4 4 1 0 2 2 3 4 3 (Route.bc part300) (Route.bc part301))
private theorem part303 : Route 4 5 8 2 3 14 6 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 1 7 7 3 3 3 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part302)))))
private theorem part304 : Route 5 7 8 2 27 3 11 :=
  (Route.bc (Route.split 5 8 3 4 0 2 13 14 5 6 3 (Route.bc (Route.ab part297)) (Route.bc (Route.ab part303))))
private theorem part305 : Route 3 4 4 2 6 0 3 :=
  (Route.split 3 4 2 2 1 1 3 3 0 0 3 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part215)))
private theorem part306 : Route 3 4 8 2 14 1 3 :=
  (Route.split 3 4 4 4 0 2 8 6 1 0 3 part225 part305)
private theorem part307 : Route 3 7 8 2 27 1 6 :=
  (Route.bc (Route.split 3 8 3 4 0 2 13 14 3 3 1 (Route.bc (Route.ab part77)) (Route.bc part306)))
private theorem part308 : Route 7 8 8 4 4 17 25 :=
  (Route.split 7 8 3 5 2 2 1 3 6 11 25 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part304)))
private theorem part309 : Route 7 8 13 6 7 28 23 :=
  (Route.split 7 8 5 8 2 4 3 4 11 17 23 (Route.bc (Route.ab part304)) part308)
private theorem part310 : Route 7 8 25 13 13 52 16 :=
  (Route.split 7 8 12 13 7 6 6 7 24 28 16 part131 part309)
private theorem part311 : Route 3 4 12 2 2 14 4 :=
  (Route.split 3 4 6 6 1 1 1 1 7 7 4 part273 part273)
private theorem part312 : Route 3 5 6 0 3 9 6 :=
  (Route.split 3 5 2 4 0 0 1 2 3 6 6 (Route.bc (Route.ab part258)) (Route.bc part259))
private theorem part313 : Route 3 3 5 0 4 6 3 :=
  (Route.split 3 3 2 3 0 0 2 2 2 4 3 (Route.bc (Route.ab part63)) (Route.bc part287))
private theorem part314 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part27)) part287)
private theorem part315 : Route 3 5 6 1 6 6 5 :=
  (Route.split 3 5 3 3 0 1 4 2 3 3 5 (Route.bc part313) (Route.bc part314))
private theorem part316 : Route 3 5 12 1 9 15 5 :=
  (Route.split 3 5 6 6 0 1 3 6 9 6 5 part312 part315)
private theorem part317 : Route 3 9 12 3 11 13 9 :=
  (Route.bc (Route.split 3 12 4 5 2 1 2 9 4 5 13 (Route.bc part311) (Route.bc part316)))
private theorem part318 : Route 4 6 9 2 5 18 6 :=
  (Route.split 4 6 4 5 1 1 2 3 8 10 6 (Route.bc part125) (Route.bc part200))
private theorem part319 : Route 4 9 12 4 10 12 16 :=
  (Route.split 4 9 6 6 2 2 5 5 6 6 16 (Route.bc part318) (Route.bc part318))
private theorem part320 : Route 7 9 12 7 7 25 25 :=
  (Route.ab (Route.bc (Route.split 9 12 3 4 3 4 13 12 9 16 7 (Route.bc (Route.ab part317)) (Route.bc (Route.ab part319)))))
private theorem part321 : Route 3 5 6 0 4 6 8 :=
  (Route.split 3 5 3 3 0 0 2 2 3 3 8 (Route.bc part138) (Route.bc part138))
private theorem part322 : Route 3 6 9 3 7 11 3 :=
  (Route.split 3 6 4 5 3 0 3 4 3 8 3 (Route.bc part75) (Route.bc part321))
private theorem part323 : Route 2 4 6 0 4 4 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 2 2 2 2 4 (Route.bc part81) (Route.bc part81)))
private theorem part324 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part20)) (Route.bc part82))
private theorem part325 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part21 part324)
private theorem part326 : Route 2 5 6 1 5 3 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 2 3 2 2 3 (Route.bc part81) (Route.bc part325)))
private theorem part327 : Route 2 6 9 1 9 8 3 :=
  (Route.split 2 6 4 5 0 1 4 5 4 4 3 (Route.bc part323) (Route.bc part326))
private theorem part328 : Route 4 6 9 2 8 16 6 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 8 8 3 3 8 (Route.bc (Route.ab part327)) (Route.bc (Route.ab part327)))))
private theorem part329 : Route 6 7 9 5 27 5 9 :=
  (Route.bc (Route.split 6 9 3 4 3 2 11 16 3 6 5 (Route.bc (Route.ab part322)) (Route.bc (Route.ab part328))))
private theorem part330 : Route 4 4 7 2 2 9 6 :=
  (Route.bc (Route.split 4 7 2 2 1 1 1 1 3 3 9 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part268))))
private theorem part331 : Route 4 7 7 3 16 1 11 :=
  (Route.bc (Route.split 4 7 3 4 1 2 7 9 5 6 1 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part330))))
private theorem part332 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part43 part73)
private theorem part333 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part101) part41)
private theorem part334 : Route 3 5 7 1 3 11 4 :=
  (Route.bc (Route.split 3 7 2 3 1 0 1 2 1 3 11 (Route.bc (Route.ab part332)) (Route.bc part333)))
private theorem part335 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133)))))
private theorem part336 : Route 3 4 5 1 12 1 2 :=
  (Route.split 3 4 2 3 0 1 6 6 0 1 2 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part135)))
private theorem part337 : Route 2 4 5 0 13 1 2 :=
  (Route.split 2 4 2 3 0 0 6 7 0 1 2 (Route.bc (Route.ab part115)) (Route.bc part197))
private theorem part338 : Route 4 4 5 0 2 13 4 :=
  (Route.bc (Route.split 4 5 2 2 0 0 1 1 2 2 13 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part337))))
private theorem part339 : Route 4 5 7 1 3 6 12 :=
  (Route.split 4 5 3 4 1 0 1 2 2 4 12 (Route.bc (Route.ab part336)) (Route.bc part338))
private theorem part340 : Route 5 7 7 2 17 2 16 :=
  (Route.bc (Route.split 5 7 3 4 1 1 11 6 4 12 2 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part339))))
private theorem part341 : Route 7 7 9 5 3 27 14 :=
  (Route.split 7 7 4 5 3 2 1 2 11 16 14 (Route.bc (Route.ab part331)) (Route.bc (Route.ab part340)))
private theorem part342 : Route 7 9 13 10 8 23 22 :=
  (Route.split 7 9 6 7 5 5 5 3 9 14 22 (Route.bc (Route.ab part329)) (Route.bc part341))
private theorem part343 : Route 7 9 25 17 15 48 15 :=
  (Route.split 7 9 12 13 7 10 7 8 25 23 15 part320 part342)
private theorem part344 : Route 7 17 25 30 28 35 31 :=
  (Route.bc (Route.split 7 25 8 9 13 17 13 15 16 15 35 (Route.bc part310) (Route.bc part343)))
private theorem part345 : Route 13 17 25 58 0 62 56 :=
  (Route.ab (Route.bc (Route.split 17 25 6 7 28 30 27 35 25 31 0 (Route.bc (Route.ab part294)) (Route.bc (Route.ab part344)))))
private theorem part346 : Route 4 6 7 2 14 2 10 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 1 1 5 5 14 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part269)))))
private theorem part347 : Route 4 6 13 3 27 4 9 :=
  (Route.split 4 6 6 7 1 2 13 14 2 2 9 part24 part346)
private theorem part348 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part57)) (Route.bc part34)))
private theorem part349 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part348))))
private theorem part350 : Route 3 3 5 1 1 8 2 :=
  (Route.split 3 3 2 3 0 1 0 1 4 4 2 (Route.bc (Route.ab part40)) (Route.bc part349))
private theorem part351 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part152)) (Route.bc part45))
private theorem part352 : Route 3 5 7 1 4 5 8 :=
  (Route.split 3 5 3 4 1 0 1 3 2 3 8 (Route.bc part350) (Route.bc part351))
private theorem part353 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part314) (Route.bc part259))
private theorem part354 : Route 5 6 7 2 14 3 13 :=
  (Route.bc (Route.split 5 7 3 3 1 1 5 9 8 5 3 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part353))))
private theorem part355 : Route 5 6 13 4 26 5 11 :=
  (Route.split 5 6 6 7 2 2 12 14 2 3 11 part186 part354)
private theorem part356 : Route 6 9 13 7 9 23 20 :=
  (Route.bc (Route.split 6 13 4 5 3 4 4 5 9 11 23 (Route.bc (Route.ab part347)) (Route.bc (Route.ab part355))))
private theorem part357 : Route 3 7 9 2 8 11 6 :=
  (Route.split 3 7 4 5 1 1 3 5 5 6 6 (Route.bc part260) (Route.bc part289))
private theorem part358 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part80)))
private theorem part359 : Route 3 4 5 1 9 2 3 :=
  (Route.split 3 4 2 3 0 1 4 5 1 1 3 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part166)))
private theorem part360 : Route 3 4 9 2 18 2 2 :=
  (Route.split 3 4 4 5 1 1 9 9 0 2 2 part282 part359)
private theorem part361 : Route 2 4 5 1 9 2 1 :=
  (Route.split 2 4 2 3 0 1 4 5 1 1 1 (Route.bc (Route.ab part196)) (Route.bc part73))
private theorem part362 : Route 2 4 9 1 19 3 1 :=
  (Route.split 2 4 4 5 0 1 10 9 1 2 1 part283 part361)
private theorem part363 : Route 1 2 3 0 4 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 3 1 0 1 0 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part56))))
private theorem part364 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part363))))
private theorem part365 : Route 2 2 5 0 2 6 1 :=
  (Route.split 2 2 2 3 0 0 1 1 2 4 1 (Route.bc part11) part364)
private theorem part366 : Route 2 4 5 1 9 1 2 :=
  (Route.bc (Route.split 2 5 2 2 0 1 6 3 1 1 1 (Route.bc (Route.ab part365)) (Route.bc (Route.ab part299))))
private theorem part367 : Route 2 4 9 1 19 1 2 :=
  (Route.split 2 4 4 5 0 1 10 9 0 1 2 part281 part366)
private theorem part368 : Route 4 4 9 2 4 18 3 :=
  (Route.bc (Route.split 4 9 2 2 1 1 3 1 1 2 18 (Route.bc (Route.ab part362)) (Route.bc (Route.ab part367))))
private theorem part369 : Route 4 7 9 4 6 16 5 :=
  (Route.bc (Route.split 4 9 3 4 2 2 2 4 2 3 16 (Route.bc (Route.ab part360)) (Route.bc part368)))
private theorem part370 : Route 7 7 9 6 4 27 11 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 2 4 11 16 6 5 4 (Route.bc (Route.ab part357)) (Route.bc (Route.ab part369)))))
private theorem part371 : Route 7 9 13 9 7 24 24 :=
  (Route.split 7 9 6 7 3 6 3 4 13 11 24 (Route.bc (Route.ab part170)) (Route.bc part370))
private theorem part372 : Route 9 13 13 16 47 0 44 :=
  (Route.bc (Route.split 9 13 6 7 7 9 23 24 20 24 0 (Route.bc (Route.ab part356)) (Route.bc (Route.ab part371))))
private theorem part373 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part374 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part373)
private theorem part375 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part374) (Route.bc (Route.ab part56))))
private theorem part376 : Route 1 3 4 0 4 3 0 :=
  (Route.split 1 3 2 2 0 0 1 3 2 1 0 (Route.bc part375) (Route.bc part20))
private theorem part377 : Route 1 2 2 1 2 0 0 :=
  (Route.split 1 2 1 1 1 0 1 1 0 0 0 (Route.bc (Route.ab part206)) (Route.bc part1))
private theorem part378 : Route 1 2 4 1 4 0 0 :=
  (Route.split 1 2 2 2 0 1 2 2 0 0 0 part10 part377)
private theorem part379 : Route 2 3 4 1 3 4 0 :=
  (Route.bc (Route.split 2 4 1 2 1 0 0 3 0 0 4 (Route.bc (Route.ab part378)) (Route.bc part119)))
private theorem part380 : Route 3 3 4 1 3 7 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part379)))))
private theorem part381 : Route 3 4 5 1 11 1 3 :=
  (Route.split 3 4 2 3 0 1 4 7 1 0 3 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part380)))
private theorem part382 : Route 3 5 7 1 19 6 1 :=
  (Route.split 3 5 3 4 0 1 8 11 3 3 1 (Route.bc (Route.ab part138)) (Route.bc part381))
private theorem part383 : Route 3 5 13 2 33 12 0 :=
  (Route.split 3 5 6 7 1 1 14 19 6 6 0 part185 part382)
private theorem part384 : Route 3 9 13 4 57 10 0 :=
  (Route.bc (Route.split 3 13 4 5 2 2 24 33 0 0 10 (Route.bc part218) (Route.bc part383)))
private theorem part385 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part80)) (Route.bc part21))
private theorem part386 : Route 3 4 5 0 10 5 2 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 5 1 1 5 (Route.bc (Route.ab part385)) (Route.bc (Route.ab part385))))
private theorem part387 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part2)
private theorem part388 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part387))))
private theorem part389 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part20) (Route.bc part42))
private theorem part390 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part388) (Route.bc part389))
private theorem part391 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part118))))
private theorem part392 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part391) part8)
private theorem part393 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part392)) (Route.bc part140))
private theorem part394 : Route 3 5 5 0 15 1 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 2 3 15 (Route.bc (Route.ab part390)) (Route.bc (Route.ab part393)))))
private theorem part395 : Route 3 5 9 0 25 3 5 :=
  (Route.split 3 5 4 5 0 0 10 15 2 1 5 (Route.bc part386) part394)
private theorem part396 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part26))
private theorem part397 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part6) part396)
private theorem part398 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 1 2 0 0 0 8 (Route.bc (Route.ab part389)) (Route.bc (Route.ab part397)))))
private theorem part399 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part389)) (Route.bc (Route.ab part398))))
private theorem part400 : Route 3 3 8 1 9 11 0 :=
  (Route.split 3 3 3 5 0 1 5 4 3 8 0 (Route.bc (Route.ab (Route.bc part101))) part399)
private theorem part401 : Route 3 6 8 2 22 8 0 :=
  (Route.bc (Route.split 3 8 3 3 1 1 11 11 0 0 8 (Route.bc (Route.ab part400)) (Route.bc (Route.ab part400))))
private theorem part402 : Route 3 8 9 3 33 0 7 :=
  (Route.split 3 8 3 6 1 2 11 22 0 0 7 (Route.bc (Route.ab part400)) (Route.bc part401))
private theorem part403 : Route 3 9 13 3 58 12 0 :=
  (Route.split 3 9 5 8 0 3 25 33 5 7 0 (Route.bc part395) (Route.bc part402))
private theorem part404 : Route 6 9 13 7 54 22 0 :=
  (Route.ab (Route.bc (Route.split 9 13 3 3 4 3 10 12 0 0 54 (Route.bc (Route.ab part384)) (Route.bc (Route.ab part403)))))
private theorem part405 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part54 part55)
private theorem part406 : Route 1 2 3 0 1 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 0 2 (Route.bc part405) (Route.bc part2)))
private theorem part407 : Route 1 3 3 0 2 1 2 :=
  (Route.split 1 3 1 2 0 0 1 1 0 1 2 (Route.bc part2) (Route.bc part406))
private theorem part408 : Route 1 2 3 1 1 0 1 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 0 0 1 0 (Route.bc (Route.ab part207)) (Route.bc part56)))
private theorem part409 : Route 2 3 3 1 1 1 3 :=
  (Route.bc (Route.split 2 3 1 2 1 0 0 1 1 2 1 (Route.bc (Route.ab part408)) (Route.bc part80)))
private theorem part410 : Route 3 3 3 1 1 2 5 :=
  (Route.ab (Route.bc (Route.split 3 3 1 2 0 1 1 1 2 3 1 (Route.bc (Route.ab part407)) (Route.bc (Route.ab part409)))))
private theorem part411 : Route 3 3 5 1 2 8 2 :=
  (Route.split 3 3 2 3 0 1 1 1 3 5 2 (Route.bc (Route.ab part21)) (Route.bc part410))
private theorem part412 : Route 3 3 9 1 3 15 2 :=
  (Route.split 3 3 4 5 0 1 1 2 7 8 2 part41 part411)
private theorem part413 : Route 3 3 9 1 3 11 3 :=
  (Route.split 3 3 4 5 0 1 1 2 6 5 3 part60 part314)
private theorem part414 : Route 3 6 9 2 26 2 5 :=
  (Route.bc (Route.split 3 9 3 3 1 1 15 11 2 3 2 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part413))))
private theorem part415 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part54 (Route.ab part206))
private theorem part416 : Route 1 2 3 1 1 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 1 0 1 1 0 1 (Route.bc part405) (Route.bc part415)))
private theorem part417 : Route 2 2 3 1 1 2 2 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 1 1 1 (Route.bc (Route.ab part416)) (Route.bc (Route.ab part57)))))
private theorem part418 : Route 2 3 4 1 1 4 2 :=
  (Route.split 2 3 2 2 0 1 0 1 2 2 2 (Route.bc part85) (Route.bc part417))
private theorem part419 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part80) (Route.bc part80))
private theorem part420 : Route 3 4 4 1 8 1 4 :=
  (Route.bc (Route.split 3 4 2 2 1 0 4 4 2 2 1 (Route.bc (Route.ab part418)) (Route.bc (Route.ab part419))))
private theorem part421 : Route 3 4 7 1 14 7 1 :=
  (Route.split 3 4 3 4 0 1 6 8 3 4 1 (Route.bc (Route.ab part61)) (Route.bc part420))
private theorem part422 : Route 2 3 4 0 6 3 1 :=
  (Route.split 2 3 2 2 0 0 2 4 2 1 1 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part364)))
private theorem part423 : Route 3 3 4 0 5 6 1 :=
  (Route.bc (Route.split 3 4 1 2 0 0 2 3 0 1 6 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part422))))
private theorem part424 : Route 3 4 5 1 9 1 4 :=
  (Route.split 3 4 2 3 1 0 3 6 0 1 4 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part423)))
private theorem part425 : Route 3 5 7 1 17 7 1 :=
  (Route.split 3 5 3 4 0 1 8 9 3 4 1 (Route.bc (Route.ab part138)) (Route.bc part424))
private theorem part426 : Route 3 7 9 2 31 2 6 :=
  (Route.split 3 7 4 5 1 1 14 17 1 1 6 (Route.bc part421) (Route.bc part425))
private theorem part427 : Route 3 9 13 4 57 11 0 :=
  (Route.split 3 9 6 7 2 2 26 31 5 6 0 (Route.bc part414) (Route.bc part426))
private theorem part428 : Route 2 3 9 1 14 2 1 :=
  (Route.split 2 3 4 5 0 1 7 7 1 1 1 part247 part36)
private theorem part429 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part295 part64)
private theorem part430 : Route 3 4 9 1 4 14 3 :=
  (Route.bc (Route.split 3 9 2 2 1 0 2 2 1 2 14 (Route.bc (Route.ab part428)) (Route.bc (Route.ab part429))))
private theorem part431 : Route 3 4 9 2 3 11 3 :=
  (Route.split 3 4 4 5 1 1 1 2 5 6 3 (Route.bc part191) part66)
private theorem part432 : Route 4 6 9 3 25 2 6 :=
  (Route.bc (Route.split 4 9 3 3 1 2 14 11 3 3 2 (Route.bc (Route.ab part430)) (Route.bc (Route.ab part431))))
private theorem part433 : Route 4 4 4 0 2 6 8 :=
  (Route.split 4 4 2 2 0 0 1 1 3 3 8 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part224)))
private theorem part434 : Route 4 4 7 1 9 14 1 :=
  (Route.split 4 4 3 4 1 0 3 6 6 8 1 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part433)))
private theorem part435 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part2)) (Route.bc part57))
private theorem part436 : Route 1 3 5 0 8 1 1 :=
  (Route.split 1 3 2 3 0 0 4 4 0 1 1 (Route.bc part6) part435)
private theorem part437 : Route 3 4 5 0 3 8 4 :=
  (Route.bc (Route.split 3 5 1 3 0 0 1 2 1 3 8 (Route.bc (Route.ab part436)) (Route.bc part138)))
private theorem part438 : Route 4 5 7 1 17 9 2 :=
  (Route.split 4 5 3 4 0 1 8 9 4 5 2 (Route.bc (Route.ab part437)) (Route.bc (Route.ab part149)))
private theorem part439 : Route 4 7 9 2 31 3 8 :=
  (Route.split 4 7 4 5 1 1 14 17 1 2 8 (Route.bc (Route.ab part434)) (Route.bc part438))
private theorem part440 : Route 4 9 13 5 56 14 0 :=
  (Route.split 4 9 6 7 3 2 25 31 6 8 0 (Route.bc part432) (Route.bc part439))
private theorem part441 : Route 7 9 13 9 52 25 0 :=
  (Route.ab (Route.bc (Route.split 9 13 3 4 4 5 11 14 0 0 52 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part440)))))
private theorem part442 : Route 9 13 13 16 47 0 45 :=
  (Route.split 9 13 6 7 7 9 22 25 0 0 45 (Route.bc (Route.ab part404)) (Route.bc (Route.ab part441)))
private theorem part443 : Route 13 13 18 32 0 89 31 :=
  (Route.split 13 13 9 9 16 16 0 0 44 45 31 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part442)))
private theorem part444 : Route 13 18 25 62 0 58 59 :=
  (Route.split 13 18 12 13 30 32 0 0 27 31 59 (Route.bc (Route.ab part205)) (Route.bc part443))
private theorem part445 : Route 13 25 35 120 0 115 0 :=
  (Route.split 13 25 17 18 58 62 0 0 56 59 0 (Route.bc part345) (Route.bc part444))
private theorem part446 : Route 13 35 49 235 0 0 0 :=
  (Route.split 13 35 24 25 115 120 0 0 0 0 0 (Route.bc part244) (Route.bc part445))
theorem route_13_35_49 : Route 13 35 49 235 0 0 0 := part446
private theorem part447 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part103)) (Route.bc part8))
private theorem part448 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part8) part447)
private theorem part449 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part448))))
private theorem part450 : Route 3 5 7 1 3 7 7 :=
  (Route.split 3 5 3 4 0 1 2 1 3 4 7 (Route.bc part138) (Route.bc part449))
private theorem part451 : Route 3 7 9 2 6 12 6 :=
  (Route.split 3 7 4 5 1 1 3 3 5 7 6 (Route.bc part260) (Route.bc part450))
private theorem part452 : Route 1 2 7 0 6 1 1 :=
  (Route.split 1 2 3 4 0 0 2 4 1 0 1 part57 part221)
private theorem part453 : Route 2 2 7 0 2 6 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 1 1 1 1 6 (Route.bc (Route.ab part452)) (Route.bc (Route.ab part452))))
private theorem part454 : Route 2 4 7 0 4 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 2 2 2 2 6 (Route.bc part453) (Route.bc part453)))
private theorem part455 : Route 2 3 7 1 2 5 2 :=
  (Route.bc (Route.split 2 7 1 2 0 1 1 1 1 1 5 (Route.bc (Route.ab part452)) (Route.bc part267)))
private theorem part456 : Route 2 5 7 1 3 5 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 1 2 2 2 5 (Route.bc part276) (Route.bc part455)))
private theorem part457 : Route 2 7 9 1 7 8 5 :=
  (Route.split 2 7 4 5 0 1 4 3 4 4 5 (Route.bc part454) (Route.bc part456))
private theorem part458 : Route 4 7 9 2 6 16 10 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 1 8 8 5 5 6 (Route.bc (Route.ab part457)) (Route.bc (Route.ab part457)))))
private theorem part459 : Route 7 7 9 4 4 28 16 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 2 2 12 16 6 10 4 (Route.bc (Route.ab part451)) (Route.bc (Route.ab part458)))))
private theorem part460 : Route 7 9 13 8 53 27 0 :=
  (Route.split 7 9 6 7 4 4 25 28 11 16 0 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part459)))
private theorem part461 : Route 9 13 13 15 49 0 46 :=
  (Route.split 9 13 6 7 7 8 22 27 0 0 46 (Route.bc (Route.ab part404)) (Route.bc (Route.ab part460)))
private theorem part462 : Route 3 3 13 1 4 12 4 :=
  (Route.split 3 3 6 7 0 1 2 2 6 6 4 part159 part253)
private theorem part463 : Route 3 6 13 2 8 11 8 :=
  (Route.bc (Route.split 3 13 3 3 1 1 4 4 4 4 11 (Route.bc part462) (Route.bc part462)))
private theorem part464 : Route 3 9 13 3 12 10 12 :=
  (Route.bc (Route.split 3 13 3 6 1 2 4 8 4 8 10 (Route.bc part462) (Route.bc part463)))
private theorem part465 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part258)) (Route.bc part314)))
private theorem part466 : Route 3 5 9 2 5 9 5 :=
  (Route.split 3 5 4 5 1 1 2 3 4 5 5 (Route.bc part66) part465)
private theorem part467 : Route 3 4 9 1 3 10 5 :=
  (Route.split 3 4 4 5 1 0 1 2 4 6 5 part191 part259)
private theorem part468 : Route 3 8 9 2 6 9 10 :=
  (Route.bc (Route.split 3 9 4 4 1 1 3 3 5 5 9 (Route.bc part467) (Route.bc part467)))
private theorem part469 : Route 3 9 13 4 11 15 7 :=
  (Route.split 3 9 5 8 2 2 5 6 5 10 7 (Route.bc part466) (Route.bc part468))
private theorem part470 : Route 6 9 13 7 8 25 19 :=
  (Route.ab (Route.bc (Route.split 9 13 3 3 3 4 10 15 12 7 8 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part469)))))
private theorem part471 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 2 2 0 1 6 3 0 1 2 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part134)))
private theorem part472 : Route 4 4 5 1 2 4 9 :=
  (Route.split 4 4 2 3 0 1 1 1 2 2 9 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part471)))
private theorem part473 : Route 4 5 7 2 10 13 1 :=
  (Route.split 4 5 3 4 1 1 6 4 4 9 1 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part472)))
private theorem part474 : Route 4 7 8 2 18 2 13 :=
  (Route.split 4 7 4 4 1 1 9 9 1 1 13 (Route.bc part434) (Route.bc part434))
private theorem part475 : Route 4 7 13 4 28 3 11 :=
  (Route.split 4 7 5 8 2 2 10 18 1 2 11 (Route.bc part473) part474)
private theorem part476 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part112 part2)
private theorem part477 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part476)) (Route.bc (Route.ab part476))))
private theorem part478 : Route 2 2 5 0 2 8 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 1 1 0 0 8 (Route.bc (Route.ab part477)) (Route.bc (Route.ab part477))))
private theorem part479 : Route 2 4 5 1 11 1 1 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 8 1 0 1 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part478))))
private theorem part480 : Route 1 4 4 0 4 0 3 :=
  (Route.split 1 4 2 2 0 0 2 2 0 0 3 (Route.bc part114) (Route.bc part114))
private theorem part481 : Route 2 4 4 0 4 0 6 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 0 0 3 3 4 (Route.bc (Route.ab part480)) (Route.bc (Route.ab part480)))))
private theorem part482 : Route 3 4 4 0 4 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 2 2 3 3 3 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part152))))
private theorem part483 : Route 4 4 5 0 3 12 4 :=
  (Route.split 4 4 2 3 0 0 0 3 6 6 4 (Route.bc (Route.ab part481)) (Route.bc (Route.ab part482)))
private theorem part484 : Route 4 5 6 1 4 5 11 :=
  (Route.split 4 5 2 4 1 0 1 3 1 4 11 (Route.bc (Route.ab part479)) (Route.bc part483))
private theorem part485 : Route 5 6 7 2 11 17 3 :=
  (Route.split 5 6 3 4 1 1 6 5 6 11 3 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part484)))
private theorem part486 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part40)) (Route.bc part101))
private theorem part487 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part95)) (Route.bc part252))
private theorem part488 : Route 3 5 7 1 2 6 8 :=
  (Route.split 3 5 3 4 0 1 1 1 3 3 8 (Route.bc part486) (Route.bc part487))
private theorem part489 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part276))))
private theorem part490 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 3 4 0 1 6 5 0 1 5 (Route.bc part164) part148)
private theorem part491 : Route 4 5 7 1 2 11 9 :=
  (Route.bc (Route.split 4 7 2 3 0 1 1 1 4 5 11 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part490))))
private theorem part492 : Route 5 7 7 2 17 1 17 :=
  (Route.bc (Route.split 5 7 3 4 1 1 6 11 8 9 1 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part491))))
private theorem part493 : Route 5 7 13 4 28 4 15 :=
  (Route.split 5 7 6 7 2 2 11 17 3 1 15 (Route.bc part485) part492)
private theorem part494 : Route 7 9 13 8 7 24 26 :=
  (Route.bc (Route.split 7 13 4 5 4 4 3 4 11 15 24 (Route.bc (Route.ab part475)) (Route.bc (Route.ab part493))))
private theorem part495 : Route 9 13 13 15 49 0 45 :=
  (Route.bc (Route.split 9 13 6 7 7 8 25 24 19 26 0 (Route.bc (Route.ab part470)) (Route.bc (Route.ab part494))))
private theorem part496 : Route 13 13 18 30 0 91 34 :=
  (Route.split 13 13 9 9 15 15 0 0 46 45 34 (Route.bc (Route.ab part461)) (Route.bc (Route.ab part495)))
private theorem part497 : Route 13 18 25 59 0 63 62 :=
  (Route.split 13 18 12 13 29 30 0 0 29 34 62 (Route.bc (Route.ab part242)) (Route.bc part496))
private theorem part498 : Route 13 18 50 121 0 121 0 :=
  (Route.split 13 18 25 25 59 62 0 0 63 58 0 part497 part444)
private theorem part499 : Route 13 36 50 242 0 0 0 :=
  (Route.bc (Route.split 13 50 18 18 121 121 0 0 0 0 0 (Route.bc part498) (Route.bc part498)))
theorem route_13_36_50 : Route 13 36 50 242 0 0 0 := part499
private theorem part500 : Route 2 3 3 0 4 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 2 2 1 2 1 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part80))))
private theorem part501 : Route 1 2 3 1 2 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part415)))
private theorem part502 : Route 1 3 3 1 3 0 1 :=
  (Route.split 1 3 1 2 0 1 1 2 0 0 1 (Route.bc part2) (Route.bc part501))
private theorem part503 : Route 2 3 3 1 3 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 0 0 2 1 3 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part502)))))
private theorem part504 : Route 3 3 4 1 1 6 3 :=
  (Route.split 3 3 2 2 0 1 1 0 3 3 3 (Route.bc (Route.ab part500)) (Route.bc (Route.ab part503)))
private theorem part505 : Route 3 4 6 1 2 6 6 :=
  (Route.split 3 4 3 3 1 0 1 1 3 3 6 (Route.bc part504) (Route.bc part41))
private theorem part506 : Route 3 4 13 2 4 12 5 :=
  (Route.split 3 4 6 7 1 1 2 2 6 6 5 part505 part250)
private theorem part507 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part21 part59)
private theorem part508 : Route 2 3 13 1 15 2 2 :=
  (Route.split 2 3 6 7 1 0 6 9 1 1 2 part28 part507)
private theorem part509 : Route 3 4 13 2 4 14 4 :=
  (Route.bc (Route.split 3 13 2 2 1 1 2 2 2 2 14 (Route.bc (Route.ab part508)) (Route.bc (Route.ab part508))))
private theorem part510 : Route 4 6 13 4 26 2 9 :=
  (Route.bc (Route.split 4 13 3 3 2 2 12 14 5 4 2 (Route.bc (Route.ab part506)) (Route.bc (Route.ab part509))))
private theorem part511 : Route 6 8 13 7 6 23 18 :=
  (Route.bc (Route.split 6 13 4 4 4 3 2 4 9 9 23 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part347))))
private theorem part512 : Route 8 13 13 13 51 0 41 :=
  (Route.bc (Route.split 8 13 6 7 7 6 23 28 18 23 0 (Route.bc (Route.ab part511)) (Route.bc (Route.ab part309))))
private theorem part513 : Route 13 13 17 28 0 86 36 :=
  (Route.split 13 13 8 9 13 15 0 0 41 45 36 (Route.bc (Route.ab part512)) (Route.bc (Route.ab part495)))
private theorem part514 : Route 13 17 26 56 0 72 58 :=
  (Route.split 13 17 13 13 28 28 0 0 36 36 58 (Route.bc part513) (Route.bc part513))
private theorem part515 : Route 13 17 51 114 0 134 0 :=
  (Route.split 13 17 25 26 58 56 0 0 62 72 0 part345 part514)
private theorem part516 : Route 10 13 24 32 84 0 35 :=
  (Route.split 10 13 12 12 16 16 42 42 0 0 35 (Route.bc part241) (Route.bc part241))
private theorem part517 : Route 4 5 6 1 14 9 1 :=
  (Route.split 4 5 3 3 0 1 6 8 6 3 1 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part487)))
private theorem part518 : Route 5 6 7 2 15 2 13 :=
  (Route.split 5 6 3 4 1 1 6 9 1 1 13 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part517)))
private theorem part519 : Route 3 5 8 2 4 8 5 :=
  (Route.split 3 5 4 4 1 1 2 2 4 4 5 (Route.bc part66) (Route.bc part66))
private theorem part520 : Route 3 5 8 1 5 7 7 :=
  (Route.split 3 5 3 5 0 1 2 3 3 4 7 (Route.bc part138) part139)
private theorem part521 : Route 5 6 8 3 15 3 12 :=
  (Route.bc (Route.split 5 8 3 3 2 1 8 7 5 7 3 (Route.bc (Route.ab part519)) (Route.bc (Route.ab part520))))
private theorem part522 : Route 5 6 15 5 30 5 10 :=
  (Route.split 5 6 7 8 2 3 15 15 2 3 10 part518 part521)
private theorem part523 : Route 5 7 8 3 17 3 15 :=
  (Route.bc (Route.split 5 8 3 4 1 2 7 10 7 8 3 (Route.bc (Route.ab part520)) (Route.bc (Route.ab part155))))
private theorem part524 : Route 5 7 15 5 34 5 13 :=
  (Route.split 5 7 7 8 2 3 17 17 2 3 13 part340 part523)
private theorem part525 : Route 5 13 15 10 64 0 23 :=
  (Route.bc (Route.split 5 15 6 7 5 5 30 34 10 13 0 (Route.bc part522) (Route.bc part524)))
private theorem part526 : Route 5 6 7 2 14 2 14 :=
  (Route.bc (Route.split 5 7 3 3 1 1 7 7 7 7 2 (Route.bc (Route.ab part450)) (Route.bc (Route.ab part450))))
private theorem part527 : Route 5 7 13 4 31 30 0 :=
  (Route.split 5 7 6 7 2 2 14 17 14 16 0 (Route.bc part526) (Route.bc part340))
private theorem part528 : Route 4 5 6 1 14 8 2 :=
  (Route.split 4 5 3 3 0 1 8 6 4 4 2 (Route.bc (Route.ab part437)) (Route.bc (Route.ab part66)))
private theorem part529 : Route 5 6 8 2 17 3 13 :=
  (Route.split 5 6 4 4 1 1 8 9 2 1 13 (Route.bc (Route.ab part528)) (Route.bc (Route.ab part517)))
private theorem part530 : Route 3 5 8 1 4 6 8 :=
  (Route.split 3 5 4 4 0 1 3 1 3 3 8 (Route.bc part351) (Route.bc part487))
private theorem part531 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part10 part20)
private theorem part532 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part531)) (Route.bc (Route.ab part531))))
private theorem part533 : Route 2 4 5 0 10 0 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 2 2 0 (Route.bc (Route.ab part532)) (Route.bc (Route.ab part532))))
private theorem part534 : Route 4 4 5 1 1 9 6 :=
  (Route.bc (Route.split 4 5 2 2 0 1 0 1 4 2 9 (Route.bc (Route.ab part533)) (Route.bc (Route.ab part366))))
private theorem part535 : Route 4 5 8 2 3 11 8 :=
  (Route.split 4 5 4 4 1 1 2 1 5 6 8 (Route.bc part149) (Route.bc part534))
private theorem part536 : Route 5 7 8 3 17 2 16 :=
  (Route.bc (Route.split 5 8 3 4 1 2 6 11 8 8 2 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part535))))
private theorem part537 : Route 5 8 13 5 34 29 0 :=
  (Route.split 5 8 6 7 2 3 17 17 13 16 0 (Route.bc part529) (Route.bc part536))
private theorem part538 : Route 5 13 15 9 65 0 25 :=
  (Route.split 5 13 7 8 4 5 31 34 0 0 25 (Route.bc part527) (Route.bc part537))
private theorem part539 : Route 10 13 15 19 55 0 48 :=
  (Route.ab (Route.bc (Route.split 13 15 5 5 10 9 0 0 23 25 55 (Route.bc (Route.ab part525)) (Route.bc (Route.ab part538)))))
private theorem part540 : Route 10 13 27 35 97 0 32 :=
  (Route.split 10 13 12 15 16 19 42 55 0 0 32 (Route.bc part241) part539)
private theorem part541 : Route 10 13 51 67 181 0 0 :=
  (Route.split 10 13 24 27 32 35 84 97 0 0 0 part516 part540)
private theorem part542 : Route 13 20 51 134 0 114 0 :=
  (Route.bc (Route.split 13 51 10 10 67 67 0 0 0 0 114 (Route.bc (Route.ab part541)) (Route.bc (Route.ab part541))))
private theorem part543 : Route 13 37 51 248 0 0 0 :=
  (Route.bc (Route.split 13 51 17 20 114 134 0 0 0 0 0 (Route.bc part515) (Route.bc part542)))
theorem route_13_37_51 : Route 13 37 51 248 0 0 0 := part543
private theorem part544 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part80 part116)
private theorem part545 : Route 2 4 7 1 4 4 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 2 2 1 2 4 (Route.bc part544) (Route.bc part266)))
private theorem part546 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 3 4 1 0 0 3 2 2 2 part324 part152)
private theorem part547 : Route 2 5 7 1 5 4 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 2 3 2 2 4 (Route.bc part266) (Route.bc part546)))
private theorem part548 : Route 2 7 9 2 9 7 3 :=
  (Route.split 2 7 4 5 1 1 4 5 3 4 3 (Route.bc part545) (Route.bc part547))
private theorem part549 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part11 part11)
private theorem part550 : Route 2 2 7 0 3 4 2 :=
  (Route.split 2 2 3 4 0 0 1 2 2 2 2 part80 part549)
private theorem part551 : Route 2 4 7 1 8 2 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 4 4 1 2 2 (Route.bc (Route.ab part544)) (Route.bc (Route.ab part550))))
private theorem part552 : Route 4 4 7 2 4 7 6 :=
  (Route.bc (Route.split 4 7 2 2 1 1 2 2 3 3 7 (Route.bc (Route.ab part551)) (Route.bc (Route.ab part551))))
private theorem part553 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part476) (Route.bc part476)))
private theorem part554 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part476) (Route.bc part553)))
private theorem part555 : Route 2 3 5 0 3 8 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part554)) (Route.bc (Route.ab part554)))))
private theorem part556 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part85) part21)
private theorem part557 : Route 3 4 5 0 11 3 3 :=
  (Route.bc (Route.split 3 5 2 2 0 0 8 3 0 3 3 (Route.bc (Route.ab part555)) (Route.bc (Route.ab part556))))
private theorem part558 : Route 4 5 7 1 4 8 10 :=
  (Route.split 4 5 3 4 0 1 3 1 3 5 10 (Route.bc (Route.ab part557)) (Route.bc part199))
private theorem part559 : Route 4 7 9 3 8 16 6 :=
  (Route.split 4 7 4 5 2 1 4 4 6 10 6 (Route.bc part552) (Route.bc part558))
private theorem part560 : Route 6 7 9 5 6 23 9 :=
  (Route.ab (Route.bc (Route.split 7 9 2 4 2 3 7 16 3 6 6 (Route.bc (Route.ab part548)) (Route.bc (Route.ab part559)))))
private theorem part561 : Route 6 9 13 8 9 20 20 :=
  (Route.split 6 9 6 7 3 5 3 6 11 9 20 (Route.bc part49) (Route.bc part560))
private theorem part562 : Route 3 3 9 0 4 14 3 :=
  (Route.split 3 3 4 5 0 0 2 2 6 8 3 part61 part138)
private theorem part563 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part396)) part252)
private theorem part564 : Route 3 4 5 2 7 1 3 :=
  (Route.bc (Route.split 3 5 1 3 0 2 4 3 0 3 1 (Route.bc (Route.ab part554)) (Route.bc (Route.ab part563))))
private theorem part565 : Route 3 4 9 2 15 2 3 :=
  (Route.split 3 4 4 5 0 2 8 7 1 1 3 part225 part564)
private theorem part566 : Route 3 7 9 2 29 2 6 :=
  (Route.bc (Route.split 3 9 3 4 0 2 14 15 3 3 2 (Route.bc (Route.ab part562)) (Route.bc part565)))
private theorem part567 : Route 6 7 9 4 27 4 12 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 2 2 2 6 6 27 (Route.bc (Route.ab part566)) (Route.bc (Route.ab part566)))))
private theorem part568 : Route 4 4 7 1 10 13 1 :=
  (Route.split 4 4 3 4 1 0 4 6 5 8 1 (Route.bc (Route.ab part191)) (Route.bc (Route.ab part433)))
private theorem part569 : Route 4 5 7 2 15 9 1 :=
  (Route.split 4 5 3 4 1 1 6 9 4 5 1 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part149)))
private theorem part570 : Route 4 7 9 3 28 2 8 :=
  (Route.split 4 7 4 5 1 2 13 15 1 1 8 (Route.bc (Route.ab part568)) (Route.bc part569))
private theorem part571 : Route 7 7 9 5 4 26 14 :=
  (Route.bc (Route.split 7 9 3 4 2 3 2 2 6 8 26 (Route.bc (Route.ab part566)) (Route.bc (Route.ab part570))))
private theorem part572 : Route 7 9 13 9 8 26 22 :=
  (Route.split 7 9 6 7 4 5 4 4 12 14 22 (Route.bc (Route.ab part567)) (Route.bc part571))
private theorem part573 : Route 9 13 13 17 46 0 42 :=
  (Route.bc (Route.split 9 13 6 7 8 9 20 26 20 22 0 (Route.bc (Route.ab part561)) (Route.bc (Route.ab part572))))
private theorem part574 : Route 5 6 13 4 27 4 11 :=
  (Route.split 5 6 6 7 2 2 12 15 2 2 11 part186 part518)
private theorem part575 : Route 5 13 13 8 55 0 26 :=
  (Route.bc (Route.split 5 13 6 7 4 4 27 28 11 15 0 (Route.bc part574) (Route.bc part493)))
private theorem part576 : Route 10 13 13 16 47 0 52 :=
  (Route.ab (Route.bc (Route.split 13 13 5 5 8 8 0 0 26 26 47 (Route.bc (Route.ab part575)) (Route.bc (Route.ab part575)))))
private theorem part577 : Route 13 13 19 33 0 94 30 :=
  (Route.split 13 13 9 10 17 16 0 0 42 52 30 (Route.bc (Route.ab part573)) (Route.bc (Route.ab part576)))
private theorem part578 : Route 13 19 26 66 0 60 61 :=
  (Route.split 13 19 13 13 33 33 0 0 30 30 61 (Route.bc part577) (Route.bc part577))
private theorem part579 : Route 6 6 9 3 4 24 11 :=
  (Route.split 6 6 4 5 1 2 2 2 11 13 11 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part186)))
private theorem part580 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part276) (Route.bc part267)))
private theorem part581 : Route 4 4 7 0 3 11 8 :=
  (Route.split 4 4 3 4 0 0 1 2 5 6 8 (Route.bc (Route.ab part225)) part433)
private theorem part582 : Route 4 6 7 1 16 2 11 :=
  (Route.bc (Route.split 4 7 2 4 1 0 5 11 3 8 2 (Route.bc (Route.ab part580)) (Route.bc (Route.ab part581))))
private theorem part583 : Route 6 7 9 3 4 24 14 :=
  (Route.split 6 7 4 5 1 2 2 2 11 13 14 (Route.bc (Route.ab part582)) (Route.bc (Route.ab part518)))
private theorem part584 : Route 6 9 13 6 8 25 21 :=
  (Route.split 6 9 6 7 3 3 4 4 11 14 21 (Route.bc part579) (Route.bc part583))
private theorem part585 : Route 3 3 6 1 6 9 0 :=
  (Route.split 3 3 3 3 1 0 3 3 4 5 0 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part101)))
private theorem part586 : Route 3 5 6 2 14 5 0 :=
  (Route.bc (Route.split 3 6 2 3 1 1 5 9 0 0 5 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part585))))
private theorem part587 : Route 5 6 7 2 15 1 14 :=
  (Route.split 5 6 3 4 2 0 5 10 0 1 14 (Route.bc (Route.ab part586)) (Route.bc (Route.ab part47)))
private theorem part588 : Route 5 6 13 4 27 2 12 :=
  (Route.split 5 6 6 7 2 2 12 15 1 1 12 part48 part587)
private theorem part589 : Route 6 10 13 8 6 23 23 :=
  (Route.bc (Route.split 6 13 5 5 4 4 4 2 11 12 23 (Route.bc (Route.ab part574)) (Route.bc (Route.ab part588))))
private theorem part590 : Route 6 13 19 14 14 44 17 :=
  (Route.split 6 13 9 10 6 8 8 6 21 23 17 (Route.bc part584) (Route.bc part589))
private theorem part591 : Route 3 4 13 1 6 14 5 :=
  (Route.split 3 4 6 7 0 1 3 3 7 7 5 part62 part260)
private theorem part592 : Route 2 2 13 1 3 9 1 :=
  (Route.split 2 2 6 7 1 0 1 2 4 5 1 part83 part266)
private theorem part593 : Route 2 2 13 0 3 10 2 :=
  (Route.split 2 2 6 7 0 0 1 2 5 5 2 part86 part266)
private theorem part594 : Route 2 4 13 1 6 9 3 :=
  (Route.bc (Route.split 2 13 2 2 1 0 3 3 1 2 9 (Route.bc part592) (Route.bc part593)))
private theorem part595 : Route 4 4 13 2 5 18 6 :=
  (Route.ab (Route.bc (Route.split 4 13 2 2 1 1 9 9 3 3 5 (Route.bc (Route.ab part594)) (Route.bc (Route.ab part594)))))
private theorem part596 : Route 4 7 13 3 32 4 11 :=
  (Route.bc (Route.split 4 13 3 4 1 2 14 18 5 6 4 (Route.bc (Route.ab part591)) (Route.bc (Route.ab part595))))
private theorem part597 : Route 3 4 13 1 4 12 6 :=
  (Route.split 3 4 6 7 0 1 2 2 6 6 6 part50 part250)
private theorem part598 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part86) (Route.bc part86)))
private theorem part599 : Route 2 4 13 1 4 10 3 :=
  (Route.split 2 4 6 7 0 1 2 2 5 5 3 part598 part580)
private theorem part600 : Route 4 4 13 2 3 20 6 :=
  (Route.ab (Route.bc (Route.split 4 13 2 2 1 1 10 10 3 3 3 (Route.bc (Route.ab part599)) (Route.bc (Route.ab part599)))))
private theorem part601 : Route 4 7 13 3 32 2 12 :=
  (Route.bc (Route.split 4 13 3 4 1 2 12 20 6 6 2 (Route.bc (Route.ab part597)) (Route.bc (Route.ab part600))))
private theorem part602 : Route 7 8 13 6 6 29 23 :=
  (Route.bc (Route.split 7 13 4 4 3 3 4 2 11 12 29 (Route.bc (Route.ab part596)) (Route.bc (Route.ab part601))))
private theorem part603 : Route 3 4 6 1 11 1 4 :=
  (Route.split 3 4 2 4 1 0 3 8 0 1 4 (Route.bc (Route.ab part215)) part225)
private theorem part604 : Route 3 6 7 1 17 9 1 :=
  (Route.split 3 6 3 4 0 1 6 11 5 4 1 (Route.bc (Route.ab part159)) (Route.bc part603))
private theorem part605 : Route 3 3 7 0 4 10 3 :=
  (Route.split 3 3 3 4 0 0 2 2 4 6 3 (Route.bc part287) part61)
private theorem part606 : Route 3 4 4 0 4 2 7 :=
  (Route.split 3 4 2 2 0 0 2 2 1 1 7 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part197)))
private theorem part607 : Route 3 4 7 1 6 3 6 :=
  (Route.split 3 4 3 4 1 0 2 4 1 2 6 (Route.bc part135) part606)
private theorem part608 : Route 3 7 7 1 16 3 9 :=
  (Route.bc (Route.split 3 7 3 4 0 1 10 6 3 6 3 (Route.bc (Route.ab part605)) (Route.bc part607)))
private theorem part609 : Route 3 7 13 2 33 4 8 :=
  (Route.split 3 7 6 7 1 1 17 16 1 3 8 (Route.bc part604) part608)
private theorem part610 : Route 7 7 13 5 6 30 20 :=
  (Route.bc (Route.split 7 13 3 4 2 3 4 2 8 12 30 (Route.bc (Route.ab part609)) (Route.bc (Route.ab part601))))
private theorem part611 : Route 7 11 13 8 8 27 32 :=
  (Route.bc (Route.split 7 13 4 7 3 5 2 6 12 20 27 (Route.bc (Route.ab part601)) (Route.bc part610)))
private theorem part612 : Route 7 13 19 14 14 55 21 :=
  (Route.split 7 13 8 11 6 8 6 8 23 32 21 (Route.bc part602) (Route.bc part611))
private theorem part613 : Route 13 13 19 28 0 99 38 :=
  (Route.ab (Route.bc (Route.split 13 19 6 7 14 14 44 55 17 21 0 (Route.bc (Route.ab part590)) (Route.bc (Route.ab part612)))))
private theorem part614 : Route 13 19 26 61 0 68 66 :=
  (Route.split 13 19 13 13 28 33 0 0 38 30 66 (Route.bc part613) (Route.bc part577))
private theorem part615 : Route 13 19 52 127 0 128 0 :=
  (Route.split 13 19 26 26 66 61 0 0 60 68 0 part578 part614)
private theorem part616 : Route 3 3 5 1 1 7 3 :=
  (Route.split 3 3 2 3 0 1 1 0 3 4 3 (Route.bc (Route.ab part500)) (Route.bc part105))
private theorem part617 : Route 3 5 6 1 3 6 7 :=
  (Route.split 3 5 3 3 0 1 2 1 3 3 7 (Route.bc part138) (Route.bc part616))
private theorem part618 : Route 5 6 7 2 13 17 2 :=
  (Route.split 5 6 3 4 1 1 6 7 7 10 2 (Route.bc (Route.ab part617)) (Route.bc (Route.ab part200)))
private theorem part619 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part102) (Route.bc part103))
private theorem part620 : Route 1 3 5 0 8 0 2 :=
  (Route.split 1 3 2 3 0 0 3 5 0 0 2 (Route.bc part103) part619)
private theorem part621 : Route 2 3 5 0 8 1 3 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 1 0 1 2 8 (Route.bc (Route.ab part436)) (Route.bc (Route.ab part620)))))
private theorem part622 : Route 3 4 5 1 2 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 1 1 3 7 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part621))))
private theorem part623 : Route 3 5 7 1 4 7 7 :=
  (Route.split 3 5 3 4 0 1 2 2 3 4 7 (Route.bc part138) (Route.bc part622))
private theorem part624 : Route 2 3 3 0 1 2 4 :=
  (Route.split 2 3 1 2 0 0 0 1 1 1 4 (Route.bc (Route.ab part363)) (Route.bc part364))
private theorem part625 : Route 1 2 3 1 3 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 1 0 0 0 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part207))))
private theorem part626 : Route 2 2 3 1 0 3 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 3 (Route.bc (Route.ab part363)) (Route.bc (Route.ab part625))))
private theorem part627 : Route 2 3 4 1 1 2 3 :=
  (Route.split 2 3 2 2 0 1 1 0 1 1 3 (Route.bc part364) (Route.bc part626))
private theorem part628 : Route 2 3 7 1 2 4 3 :=
  (Route.split 2 3 3 4 0 1 1 1 2 2 3 part624 part627)
private theorem part629 : Route 2 5 7 1 4 4 5 :=
  (Route.bc (Route.split 2 7 2 3 0 1 2 2 2 3 4 (Route.bc part266) (Route.bc part628)))
private theorem part630 : Route 2 5 7 1 4 5 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 2 2 2 2 5 (Route.bc part453) (Route.bc part455)))
private theorem part631 : Route 4 5 7 2 3 9 9 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 4 5 5 4 3 (Route.bc (Route.ab part629)) (Route.bc (Route.ab part630)))))
private theorem part632 : Route 5 7 7 3 16 2 16 :=
  (Route.bc (Route.split 5 7 3 4 1 2 7 9 7 9 2 (Route.bc (Route.ab part623)) (Route.bc (Route.ab part631))))
private theorem part633 : Route 5 7 13 5 29 4 14 :=
  (Route.split 5 7 6 7 2 3 13 16 2 2 14 (Route.bc part618) part632)
private theorem part634 : Route 5 13 13 9 55 0 25 :=
  (Route.bc (Route.split 5 13 6 7 4 5 26 29 11 14 0 (Route.bc part355) (Route.bc part633)))
private theorem part635 : Route 5 6 13 4 25 30 0 :=
  (Route.split 5 6 6 7 2 2 12 13 13 17 0 (Route.bc part186) part618)
private theorem part636 : Route 5 13 13 8 56 0 26 :=
  (Route.split 5 13 6 7 4 4 25 31 0 0 26 (Route.bc part635) (Route.bc part527))
private theorem part637 : Route 10 13 13 17 47 0 51 :=
  (Route.ab (Route.bc (Route.split 13 13 5 5 9 8 0 0 25 26 47 (Route.bc (Route.ab part634)) (Route.bc (Route.ab part636)))))
private theorem part638 : Route 13 13 19 32 0 96 32 :=
  (Route.split 13 13 9 10 15 17 0 0 45 51 32 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part637)))
private theorem part639 : Route 13 19 26 64 0 64 64 :=
  (Route.split 13 19 13 13 32 32 0 0 32 32 64 (Route.bc part638) (Route.bc part638))
private theorem part640 : Route 13 13 19 32 0 96 31 :=
  (Route.split 13 13 9 10 16 16 0 0 44 52 31 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part576)))
private theorem part641 : Route 13 19 26 64 0 63 64 :=
  (Route.split 13 19 13 13 32 32 0 0 31 32 64 (Route.bc part640) (Route.bc part638))
private theorem part642 : Route 13 19 52 128 0 127 0 :=
  (Route.split 13 19 26 26 64 64 0 0 64 63 0 part639 part641)
private theorem part643 : Route 13 38 52 255 0 0 0 :=
  (Route.bc (Route.split 13 52 19 19 127 128 0 0 0 0 0 (Route.bc part615) (Route.bc part642)))
theorem route_13_38_52 : Route 13 38 52 255 0 0 0 := part643
private theorem part644 : Route 5 6 7 1 13 18 3 :=
  (Route.split 5 6 3 4 0 1 6 7 8 10 3 (Route.bc (Route.ab part321)) (Route.bc (Route.ab part200)))
private theorem part645 : Route 5 7 13 3 30 4 16 :=
  (Route.split 5 7 6 7 1 2 13 17 3 1 16 (Route.bc part644) part492)
private theorem part646 : Route 7 10 13 6 8 27 32 :=
  (Route.bc (Route.split 7 13 5 5 3 3 4 4 16 16 27 (Route.bc (Route.ab part645)) (Route.bc (Route.ab part645))))
private theorem part647 : Route 10 13 13 14 50 0 55 :=
  (Route.bc (Route.split 10 13 6 7 8 6 23 27 23 32 0 (Route.bc (Route.ab part589)) (Route.bc (Route.ab part646))))
private theorem part648 : Route 13 13 19 29 0 100 35 :=
  (Route.split 13 13 9 10 15 14 0 0 45 55 35 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part647)))
private theorem part649 : Route 3 6 6 0 4 7 9 :=
  (Route.split 3 6 2 4 0 0 2 2 2 5 9 (Route.bc (Route.ab part176)) (Route.bc part193))
private theorem part650 : Route 2 3 7 2 6 1 1 :=
  (Route.split 2 3 3 4 1 1 3 3 0 1 1 part27 part93)
private theorem part651 : Route 3 6 7 3 4 5 6 :=
  (Route.bc (Route.split 3 7 2 4 2 1 1 3 1 5 5 (Route.bc (Route.ab part650)) (Route.bc part260)))
private theorem part652 : Route 3 6 13 3 8 12 6 :=
  (Route.split 3 6 6 7 0 3 4 4 7 5 6 part649 part651)
private theorem part653 : Route 6 6 13 6 5 24 12 :=
  (Route.ab (Route.bc (Route.split 6 13 3 3 3 3 12 12 6 6 5 (Route.bc (Route.ab part652)) (Route.bc (Route.ab part652)))))
private theorem part654 : Route 6 11 13 10 10 20 23 :=
  (Route.bc (Route.split 6 13 5 6 4 6 5 5 11 12 20 (Route.bc (Route.ab part355)) (Route.bc part653)))
private theorem part655 : Route 3 5 13 2 8 11 6 :=
  (Route.split 3 5 5 8 1 1 3 5 4 7 6 part139 part520)
private theorem part656 : Route 3 11 13 4 16 9 14 :=
  (Route.bc (Route.split 3 13 5 6 2 2 8 8 6 8 9 (Route.bc part655) (Route.bc part463)))
private theorem part657 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part160 part113)
private theorem part658 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part657) (Route.bc part657)))
private theorem part659 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part657) (Route.bc part658)))
private theorem part660 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part659)) (Route.bc (Route.ab part253))))
private theorem part661 : Route 3 4 11 1 20 3 4 :=
  (Route.split 3 4 4 7 0 1 8 12 1 2 4 part225 part660)
private theorem part662 : Route 4 6 11 2 6 19 8 :=
  (Route.bc (Route.split 4 11 3 3 1 1 3 3 4 4 19 (Route.bc (Route.ab part661)) (Route.bc (Route.ab part661))))
private theorem part663 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part80) part63)
private theorem part664 : Route 2 5 7 0 6 6 4 :=
  (Route.split 2 5 3 4 0 0 4 2 2 4 4 (Route.bc part663) (Route.bc part301))
private theorem part665 : Route 4 5 7 1 5 10 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 1 6 4 4 4 5 (Route.bc (Route.ab part664)) (Route.bc (Route.ab part547)))))
private theorem part666 : Route 4 6 7 3 3 8 9 :=
  (Route.bc (Route.split 4 7 2 4 1 2 1 2 3 6 8 (Route.bc (Route.ab part268)) (Route.bc part330)))
private theorem part667 : Route 4 7 11 4 8 17 7 :=
  (Route.split 4 7 5 6 1 3 5 3 8 9 7 (Route.bc part665) (Route.bc part666))
private theorem part668 : Route 4 11 13 6 14 15 15 :=
  (Route.split 4 11 6 7 2 4 6 8 8 7 15 (Route.bc part662) (Route.bc part667))
private theorem part669 : Route 7 11 13 10 10 24 29 :=
  (Route.ab (Route.bc (Route.split 11 13 3 4 4 6 9 15 14 15 10 (Route.bc (Route.ab part656)) (Route.bc (Route.ab part668)))))
private theorem part670 : Route 11 13 13 20 44 0 52 :=
  (Route.bc (Route.split 11 13 6 7 10 10 20 24 23 29 0 (Route.bc (Route.ab part654)) (Route.bc (Route.ab part669))))
private theorem part671 : Route 13 13 20 35 0 97 29 :=
  (Route.split 13 13 9 11 15 20 0 0 45 52 29 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part670)))
private theorem part672 : Route 13 13 39 64 0 197 0 :=
  (Route.split 13 13 19 20 29 35 0 0 100 97 0 part648 part671)
private theorem part673 : Route 13 26 39 128 0 133 0 :=
  (Route.bc (Route.split 13 39 13 13 64 64 0 0 0 0 133 (Route.bc part672) (Route.bc part672)))
private theorem part674 : Route 7 9 13 8 53 26 0 :=
  (Route.ab (Route.bc (Route.split 9 13 3 4 3 5 12 14 0 0 53 (Route.bc (Route.ab part403)) (Route.bc (Route.ab part440)))))
private theorem part675 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part27)) part314)
private theorem part676 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab part507)) (Route.bc part675)))
private theorem part677 : Route 5 7 7 3 15 2 15 :=
  (Route.bc (Route.split 5 7 3 4 2 1 7 8 5 10 2 (Route.bc (Route.ab part676)) (Route.bc (Route.ab part558))))
private theorem part678 : Route 5 7 13 5 29 28 0 :=
  (Route.split 5 7 6 7 2 3 14 15 13 15 0 (Route.bc part354) (Route.bc part677))
private theorem part679 : Route 7 10 13 10 56 24 0 :=
  (Route.bc (Route.split 7 13 5 5 5 5 28 28 0 0 24 (Route.bc (Route.ab part678)) (Route.bc (Route.ab part678))))
private theorem part680 : Route 7 13 19 18 109 0 16 :=
  (Route.split 7 13 9 10 8 10 53 56 0 0 16 (Route.bc part674) (Route.bc part679))
private theorem part681 : Route 2 3 9 1 15 1 1 :=
  (Route.split 2 3 4 5 0 1 8 7 0 1 1 part295 part36)
private theorem part682 : Route 2 6 9 1 30 1 3 :=
  (Route.bc (Route.split 2 9 3 3 0 1 15 15 2 1 1 (Route.bc part429) (Route.bc part681)))
private theorem part683 : Route 2 2 9 0 2 7 2 :=
  (Route.split 2 2 4 5 0 0 1 1 3 4 2 part122 part298)
private theorem part684 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part121 part121)
private theorem part685 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 0 1 0 1 4 3 1 part684 part299)
private theorem part686 : Route 2 4 9 1 14 1 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 7 7 2 1 1 (Route.bc (Route.ab part683)) (Route.bc (Route.ab part685))))
private theorem part687 : Route 2 7 9 1 29 1 5 :=
  (Route.bc (Route.split 2 9 3 4 0 1 15 14 2 3 1 (Route.bc part429) (Route.bc part686)))
private theorem part688 : Route 2 9 13 2 59 8 0 :=
  (Route.split 2 9 6 7 1 1 30 29 3 5 0 (Route.bc part682) (Route.bc part687))
private theorem part689 : Route 4 9 13 4 57 16 0 :=
  (Route.ab (Route.bc (Route.split 9 13 2 2 2 2 8 8 0 0 57 (Route.bc (Route.ab part688)) (Route.bc (Route.ab part688)))))
private theorem part690 : Route 7 9 13 7 54 28 0 :=
  (Route.ab (Route.bc (Route.split 9 13 3 4 3 4 12 16 0 0 54 (Route.bc (Route.ab part403)) (Route.bc (Route.ab part689)))))
private theorem part691 : Route 3 7 10 3 6 14 4 :=
  (Route.split 3 7 5 5 2 1 4 2 6 8 4 (Route.bc part254) (Route.bc part488))
private theorem part692 : Route 2 3 7 1 8 1 2 :=
  (Route.split 2 3 3 4 0 1 5 3 0 1 2 part447 part93)
private theorem part693 : Route 3 4 7 1 2 8 5 :=
  (Route.bc (Route.split 3 7 2 2 0 1 1 1 3 2 8 (Route.bc (Route.ab part507)) (Route.bc (Route.ab part692))))
private theorem part694 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part21)))
private theorem part695 : Route 3 4 7 1 4 8 4 :=
  (Route.split 3 4 3 4 0 1 3 1 3 5 4 (Route.bc part694) (Route.bc part191))
private theorem part696 : Route 3 6 7 1 5 8 7 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 4 3 4 8 (Route.bc (Route.ab part507)) (Route.bc part695)))
private theorem part697 : Route 3 7 10 2 7 12 7 :=
  (Route.split 3 7 4 6 1 1 2 5 5 7 7 (Route.bc part693) (Route.bc part696))
private theorem part698 : Route 6 7 10 5 4 26 11 :=
  (Route.ab (Route.bc (Route.split 7 10 3 3 3 2 14 12 4 7 4 (Route.bc (Route.ab part691)) (Route.bc (Route.ab part697)))))
private theorem part699 : Route 5 7 7 2 17 3 15 :=
  (Route.bc (Route.split 5 7 3 4 1 1 9 8 5 10 3 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part558))))
private theorem part700 : Route 7 7 10 4 5 31 15 :=
  (Route.split 7 7 5 5 2 2 3 2 15 16 15 (Route.bc (Route.ab part699)) (Route.bc (Route.ab part340)))
private theorem part701 : Route 7 10 13 9 57 26 0 :=
  (Route.split 7 10 6 7 5 4 26 31 11 15 0 (Route.bc (Route.ab part698)) (Route.bc (Route.ab part700)))
private theorem part702 : Route 7 13 19 16 111 0 19 :=
  (Route.split 7 13 9 10 7 9 54 57 0 0 19 (Route.bc part690) (Route.bc part701))
private theorem part703 : Route 13 14 19 34 0 93 35 :=
  (Route.bc (Route.split 13 19 7 7 18 16 0 0 16 19 93 (Route.bc (Route.ab part680)) (Route.bc (Route.ab part702))))
private theorem part704 : Route 2 4 6 0 9 6 1 :=
  (Route.split 2 4 2 4 0 0 3 6 2 4 1 (Route.bc (Route.ab part122)) (Route.bc part123))
private theorem part705 : Route 2 4 6 1 8 4 1 :=
  (Route.split 2 4 3 3 0 1 5 3 2 2 1 (Route.bc part97) (Route.bc part93))
private theorem part706 : Route 4 4 6 1 8 10 2 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 6 4 1 1 8 (Route.bc (Route.ab part704)) (Route.bc (Route.ab part705)))))
private theorem part707 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))
private theorem part708 : Route 3 4 6 1 1 10 3 :=
  (Route.split 3 4 3 3 0 1 0 1 6 4 3 (Route.bc part707) (Route.bc part252))
private theorem part709 : Route 4 6 6 1 19 1 8 :=
  (Route.bc (Route.split 4 6 3 3 1 0 10 9 3 5 1 (Route.bc (Route.ab part708)) (Route.bc (Route.ab part193))))
private theorem part710 : Route 4 6 10 2 29 3 7 :=
  (Route.split 4 6 4 6 1 1 10 19 2 1 7 (Route.bc (Route.ab part706)) part709)
private theorem part711 : Route 6 8 10 4 6 27 14 :=
  (Route.bc (Route.split 6 10 4 4 2 2 3 3 7 7 27 (Route.bc (Route.ab part710)) (Route.bc (Route.ab part710))))
private theorem part712 : Route 6 10 14 9 10 22 22 :=
  (Route.split 6 10 6 8 5 4 4 6 8 14 22 (Route.bc part181) (Route.bc part711))
private theorem part713 : Route 3 8 10 2 6 13 8 :=
  (Route.bc (Route.split 3 10 4 4 1 1 3 3 4 4 13 (Route.bc part194) (Route.bc part194)))
private theorem part714 : Route 3 10 14 4 12 13 11 :=
  (Route.split 3 10 6 8 2 2 6 6 5 8 11 (Route.bc part195) (Route.bc part713))
private theorem part715 : Route 3 5 14 1 9 13 7 :=
  (Route.split 3 5 6 8 0 1 4 5 6 7 7 part321 part520)
private theorem part716 : Route 3 5 14 2 4 12 7 :=
  (Route.split 3 5 7 7 1 1 2 2 6 6 7 part488 part488)
private theorem part717 : Route 3 10 14 3 13 11 14 :=
  (Route.bc (Route.split 3 14 5 5 1 2 9 4 7 7 11 (Route.bc part715) (Route.bc part716)))
private theorem part718 : Route 6 10 14 7 9 24 25 :=
  (Route.ab (Route.bc (Route.split 10 14 3 3 4 3 13 11 11 14 9 (Route.bc (Route.ab part714)) (Route.bc (Route.ab part717)))))
private theorem part719 : Route 6 14 20 16 19 47 15 :=
  (Route.split 6 14 10 10 9 7 10 9 22 25 15 (Route.bc part712) (Route.bc part718))
private theorem part720 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 2 1 4 5 3 (Route.bc part287) (Route.bc part101))
private theorem part721 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part246) (Route.bc part8))
private theorem part722 : Route 3 4 6 1 2 8 4 :=
  (Route.split 3 4 2 4 0 1 1 1 3 5 4 (Route.bc (Route.ab part721)) (Route.bc part191))
private theorem part723 : Route 3 6 7 1 5 7 8 :=
  (Route.split 3 6 3 4 0 1 3 2 3 4 8 (Route.bc part720) (Route.bc part722))
private theorem part724 : Route 6 7 7 4 15 2 17 :=
  (Route.bc (Route.split 6 7 3 4 1 3 7 8 8 9 2 (Route.bc (Route.ab part723)) (Route.bc (Route.ab part666))))
private theorem part725 : Route 7 7 10 7 3 28 12 :=
  (Route.split 7 7 4 6 3 4 1 2 11 17 12 (Route.bc (Route.ab part331)) (Route.bc (Route.ab part724)))
private theorem part726 : Route 7 10 14 11 8 27 24 :=
  (Route.split 7 10 7 7 4 7 5 3 15 12 24 (Route.bc part700) (Route.bc part725))
private theorem part727 : Route 7 7 10 4 4 32 15 :=
  (Route.split 7 7 5 5 2 2 2 2 16 16 15 (Route.bc (Route.ab part340)) (Route.bc (Route.ab part340)))
private theorem part728 : Route 7 10 14 8 8 30 28 :=
  (Route.split 7 10 7 7 4 4 4 4 15 15 28 (Route.bc part727) (Route.bc part727))
private theorem part729 : Route 7 14 20 19 16 52 19 :=
  (Route.split 7 14 10 10 11 8 8 8 24 28 19 (Route.bc part726) (Route.bc part728))
private theorem part730 : Route 13 14 20 35 0 99 34 :=
  (Route.ab (Route.bc (Route.split 14 20 6 7 16 19 47 52 15 19 0 (Route.bc (Route.ab part719)) (Route.bc (Route.ab part729)))))
private theorem part731 : Route 13 14 39 69 0 192 0 :=
  (Route.split 13 14 19 20 34 35 0 0 93 99 0 part703 part730)
private theorem part732 : Route 13 27 39 133 0 128 0 :=
  (Route.bc (Route.split 13 39 13 14 64 69 0 0 0 0 128 (Route.bc part672) (Route.bc part731)))
private theorem part733 : Route 13 39 53 261 0 0 0 :=
  (Route.split 13 39 26 27 128 133 0 0 0 0 0 (Route.bc part673) (Route.bc part732))
theorem route_13_39_53 : Route 13 39 53 261 0 0 0 := part733
private theorem part734 : Route 5 7 13 4 32 29 0 :=
  (Route.split 5 7 6 7 2 2 15 17 13 16 0 (Route.bc part518) (Route.bc part340))
private theorem part735 : Route 3 3 5 0 1 8 4 :=
  (Route.bc (Route.split 3 5 1 2 0 0 1 0 1 3 8 (Route.bc (Route.ab part436)) (Route.bc (Route.ab part448))))
private theorem part736 : Route 3 5 7 1 3 8 7 :=
  (Route.split 3 5 3 4 0 1 1 2 4 4 7 (Route.bc part735) (Route.bc part622))
private theorem part737 : Route 5 6 7 2 15 2 14 :=
  (Route.bc (Route.split 5 7 3 3 1 1 8 7 7 7 2 (Route.bc (Route.ab part736)) (Route.bc (Route.ab part450))))
private theorem part738 : Route 5 7 13 4 32 30 0 :=
  (Route.split 5 7 6 7 2 2 15 17 14 16 0 (Route.bc part737) (Route.bc part340))
private theorem part739 : Route 7 10 13 8 59 28 0 :=
  (Route.bc (Route.split 7 13 5 5 4 4 29 30 0 0 28 (Route.bc (Route.ab part734)) (Route.bc (Route.ab part738))))
private theorem part740 : Route 10 13 13 16 49 0 51 :=
  (Route.split 10 13 6 7 8 8 21 28 0 0 51 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part739)))
private theorem part741 : Route 13 13 20 32 0 102 33 :=
  (Route.split 13 13 10 10 16 16 0 0 51 51 33 (Route.bc (Route.ab part740)) (Route.bc (Route.ab part740)))
private theorem part742 : Route 13 20 27 67 0 67 67 :=
  (Route.split 13 20 13 14 32 35 0 0 33 34 67 (Route.bc part741) (Route.bc part730))
private theorem part743 : Route 13 27 40 134 0 134 0 :=
  (Route.split 13 27 20 20 67 67 0 0 67 67 0 (Route.bc part742) (Route.bc part742))
private theorem part744 : Route 13 40 54 268 0 0 0 :=
  (Route.split 13 40 27 27 134 134 0 0 0 0 0 (Route.bc part743) (Route.bc part743))
theorem route_13_40_54 : Route 13 40 54 268 0 0 0 := part744
private theorem part745 : Route 3 3 6 0 6 8 2 :=
  (Route.split 3 3 3 3 0 0 3 3 4 4 2 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part287)))
private theorem part746 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 5 3 3 5 1 (Route.bc (Route.ab (Route.bc part101))) (Route.bc (Route.ab part101)))
private theorem part747 : Route 3 6 6 0 16 2 8 :=
  (Route.split 3 6 3 3 0 0 8 8 1 1 8 (Route.bc part746) (Route.bc part746))
private theorem part748 : Route 3 6 9 0 22 4 8 :=
  (Route.split 3 6 3 6 0 0 6 16 2 2 8 (Route.bc part745) part747)
private theorem part749 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part43)))
private theorem part750 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 3 3 0 0 1 0 5 6 3 (Route.bc part101) (Route.bc part749))
private theorem part751 : Route 3 6 6 0 2 6 11 :=
  (Route.split 3 6 3 3 0 0 1 1 3 3 11 (Route.bc part750) (Route.bc part750))
private theorem part752 : Route 3 6 9 0 3 9 11 :=
  (Route.split 3 6 3 6 0 0 1 2 3 6 11 (Route.bc part750) part751)
private theorem part753 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 part59 part65)
private theorem part754 : Route 3 4 9 2 0 11 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 0 0 2 2 11 (Route.bc (Route.ab part753)) (Route.bc (Route.ab part753))))
private theorem part755 : Route 3 6 9 3 0 10 6 :=
  (Route.bc (Route.split 3 9 2 4 1 2 0 0 2 4 10 (Route.bc (Route.ab part753)) (Route.bc part754)))
private theorem part756 : Route 6 6 9 3 0 19 17 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 0 3 9 10 11 6 0 (Route.bc (Route.ab part752)) (Route.bc (Route.ab part755)))))
private theorem part757 : Route 6 9 9 3 4 19 25 :=
  (Route.bc (Route.split 6 9 3 6 0 3 4 0 8 17 19 (Route.bc (Route.ab part748)) (Route.bc part756)))
private theorem part758 : Route 2 2 6 0 6 6 0 :=
  (Route.split 2 2 3 3 0 0 3 3 3 3 0 part8 part8)
private theorem part759 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part11) part16)
private theorem part760 : Route 2 4 6 1 9 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 6 3 0 0 5 (Route.bc part758) (Route.bc part759)))
private theorem part761 : Route 2 5 6 0 12 6 1 :=
  (Route.split 2 5 3 3 0 0 6 6 3 3 1 (Route.bc part258) (Route.bc part258))
private theorem part762 : Route 2 6 9 1 21 1 5 :=
  (Route.split 2 6 4 5 1 0 9 12 0 1 5 (Route.bc part760) (Route.bc part761))
private theorem part763 : Route 4 6 9 2 20 2 10 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 1 1 5 5 20 (Route.bc (Route.ab part762)) (Route.bc (Route.ab part762)))))
private theorem part764 : Route 6 6 9 3 3 19 15 :=
  (Route.bc (Route.split 6 9 2 4 1 2 1 2 5 10 19 (Route.bc (Route.ab part762)) (Route.bc (Route.ab part763))))
private theorem part765 : Route 6 9 10 5 5 25 17 :=
  (Route.split 6 9 4 6 2 3 2 3 10 15 17 (Route.bc (Route.ab part763)) (Route.bc part764))
private theorem part766 : Route 6 9 19 8 9 50 14 :=
  (Route.split 6 9 9 10 3 5 4 5 25 25 14 (Route.bc part757) part765)
private theorem part767 : Route 3 4 9 0 3 9 7 :=
  (Route.split 3 4 3 6 0 0 1 2 3 6 7 (Route.bc part41) part50)
private theorem part768 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc part486) (Route.bc part486))
private theorem part769 : Route 3 5 9 0 3 9 9 :=
  (Route.split 3 5 3 6 0 0 1 2 3 6 9 (Route.bc part486) part768)
private theorem part770 : Route 3 9 9 0 6 9 16 :=
  (Route.bc (Route.split 3 9 4 5 0 0 3 3 7 9 9 (Route.bc part767) (Route.bc part769)))
private theorem part771 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part147)))
private theorem part772 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part147)) (Route.bc part166))
private theorem part773 : Route 3 4 9 1 15 1 5 :=
  (Route.split 3 4 4 5 0 1 8 7 0 1 5 part771 part772)
private theorem part774 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part684 part298)
private theorem part775 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 1 1 2 1 7 (Route.bc part774) (Route.bc part685)))
private theorem part776 : Route 2 6 9 1 3 7 5 :=
  (Route.bc (Route.split 2 9 2 4 0 1 1 2 2 3 7 (Route.bc part774) (Route.bc part775)))
private theorem part777 : Route 4 6 9 2 2 14 10 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 7 7 5 5 2 (Route.bc (Route.ab part776)) (Route.bc (Route.ab part776)))))
private theorem part778 : Route 4 9 9 3 3 13 15 :=
  (Route.bc (Route.split 4 9 3 6 1 2 1 2 5 10 13 (Route.bc (Route.ab part773)) (Route.bc part777)))
private theorem part779 : Route 7 9 9 3 3 22 31 :=
  (Route.ab (Route.bc (Route.split 9 9 3 4 0 3 9 13 16 15 3 (Route.bc (Route.ab part770)) (Route.bc (Route.ab part778)))))
private theorem part780 : Route 3 5 9 3 5 6 5 :=
  (Route.split 3 5 4 5 2 1 2 3 2 4 5 (Route.bc part51) part139)
private theorem part781 : Route 3 9 10 3 8 14 6 :=
  (Route.split 3 9 5 5 0 3 3 5 9 5 6 (Route.bc part769) (Route.bc part780))
private theorem part782 : Route 2 4 10 1 4 7 3 :=
  (Route.split 2 4 5 5 0 1 2 2 4 3 3 part301 part300)
private theorem part783 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part298 part298)
private theorem part784 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part85) part324)
private theorem part785 : Route 2 3 10 1 3 7 2 :=
  (Route.split 2 3 5 5 1 0 0 3 4 3 2 part784 part556)
private theorem part786 : Route 2 5 10 1 5 7 4 :=
  (Route.bc (Route.split 2 10 2 3 0 1 2 3 2 2 7 (Route.bc part783) (Route.bc part785)))
private theorem part787 : Route 2 9 10 2 9 6 7 :=
  (Route.bc (Route.split 2 10 4 5 1 1 4 5 3 4 6 (Route.bc part782) (Route.bc part786)))
private theorem part788 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part85) (Route.bc part85))
private theorem part789 : Route 2 3 9 0 3 7 3 :=
  (Route.split 2 3 4 5 0 0 0 3 4 3 3 part788 part556)
private theorem part790 : Route 2 5 9 0 5 7 5 :=
  (Route.bc (Route.split 2 9 2 3 0 0 2 3 2 3 7 (Route.bc part683) (Route.bc part789)))
private theorem part791 : Route 2 3 9 1 3 6 2 :=
  (Route.split 2 3 4 5 1 0 0 3 3 3 2 part151 part556)
private theorem part792 : Route 2 5 9 1 5 6 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 2 3 2 2 6 (Route.bc part683) (Route.bc part791)))
private theorem part793 : Route 2 9 10 1 10 9 6 :=
  (Route.split 2 9 5 5 0 1 5 5 5 4 6 (Route.bc part790) (Route.bc part792))
private theorem part794 : Route 4 9 10 3 8 15 13 :=
  (Route.ab (Route.bc (Route.split 9 10 2 2 2 1 6 9 7 6 8 (Route.bc (Route.ab part787)) (Route.bc (Route.ab part793)))))
private theorem part795 : Route 7 9 10 6 5 29 19 :=
  (Route.ab (Route.bc (Route.split 9 10 3 4 3 3 14 15 6 13 5 (Route.bc (Route.ab part781)) (Route.bc (Route.ab part794)))))
private theorem part796 : Route 7 9 19 9 8 60 16 :=
  (Route.split 7 9 9 10 3 6 3 5 31 29 16 (Route.bc part779) part795)
private theorem part797 : Route 9 13 19 17 110 0 30 :=
  (Route.bc (Route.split 9 19 6 7 8 9 50 60 14 16 0 (Route.bc (Route.ab part766)) (Route.bc (Route.ab part796))))
private theorem part798 : Route 13 16 19 33 0 94 49 :=
  (Route.bc (Route.split 13 19 7 9 16 17 0 0 19 30 94 (Route.bc (Route.ab part702)) (Route.bc (Route.ab part797))))
private theorem part799 : Route 13 19 29 66 0 79 61 :=
  (Route.split 13 19 13 16 33 33 0 0 30 49 61 (Route.bc part577) (Route.bc part798))
private theorem part800 : Route 13 19 55 127 0 147 0 :=
  (Route.split 13 19 26 29 61 66 0 0 68 79 0 part614 part799)
private theorem part801 : Route 5 5 6 2 8 14 2 :=
  (Route.split 5 5 3 3 1 1 4 4 7 7 2 (Route.bc (Route.ab part139)) (Route.bc (Route.ab part139)))
private theorem part802 : Route 5 6 11 4 20 3 12 :=
  (Route.split 5 6 5 6 2 2 8 12 2 1 12 (Route.bc part801) part48)
private theorem part803 : Route 3 5 11 1 6 15 5 :=
  (Route.split 3 5 5 6 1 0 3 3 6 9 5 (Route.bc part465) part312)
private theorem part804 : Route 4 5 11 2 5 13 9 :=
  (Route.split 4 5 4 7 1 1 1 4 5 8 9 (Route.bc part199) part558)
private theorem part805 : Route 5 7 11 3 28 4 14 :=
  (Route.bc (Route.split 5 11 3 4 1 2 15 13 5 9 4 (Route.bc (Route.ab part803)) (Route.bc (Route.ab part804))))
private theorem part806 : Route 5 11 13 7 48 26 0 :=
  (Route.split 5 11 6 7 4 3 20 28 12 14 0 (Route.bc part802) (Route.bc part805))
private theorem part807 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part163 part21)
private theorem part808 : Route 2 3 11 1 3 8 2 :=
  (Route.split 2 3 5 6 1 0 0 3 4 4 2 part784 part807)
private theorem part809 : Route 3 6 11 2 28 2 6 :=
  (Route.bc (Route.split 3 11 2 4 1 1 8 20 2 4 2 (Route.bc (Route.ab part808)) (Route.bc part661)))
private theorem part810 : Route 3 3 5 0 2 3 6 :=
  (Route.split 3 3 2 3 0 0 1 1 1 2 6 (Route.bc (Route.ab part44)) part183)
private theorem part811 : Route 3 5 7 1 10 11 1 :=
  (Route.split 3 5 3 4 0 1 3 7 6 5 1 (Route.bc (Route.ab part810)) (Route.bc part772))
private theorem part812 : Route 3 3 6 0 2 4 6 :=
  (Route.split 3 3 3 3 0 0 1 1 2 2 6 part183 part183)
private theorem part813 : Route 3 6 7 1 13 11 1 :=
  (Route.split 3 6 3 4 0 1 4 9 6 5 1 (Route.bc (Route.ab part812)) (Route.bc part167))
private theorem part814 : Route 3 7 11 2 23 2 10 :=
  (Route.split 3 7 5 6 1 1 10 13 1 1 10 (Route.bc part811) (Route.bc part813))
private theorem part815 : Route 3 11 13 4 51 16 0 :=
  (Route.split 3 11 6 7 2 2 28 23 6 10 0 (Route.bc part809) (Route.bc part814))
private theorem part816 : Route 6 11 13 8 47 32 0 :=
  (Route.ab (Route.bc (Route.split 11 13 3 3 4 4 16 16 0 0 47 (Route.bc (Route.ab part815)) (Route.bc (Route.ab part815)))))
private theorem part817 : Route 11 11 13 15 40 58 0 :=
  (Route.ab (Route.bc (Route.split 11 13 5 6 7 8 26 32 0 0 40 (Route.bc (Route.ab part806)) (Route.bc (Route.ab part816)))))
private theorem part818 : Route 5 6 11 3 24 3 12 :=
  (Route.split 5 6 4 7 1 2 9 15 1 2 12 (Route.bc (Route.ab part517)) part518)
private theorem part819 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part82) part21)
private theorem part820 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part43)) part183)
private theorem part821 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part819)) (Route.bc part820)))
private theorem part822 : Route 3 5 11 1 5 9 8 :=
  (Route.split 3 5 5 6 1 0 3 2 3 6 8 part821 part768)
private theorem part823 : Route 2 2 11 0 2 9 2 :=
  (Route.split 2 2 5 6 0 0 1 1 4 5 2 part298 part86)
private theorem part824 : Route 2 5 11 1 5 8 4 :=
  (Route.bc (Route.split 2 11 2 3 0 1 2 3 2 2 8 (Route.bc part823) (Route.bc part808)))
private theorem part825 : Route 4 5 11 2 4 16 8 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 1 1 8 8 4 4 4 (Route.bc (Route.ab part824)) (Route.bc (Route.ab part824)))))
private theorem part826 : Route 5 7 11 3 25 3 16 :=
  (Route.bc (Route.split 5 11 3 4 1 2 9 16 8 8 3 (Route.bc (Route.ab part822)) (Route.bc (Route.ab part825))))
private theorem part827 : Route 5 11 13 6 49 28 0 :=
  (Route.split 5 11 6 7 3 3 24 25 12 16 0 (Route.bc part818) (Route.bc part826))
private theorem part828 : Route 11 11 13 14 41 60 0 :=
  (Route.ab (Route.bc (Route.split 11 13 5 6 6 8 28 32 0 0 41 (Route.bc (Route.ab part827)) (Route.bc (Route.ab part816)))))
private theorem part829 : Route 11 13 22 29 118 0 26 :=
  (Route.split 11 13 11 11 15 14 58 60 0 0 26 (Route.bc (Route.ab part817)) (Route.bc (Route.ab part828)))
private theorem part830 : Route 13 22 22 58 0 52 89 :=
  (Route.split 13 22 11 11 29 29 0 0 26 26 89 (Route.bc (Route.ab part829)) (Route.bc (Route.ab part829)))
private theorem part831 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part6) part42)
private theorem part832 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part831)) (Route.bc (Route.ab part831)))))
private theorem part833 : Route 2 3 11 0 19 2 2 :=
  (Route.split 2 3 5 6 0 0 10 9 0 2 2 part832 part176)
private theorem part834 : Route 2 5 11 0 28 2 4 :=
  (Route.bc (Route.split 2 11 2 3 0 0 9 19 2 2 2 (Route.bc (Route.ab part823)) (Route.bc part833)))
private theorem part835 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part385)) (Route.bc (Route.ab part399)))
private theorem part836 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part34) part63)
private theorem part837 : Route 3 4 5 1 8 4 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 5 3 1 1 4 (Route.bc (Route.ab part385)) (Route.bc (Route.ab part836))))
private theorem part838 : Route 3 5 6 1 13 3 4 :=
  (Route.split 3 5 2 4 0 1 5 8 1 2 4 (Route.bc (Route.ab part385)) (Route.bc part837))
private theorem part839 : Route 3 5 11 2 26 4 3 :=
  (Route.split 3 5 5 6 1 1 13 13 1 3 3 part835 part838)
private theorem part840 : Route 5 5 11 2 6 26 7 :=
  (Route.bc (Route.split 5 11 2 3 0 2 2 4 4 3 26 (Route.bc (Route.ab part834)) (Route.bc (Route.ab part839))))
private theorem part841 : Route 2 6 11 2 6 7 4 :=
  (Route.bc (Route.split 2 11 3 3 1 1 3 3 2 2 7 (Route.bc part808) (Route.bc part808)))
private theorem part842 : Route 3 4 6 2 2 8 2 :=
  (Route.split 3 4 3 3 1 1 1 1 4 4 2 (Route.bc part252) (Route.bc part252))
private theorem part843 : Route 3 6 6 3 3 3 7 :=
  (Route.split 3 6 2 4 1 2 1 2 1 2 7 (Route.bc (Route.ab part175)) (Route.bc part842))
private theorem part844 : Route 3 6 11 3 5 16 3 :=
  (Route.split 3 6 5 6 0 3 2 3 9 7 3 (Route.bc part768) (Route.bc part843))
private theorem part845 : Route 5 6 11 5 3 23 7 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 2 3 7 16 4 3 3 (Route.bc (Route.ab part841)) (Route.bc (Route.ab part844)))))
private theorem part846 : Route 5 11 11 7 9 14 21 :=
  (Route.split 5 11 5 6 2 5 6 3 7 7 21 (Route.bc part840) (Route.bc part845))
private theorem part847 : Route 2 5 5 0 15 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 2 2 15 (Route.bc (Route.ab part390)) (Route.bc (Route.ab part390)))))
private theorem part848 : Route 2 5 6 1 13 1 3 :=
  (Route.bc (Route.split 2 6 2 3 1 0 4 9 1 2 1 (Route.bc (Route.ab part83)) (Route.bc part176)))
private theorem part849 : Route 2 5 11 1 28 1 3 :=
  (Route.split 2 5 5 6 0 1 15 13 0 1 3 part847 part848)
private theorem part850 : Route 3 5 7 1 18 2 4 :=
  (Route.split 3 5 2 5 0 1 5 13 1 1 4 (Route.bc (Route.ab part385)) part835)
private theorem part851 : Route 3 5 11 1 28 4 4 :=
  (Route.split 3 5 4 7 0 1 10 18 2 2 4 (Route.bc part386) part850)
private theorem part852 : Route 5 5 11 2 5 27 7 :=
  (Route.bc (Route.split 5 11 2 3 1 1 1 4 3 4 27 (Route.bc (Route.ab part849)) (Route.bc (Route.ab part851))))
private theorem part853 : Route 5 8 11 3 42 4 12 :=
  (Route.bc (Route.split 5 11 3 5 1 2 15 27 5 7 4 (Route.bc (Route.ab part803)) (Route.bc (Route.ab part852))))
private theorem part854 : Route 2 5 6 0 5 4 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 2 3 2 3 4 (Route.bc part81) (Route.bc part807)))
private theorem part855 : Route 2 5 6 2 3 4 2 :=
  (Route.split 2 5 2 4 1 1 1 2 1 3 2 (Route.bc part299) (Route.bc part300))
private theorem part856 : Route 4 5 6 2 3 8 7 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 2 4 4 5 2 3 (Route.bc (Route.ab part854)) (Route.bc (Route.ab part855)))))
private theorem part857 : Route 4 6 6 2 2 8 10 :=
  (Route.bc (Route.split 4 6 3 3 1 1 1 1 5 5 8 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part167))))
private theorem part858 : Route 4 6 11 4 5 17 6 :=
  (Route.split 4 6 5 6 2 2 3 2 7 10 6 (Route.bc part856) (Route.bc part857))
private theorem part859 : Route 2 4 6 0 8 2 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 4 4 2 2 2 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part81))))
private theorem part860 : Route 4 6 6 1 4 7 12 :=
  (Route.bc (Route.split 4 6 2 4 0 1 2 2 4 8 7 (Route.bc (Route.ab part859)) (Route.bc part125)))
private theorem part861 : Route 4 6 11 2 7 22 6 :=
  (Route.split 4 6 5 6 1 1 3 4 10 12 6 (Route.bc part200) (Route.bc part860))
private theorem part862 : Route 6 8 11 6 39 3 12 :=
  (Route.bc (Route.split 6 11 4 4 4 2 17 22 6 6 3 (Route.bc (Route.ab part858)) (Route.bc (Route.ab part861))))
private theorem part863 : Route 8 11 11 9 7 24 36 :=
  (Route.split 8 11 5 6 3 6 4 3 12 12 36 (Route.bc (Route.ab part853)) (Route.bc (Route.ab part862)))
private theorem part864 : Route 11 11 13 16 38 57 0 :=
  (Route.split 11 11 5 8 7 9 14 24 21 36 0 (Route.bc (Route.ab part846)) (Route.bc (Route.ab part863)))
private theorem part865 : Route 11 13 22 31 78 0 42 :=
  (Route.split 11 13 11 11 16 15 38 40 0 0 42 (Route.bc part864) (Route.bc part817))
private theorem part866 : Route 11 13 33 46 118 0 27 :=
  (Route.split 11 13 11 22 15 31 40 78 0 0 27 (Route.bc part817) part865)
private theorem part867 : Route 3 5 6 0 16 6 2 :=
  (Route.split 3 5 3 3 0 0 8 8 3 3 2 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part138)))
private theorem part868 : Route 5 6 7 0 16 3 16 :=
  (Route.split 5 6 3 4 0 0 6 10 2 1 16 (Route.bc (Route.ab part867)) (Route.bc (Route.ab part47)))
private theorem part869 : Route 5 6 13 2 28 4 14 :=
  (Route.split 5 6 6 7 2 0 12 16 1 3 14 part48 part868)
private theorem part870 : Route 6 11 13 8 9 22 26 :=
  (Route.bc (Route.split 6 13 5 6 2 6 4 5 14 12 22 (Route.bc (Route.ab part869)) (Route.bc part653)))
private theorem part871 : Route 4 5 6 1 15 7 2 :=
  (Route.split 4 5 3 3 1 0 6 9 4 3 2 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part351)))
private theorem part872 : Route 5 6 10 3 19 3 13 :=
  (Route.split 5 6 4 6 1 2 7 12 2 1 13 (Route.bc (Route.ab part871)) part48)
private theorem part873 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part11 part80)
private theorem part874 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 3 3 2 1 1 (Route.bc (Route.ab part873)) (Route.bc (Route.ab part299))))
private theorem part875 : Route 2 5 6 1 9 5 1 :=
  (Route.split 2 5 2 4 0 1 3 6 2 3 1 (Route.bc (Route.ab part873)) (Route.bc part874))
private theorem part876 : Route 2 6 10 1 21 2 5 :=
  (Route.split 2 6 5 5 1 0 9 12 1 1 5 (Route.bc part875) (Route.bc part761))
private theorem part877 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part73)) (Route.bc part61))
private theorem part878 : Route 3 4 10 1 5 10 5 :=
  (Route.split 3 4 5 5 1 0 3 2 4 6 5 part877 part259)
private theorem part879 : Route 4 6 10 2 20 4 10 :=
  (Route.bc (Route.split 4 10 3 3 1 1 10 10 5 5 4 (Route.bc (Route.ab part878)) (Route.bc (Route.ab part878))))
private theorem part880 : Route 6 6 10 3 6 19 15 :=
  (Route.bc (Route.split 6 10 2 4 1 2 2 4 5 10 19 (Route.bc (Route.ab part876)) (Route.bc (Route.ab part879))))
private theorem part881 : Route 6 10 11 6 9 28 16 :=
  (Route.split 6 10 5 6 3 3 3 6 13 15 16 (Route.bc (Route.ab part872)) (Route.bc part880))
private theorem part882 : Route 5 6 10 2 22 2 14 :=
  (Route.split 5 6 4 6 0 2 10 12 1 1 14 (Route.bc (Route.ab part47)) part48)
private theorem part883 : Route 2 5 6 1 3 5 3 :=
  (Route.split 2 5 2 4 0 1 1 2 2 3 3 (Route.bc part298) (Route.bc part300))
private theorem part884 : Route 2 5 6 0 3 6 4 :=
  (Route.split 2 5 2 4 0 0 1 2 2 4 4 (Route.bc part298) (Route.bc part301))
private theorem part885 : Route 2 6 10 1 6 7 5 :=
  (Route.split 2 6 5 5 1 0 3 3 3 4 5 (Route.bc part883) (Route.bc part884))
private theorem part886 : Route 4 6 10 2 5 14 10 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 1 1 7 7 5 5 5 (Route.bc (Route.ab part885)) (Route.bc (Route.ab part885)))))
private theorem part887 : Route 6 6 10 3 4 21 15 :=
  (Route.ab (Route.bc (Route.split 6 10 2 4 1 2 7 14 5 10 4 (Route.bc (Route.ab part885)) (Route.bc (Route.ab part886)))))
private theorem part888 : Route 6 10 11 5 6 29 19 :=
  (Route.split 6 10 5 6 2 3 2 4 14 15 19 (Route.bc (Route.ab part882)) (Route.bc part887))
private theorem part889 : Route 6 11 20 11 15 35 23 :=
  (Route.split 6 11 10 10 6 5 9 6 16 19 23 (Route.bc part881) (Route.bc part888))
private theorem part890 : Route 6 11 33 19 24 57 15 :=
  (Route.split 6 11 13 20 8 11 9 15 22 35 15 part870 part889)
private theorem part891 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part788 part152)
private theorem part892 : Route 2 5 8 0 5 6 5 :=
  (Route.bc (Route.split 2 8 2 3 0 0 2 3 2 3 6 (Route.bc part150) (Route.bc part891)))
private theorem part893 : Route 4 5 8 1 4 13 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 0 7 6 3 5 4 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part892)))))
private theorem part894 : Route 5 7 8 2 19 3 16 :=
  (Route.bc (Route.split 5 8 3 4 1 1 6 13 8 8 3 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part893))))
private theorem part895 : Route 3 4 7 0 11 11 1 :=
  (Route.split 3 4 3 4 0 0 3 8 6 5 1 (Route.bc (Route.ab part45)) (Route.bc part225))
private theorem part896 : Route 2 3 7 1 10 4 0 :=
  (Route.split 2 3 3 4 1 0 3 7 2 2 0 (Route.bc part27) part197)
private theorem part897 : Route 3 4 7 2 8 9 0 :=
  (Route.bc (Route.split 3 7 2 2 1 1 4 4 0 0 9 (Route.bc (Route.ab part896)) (Route.bc (Route.ab part896))))
private theorem part898 : Route 3 7 8 2 19 1 9 :=
  (Route.split 3 7 4 4 0 2 11 8 1 0 9 (Route.bc part895) (Route.bc part897))
private theorem part899 : Route 6 7 8 4 17 2 18 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 2 2 1 1 9 9 17 (Route.bc (Route.ab part898)) (Route.bc (Route.ab part898)))))
private theorem part900 : Route 7 8 11 6 5 34 15 :=
  (Route.split 7 8 5 6 2 4 3 2 16 18 15 (Route.bc (Route.ab part894)) (Route.bc (Route.ab part899)))
private theorem part901 : Route 7 11 16 12 10 30 28 :=
  (Route.split 7 11 8 8 6 6 5 5 15 15 28 (Route.bc part900) (Route.bc part900))
private theorem part902 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part121 part82)
private theorem part903 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part902)) (Route.bc (Route.ab part298))))
private theorem part904 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 3 4 0 1 6 8 3 3 0 (Route.bc part258) (Route.bc part903))
private theorem part905 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part906 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part2 part905)
private theorem part907 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part906) (Route.bc part906)))
private theorem part908 : Route 1 3 7 0 9 4 0 :=
  (Route.split 1 3 3 4 0 0 3 6 2 2 0 (Route.bc part39) part165)
private theorem part909 : Route 1 5 7 0 15 4 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 6 9 0 0 4 (Route.bc part907) (Route.bc part908)))
private theorem part910 : Route 2 5 7 0 15 8 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 4 4 0 0 15 (Route.bc (Route.ab part909)) (Route.bc (Route.ab part909)))))
private theorem part911 : Route 4 5 7 1 14 14 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 0 6 8 0 0 14 (Route.bc (Route.ab part904)) (Route.bc (Route.ab part910)))))
private theorem part912 : Route 4 7 9 2 23 1 13 :=
  (Route.split 4 7 4 5 1 1 9 14 1 0 13 (Route.bc part434) (Route.bc part911))
private theorem part913 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part507)) (Route.bc (Route.ab part507))))
private theorem part914 : Route 3 7 9 2 5 11 7 :=
  (Route.split 3 7 4 5 0 2 2 3 6 5 7 (Route.bc part913) (Route.bc part676))
private theorem part915 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part120)) part199)
private theorem part916 : Route 3 4 5 0 6 3 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 3 3 3 3 3 (Route.bc (Route.ab part556)) (Route.bc (Route.ab part556))))
private theorem part917 : Route 4 4 5 1 1 5 9 :=
  (Route.split 4 4 2 3 0 1 1 0 2 3 9 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part282)))
private theorem part918 : Route 4 5 7 1 4 15 5 :=
  (Route.split 4 5 3 4 0 1 3 1 6 9 5 (Route.bc (Route.ab part916)) (Route.bc part917))
private theorem part919 : Route 4 7 9 2 5 10 14 :=
  (Route.split 4 7 4 5 1 1 1 4 5 5 14 (Route.bc part915) (Route.bc part918))
private theorem part920 : Route 7 7 9 4 3 21 21 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 2 2 11 10 7 14 3 (Route.bc (Route.ab part914)) (Route.bc (Route.ab part919)))))
private theorem part921 : Route 7 9 11 6 4 34 19 :=
  (Route.split 7 9 4 7 2 4 1 3 13 21 19 (Route.bc (Route.ab part912)) (Route.bc part920))
private theorem part922 : Route 7 11 17 12 9 34 28 :=
  (Route.split 7 11 8 9 6 6 5 4 15 19 28 (Route.bc part900) (Route.bc part921))
private theorem part923 : Route 7 11 33 24 19 64 16 :=
  (Route.split 7 11 16 17 12 12 10 9 30 34 16 part901 part922)
private theorem part924 : Route 11 13 33 43 121 0 31 :=
  (Route.bc (Route.split 11 33 6 7 19 24 57 64 15 16 0 (Route.bc (Route.ab part890)) (Route.bc (Route.ab part923))))
private theorem part925 : Route 13 22 33 89 0 75 58 :=
  (Route.bc (Route.split 13 33 11 11 46 43 0 0 27 31 75 (Route.bc (Route.ab part866)) (Route.bc (Route.ab part924))))
private theorem part926 : Route 13 22 55 147 0 127 0 :=
  (Route.split 13 22 22 33 58 89 0 0 52 75 0 part830 part925)
private theorem part927 : Route 13 41 55 274 0 0 0 :=
  (Route.bc (Route.split 13 55 19 22 127 147 0 0 0 0 0 (Route.bc part800) (Route.bc part926)))
theorem route_13_41_55 : Route 13 41 55 274 0 0 0 := part927
private theorem part928 : Route 3 4 5 0 4 7 4 :=
  (Route.bc (Route.split 3 5 2 2 0 0 2 2 2 2 7 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part64))))
private theorem part929 : Route 3 5 9 1 7 9 6 :=
  (Route.split 3 5 4 5 0 1 4 3 4 5 6 (Route.bc part928) part465)
private theorem part930 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part11 part34)
private theorem part931 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part873) (Route.bc part930)))
private theorem part932 : Route 3 4 5 1 4 2 6 :=
  (Route.split 3 4 2 3 0 1 2 2 1 1 6 (Route.bc (Route.ab part197)) (Route.bc part135))
private theorem part933 : Route 4 5 5 2 4 3 9 :=
  (Route.bc (Route.split 4 5 2 3 1 1 2 2 3 6 3 (Route.bc (Route.ab part931)) (Route.bc (Route.ab part932))))
private theorem part934 : Route 4 5 9 3 5 8 8 :=
  (Route.split 4 5 4 5 1 2 1 4 5 3 8 (Route.bc part199) part933)
private theorem part935 : Route 5 7 9 4 17 4 14 :=
  (Route.bc (Route.split 5 9 3 4 1 3 9 8 6 8 4 (Route.bc (Route.ab part929)) (Route.bc (Route.ab part934))))
private theorem part936 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part6) (Route.bc part26))
private theorem part937 : Route 2 3 4 2 5 0 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 1 0 0 0 0 5 (Route.bc (Route.ab part936)) (Route.bc (Route.ab part936)))))
private theorem part938 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 2 2 0 2 2 0 1 0 5 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part937)))
private theorem part939 : Route 4 4 4 0 2 4 10 :=
  (Route.split 4 4 2 2 0 0 1 1 2 2 10 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part283)))
private theorem part940 : Route 4 4 7 2 3 15 2 :=
  (Route.split 4 4 3 4 2 0 1 2 5 10 2 (Route.bc (Route.ab part938)) (Route.bc part939))
private theorem part941 : Route 4 7 7 3 23 2 6 :=
  (Route.bc (Route.split 4 7 3 4 1 2 8 15 4 2 2 (Route.bc (Route.ab part695)) (Route.bc (Route.ab part940))))
private theorem part942 : Route 5 7 7 2 24 3 10 :=
  (Route.bc (Route.split 5 7 3 4 1 1 9 15 5 5 3 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part918))))
private theorem part943 : Route 7 7 9 5 5 16 21 :=
  (Route.split 7 7 4 5 3 2 2 3 6 10 21 (Route.bc (Route.ab part941)) (Route.bc (Route.ab part942)))
private theorem part944 : Route 7 9 12 9 9 35 12 :=
  (Route.split 7 9 5 7 4 5 4 5 14 21 12 (Route.bc (Route.ab part935)) (Route.bc part943))
private theorem part945 : Route 3 5 7 2 9 9 1 :=
  (Route.split 3 5 3 4 1 1 5 4 3 6 1 (Route.bc (Route.ab part314)) (Route.bc part932))
private theorem part946 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part246)))
private theorem part947 : Route 3 3 5 0 2 5 5 :=
  (Route.split 3 3 2 3 0 0 1 1 2 3 5 (Route.bc (Route.ab part946)) part101)
private theorem part948 : Route 3 5 7 1 12 10 1 :=
  (Route.split 3 5 3 4 0 1 5 7 5 5 1 (Route.bc (Route.ab part947)) (Route.bc part772))
private theorem part949 : Route 3 7 10 3 21 2 8 :=
  (Route.split 3 7 5 5 2 1 9 12 1 1 8 (Route.bc part945) (Route.bc part948))
private theorem part950 : Route 2 3 7 0 10 5 1 :=
  (Route.split 2 3 3 4 0 0 3 7 3 2 1 (Route.bc part21) part197)
private theorem part951 : Route 3 3 7 1 6 9 1 :=
  (Route.split 3 3 3 4 0 1 3 3 4 5 1 (Route.bc (Route.ab part287)) part166)
private theorem part952 : Route 3 5 7 1 11 9 2 :=
  (Route.bc (Route.split 3 7 2 3 0 1 5 6 1 1 9 (Route.bc (Route.ab part950)) (Route.bc part951)))
private theorem part953 : Route 3 7 10 2 22 4 8 :=
  (Route.split 3 7 5 5 1 1 11 11 2 2 8 (Route.bc part952) (Route.bc part952))
private theorem part954 : Route 6 7 10 5 19 6 16 :=
  (Route.ab (Route.bc (Route.split 7 10 3 3 3 2 2 4 8 8 19 (Route.bc (Route.ab part949)) (Route.bc (Route.ab part953)))))
private theorem part955 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part101) (Route.bc part101))
private theorem part956 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part175)) (Route.bc part955)))
private theorem part957 : Route 3 6 10 2 6 8 8 :=
  (Route.split 3 6 5 5 1 1 3 3 4 4 8 (Route.bc part956) (Route.bc part956))
private theorem part958 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part119)) part224)
private theorem part959 : Route 2 4 6 1 12 2 1 :=
  (Route.split 2 4 3 3 0 1 7 5 1 1 1 (Route.bc part197) (Route.bc part73))
private theorem part960 : Route 4 4 6 1 3 12 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 1 2 3 1 12 (Route.bc (Route.ab part958)) (Route.bc (Route.ab part959))))
private theorem part961 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part16)))
private theorem part962 : Route 2 4 6 2 11 0 1 :=
  (Route.split 2 4 2 4 1 1 3 8 0 0 1 (Route.bc (Route.ab part16)) part961)
private theorem part963 : Route 4 4 6 2 1 11 4 :=
  (Route.bc (Route.split 4 6 2 2 2 0 0 1 1 3 11 (Route.bc (Route.ab part962)) (Route.bc (Route.ab part958))))
private theorem part964 : Route 4 6 6 2 2 7 11 :=
  (Route.split 4 6 2 4 0 2 1 1 3 4 11 (Route.bc (Route.ab part958)) (Route.bc part963))
private theorem part965 : Route 4 6 10 3 5 11 10 :=
  (Route.split 4 6 4 6 1 2 3 2 4 7 10 (Route.bc part960) part964)
private theorem part966 : Route 6 7 10 5 19 3 18 :=
  (Route.bc (Route.split 6 10 3 4 2 3 8 11 8 10 3 (Route.bc (Route.ab part957)) (Route.bc (Route.ab part965))))
private theorem part967 : Route 7 10 12 10 9 34 14 :=
  (Route.split 7 10 6 6 5 5 6 3 16 18 14 (Route.bc (Route.ab part954)) (Route.bc (Route.ab part966)))
private theorem part968 : Route 7 12 19 19 18 26 25 :=
  (Route.split 7 12 9 10 9 10 9 9 12 14 25 (Route.bc part944) (Route.bc part967))
private theorem part969 : Route 3 5 9 1 6 6 8 :=
  (Route.split 3 5 4 5 0 1 3 3 3 3 8 (Route.bc part351) part821)
private theorem part970 : Route 3 4 7 1 7 11 1 :=
  (Route.split 3 4 3 4 1 0 3 4 4 7 1 (Route.bc (Route.ab part252)) (Route.bc part606))
private theorem part971 : Route 3 7 9 2 10 5 10 :=
  (Route.split 3 7 4 5 1 1 7 3 1 4 10 (Route.bc part970) (Route.bc part334))
private theorem part972 : Route 3 9 12 3 16 18 4 :=
  (Route.split 3 9 5 7 1 2 6 10 8 10 4 (Route.bc part969) (Route.bc part971))
private theorem part973 : Route 4 4 12 2 6 24 3 :=
  (Route.split 4 4 6 6 1 1 3 3 12 12 3 part960 part960)
private theorem part974 : Route 2 4 6 0 14 2 2 :=
  (Route.split 2 4 3 3 0 0 7 7 1 1 2 (Route.bc part197) (Route.bc part197))
private theorem part975 : Route 3 4 6 1 13 1 3 :=
  (Route.split 3 4 2 4 0 1 4 9 1 0 3 (Route.bc (Route.ab part358)) part282)
private theorem part976 : Route 4 5 6 1 3 13 5 :=
  (Route.bc (Route.split 4 6 2 3 0 1 2 1 2 3 13 (Route.bc (Route.ab part974)) (Route.bc (Route.ab part975))))
private theorem part977 : Route 2 5 6 1 6 5 2 :=
  (Route.split 2 5 3 3 0 1 3 3 3 2 2 (Route.bc part556) (Route.bc part819))
private theorem part978 : Route 4 5 6 2 5 10 4 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 5 5 2 2 5 (Route.bc (Route.ab part977)) (Route.bc (Route.ab part977)))))
private theorem part979 : Route 4 5 12 3 8 23 3 :=
  (Route.split 4 5 6 6 1 2 3 5 13 10 3 part976 part978)
private theorem part980 : Route 4 9 12 5 14 21 6 :=
  (Route.bc (Route.split 4 12 4 5 2 3 6 8 3 3 21 (Route.bc part973) (Route.bc part979)))
private theorem part981 : Route 7 9 12 8 11 39 10 :=
  (Route.ab (Route.bc (Route.split 9 12 3 4 3 5 18 21 4 6 11 (Route.bc (Route.ab part972)) (Route.bc (Route.ab part980)))))
private theorem part982 : Route 5 6 7 2 22 9 2 :=
  (Route.bc (Route.split 5 7 3 3 1 1 11 11 1 1 9 (Route.bc (Route.ab part811)) (Route.bc (Route.ab part811))))
private theorem part983 : Route 5 6 7 3 20 8 2 :=
  (Route.bc (Route.split 5 7 3 3 2 1 9 11 1 1 8 (Route.bc (Route.ab part945)) (Route.bc (Route.ab part811))))
private theorem part984 : Route 5 7 12 5 42 4 6 :=
  (Route.split 5 7 6 6 2 3 22 20 2 2 6 (Route.bc part982) (Route.bc part983))
private theorem part985 : Route 7 10 12 10 8 37 12 :=
  (Route.bc (Route.split 7 12 5 5 5 5 4 4 6 6 37 (Route.bc (Route.ab part984)) (Route.bc (Route.ab part984))))
private theorem part986 : Route 7 12 19 18 19 22 29 :=
  (Route.split 7 12 9 10 8 10 11 8 10 12 29 (Route.bc part981) (Route.bc part985))
private theorem part987 : Route 12 14 19 37 48 0 54 :=
  (Route.bc (Route.split 12 19 7 7 19 18 26 22 25 29 0 (Route.bc (Route.ab part968)) (Route.bc (Route.ab part986))))
private theorem part988 : Route 3 3 7 1 5 10 1 :=
  (Route.split 3 3 3 4 0 1 3 2 4 6 1 (Route.bc (Route.ab part287)) part135)
private theorem part989 : Route 3 6 7 2 10 9 2 :=
  (Route.bc (Route.split 3 7 3 3 1 1 5 5 1 1 9 (Route.bc part988) (Route.bc part988)))
private theorem part990 : Route 3 7 9 3 15 3 8 :=
  (Route.split 3 7 3 6 1 2 5 10 1 2 8 (Route.bc part988) (Route.bc part989))
private theorem part991 : Route 3 3 4 2 1 3 2 :=
  (Route.split 3 3 2 2 1 1 0 1 2 1 2 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part35)))
private theorem part992 : Route 3 4 7 2 7 8 1 :=
  (Route.split 3 4 3 4 2 0 3 4 2 6 1 (Route.bc (Route.ab part991)) (Route.bc part482))
private theorem part993 : Route 3 7 9 3 18 3 7 :=
  (Route.split 3 7 4 5 2 1 7 11 1 2 7 (Route.bc part992) (Route.bc part952))
private theorem part994 : Route 3 9 14 6 33 15 0 :=
  (Route.split 3 9 7 7 3 3 15 18 8 7 0 (Route.bc part990) (Route.bc part993))
private theorem part995 : Route 3 5 14 3 20 18 0 :=
  (Route.split 3 5 7 7 1 2 11 9 9 9 0 part952 part945)
private theorem part996 : Route 3 10 14 6 40 15 0 :=
  (Route.bc (Route.split 3 14 5 5 3 3 20 20 0 0 15 (Route.bc part995) (Route.bc part995)))
private theorem part997 : Route 3 14 19 12 73 0 9 :=
  (Route.split 3 14 9 10 6 6 33 40 0 0 9 (Route.bc part994) (Route.bc part996))
private theorem part998 : Route 6 14 19 24 61 0 18 :=
  (Route.ab (Route.bc (Route.split 14 19 3 3 12 12 0 0 9 9 61 (Route.bc (Route.ab part997)) (Route.bc (Route.ab part997)))))
private theorem part999 : Route 12 14 19 48 37 0 36 :=
  (Route.ab (Route.bc (Route.split 14 19 6 6 24 24 0 0 18 18 37 (Route.bc (Route.ab part998)) (Route.bc (Route.ab part998)))))
private theorem part1000 : Route 14 19 24 85 0 90 0 :=
  (Route.split 14 19 12 12 37 48 0 0 54 36 0 (Route.bc (Route.ab part987)) (Route.bc (Route.ab part999)))
private theorem part1001 : Route 3 3 6 1 2 9 2 :=
  (Route.split 3 3 3 3 0 1 1 1 5 4 2 (Route.bc part101) (Route.bc part349))
private theorem part1002 : Route 3 5 6 2 3 8 3 :=
  (Route.bc (Route.split 3 6 2 3 1 1 1 2 1 2 8 (Route.bc (Route.ab part175)) (Route.bc part1001)))
private theorem part1003 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part116))))
private theorem part1004 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part119)) part1003)
private theorem part1005 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part80) part419)
private theorem part1006 : Route 3 4 6 0 12 3 4 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 2 2 3 (Route.bc (Route.ab part1005)) (Route.bc (Route.ab part1005))))
private theorem part1007 : Route 4 5 6 1 4 11 6 :=
  (Route.bc (Route.split 4 6 2 3 1 0 1 3 2 4 11 (Route.bc (Route.ab part1004)) (Route.bc (Route.ab part1006))))
private theorem part1008 : Route 5 6 7 3 19 9 2 :=
  (Route.split 5 6 3 4 2 1 8 11 3 6 2 (Route.bc (Route.ab part1002)) (Route.bc (Route.ab part1007)))
private theorem part1009 : Route 3 3 5 0 3 4 5 :=
  (Route.split 3 3 2 3 0 0 2 1 1 3 5 (Route.bc (Route.ab (Route.bc part946))) part101)
private theorem part1010 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part10 part57)
private theorem part1011 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part1010)) (Route.bc part299)))
private theorem part1012 : Route 3 4 5 1 6 2 5 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 3 2 3 2 (Route.bc (Route.ab part1011)) (Route.bc (Route.ab part556))))
private theorem part1013 : Route 3 5 7 1 10 10 2 :=
  (Route.split 3 5 3 4 0 1 4 6 5 5 2 (Route.bc (Route.ab part1009)) (Route.bc part1012))
private theorem part1014 : Route 5 6 7 3 19 8 3 :=
  (Route.bc (Route.split 5 7 3 3 2 1 9 10 1 2 8 (Route.bc (Route.ab part945)) (Route.bc (Route.ab part1013))))
private theorem part1015 : Route 6 7 10 6 17 5 16 :=
  (Route.split 6 7 5 5 3 3 9 8 2 3 16 (Route.bc (Route.ab part1008)) (Route.bc (Route.ab part1014)))
private theorem part1016 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part35)) part287)
private theorem part1017 : Route 3 3 10 2 5 9 2 :=
  (Route.split 3 3 5 5 1 1 3 2 4 5 2 part1016 part314)
private theorem part1018 : Route 2 3 10 1 6 5 2 :=
  (Route.split 2 3 5 5 0 1 3 3 3 2 2 part556 part819)
private theorem part1019 : Route 3 4 10 2 10 5 4 :=
  (Route.bc (Route.split 3 10 2 2 1 1 5 5 2 2 5 (Route.bc (Route.ab part1018)) (Route.bc (Route.ab part1018))))
private theorem part1020 : Route 3 7 10 4 19 3 6 :=
  (Route.bc (Route.split 3 10 3 4 2 2 9 10 2 4 3 (Route.bc (Route.ab part1017)) (Route.bc part1019)))
private theorem part1021 : Route 3 5 7 1 14 10 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 4 6 0 0 14 (Route.bc (Route.ab part909)) (Route.bc (Route.ab part904)))))
private theorem part1022 : Route 3 4 5 0 3 4 7 :=
  (Route.split 3 4 2 3 0 0 2 1 1 3 7 (Route.bc (Route.ab part197)) (Route.bc part41))
private theorem part1023 : Route 3 5 7 1 7 10 3 :=
  (Route.split 3 5 3 4 1 0 4 3 3 7 3 (Route.bc (Route.ab part1016)) (Route.bc part1022))
private theorem part1024 : Route 3 7 10 2 21 3 9 :=
  (Route.split 3 7 5 5 1 1 14 7 0 3 9 (Route.bc part1021) (Route.bc part1023))
private theorem part1025 : Route 6 7 10 6 17 6 15 :=
  (Route.ab (Route.bc (Route.split 7 10 3 3 4 2 3 3 6 9 17 (Route.bc (Route.ab part1020)) (Route.bc (Route.ab part1024)))))
private theorem part1026 : Route 7 10 12 12 11 31 11 :=
  (Route.split 7 10 6 6 6 6 5 6 16 15 11 (Route.bc (Route.ab part1015)) (Route.bc (Route.ab part1025)))
private theorem part1027 : Route 2 3 6 1 8 2 1 :=
  (Route.split 2 3 3 3 1 0 3 5 1 1 1 part35 part946)
private theorem part1028 : Route 3 4 6 1 4 8 3 :=
  (Route.bc (Route.split 3 6 2 2 1 0 2 2 1 2 8 (Route.bc (Route.ab part1027)) (Route.bc (Route.ab part176))))
private theorem part1029 : Route 2 2 6 0 3 6 1 :=
  (Route.split 2 2 2 4 0 0 1 2 2 4 1 (Route.bc part11) part196)
private theorem part1030 : Route 2 4 6 0 12 3 2 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 1 1 3 (Route.bc (Route.ab part1029)) (Route.bc (Route.ab part1029))))
private theorem part1031 : Route 4 4 6 1 4 11 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 3 1 2 2 11 (Route.bc (Route.ab part1030)) (Route.bc (Route.ab part1004))))
private theorem part1032 : Route 4 6 7 2 19 7 3 :=
  (Route.split 4 6 3 4 1 1 8 11 3 4 3 (Route.bc (Route.ab part1028)) (Route.bc (Route.ab part1031)))
private theorem part1033 : Route 2 3 6 1 6 3 1 :=
  (Route.split 2 3 3 3 0 1 3 3 2 1 1 part63 part35)
private theorem part1034 : Route 3 4 6 2 4 5 3 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 3 2 1 5 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part1033))))
private theorem part1035 : Route 3 6 6 3 5 4 5 :=
  (Route.bc (Route.split 3 6 2 4 1 2 1 4 2 3 4 (Route.bc (Route.ab part28)) (Route.bc part1034)))
private theorem part1036 : Route 3 4 6 1 5 4 5 :=
  (Route.split 3 4 3 3 0 1 2 3 3 1 5 (Route.bc part61) (Route.bc part166))
private theorem part1037 : Route 3 4 6 0 6 3 7 :=
  (Route.split 3 4 2 4 0 0 2 4 1 2 7 (Route.bc (Route.ab part197)) part606)
private theorem part1038 : Route 4 6 6 1 7 5 12 :=
  (Route.bc (Route.split 4 6 3 3 1 0 4 3 5 7 5 (Route.bc (Route.ab part1036)) (Route.bc (Route.ab part1037))))
private theorem part1039 : Route 6 6 7 4 9 17 4 :=
  (Route.split 6 6 3 4 3 1 4 5 5 12 4 (Route.bc (Route.ab part1035)) (Route.bc (Route.ab part1038)))
private theorem part1040 : Route 6 7 10 6 16 7 15 :=
  (Route.split 6 7 4 6 2 4 7 9 3 4 15 (Route.bc (Route.ab part1032)) (Route.bc part1039))
private theorem part1041 : Route 5 6 7 2 21 9 3 :=
  (Route.bc (Route.split 5 7 3 3 1 1 10 11 2 1 9 (Route.bc (Route.ab part1013)) (Route.bc (Route.ab part811))))
private theorem part1042 : Route 6 7 10 5 17 5 18 :=
  (Route.split 6 7 5 5 3 2 8 9 2 3 18 (Route.bc (Route.ab part983)) (Route.bc (Route.ab part1041)))
private theorem part1043 : Route 7 10 12 11 12 33 11 :=
  (Route.split 7 10 6 6 6 5 7 5 15 18 11 (Route.bc (Route.ab part1040)) (Route.bc (Route.ab part1042)))
private theorem part1044 : Route 10 12 14 23 64 22 0 :=
  (Route.split 10 12 7 7 12 11 31 33 11 11 0 (Route.bc (Route.ab part1026)) (Route.bc (Route.ab part1043)))
private theorem part1045 : Route 3 3 6 0 4 10 2 :=
  (Route.split 3 3 3 3 0 0 1 3 6 4 2 (Route.bc part183) (Route.bc (Route.ab part287)))
private theorem part1046 : Route 3 5 6 1 5 9 3 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 4 1 2 9 (Route.bc (Route.ab part175)) (Route.bc part1045)))
private theorem part1047 : Route 3 4 5 2 4 2 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 2 2 2 2 (Route.bc (Route.ab part819)) (Route.bc (Route.ab part819))))
private theorem part1048 : Route 3 3 4 0 4 7 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 0 3 4 0 1 4 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part358)))))
private theorem part1049 : Route 3 4 5 0 6 2 7 :=
  (Route.split 3 4 2 3 0 0 2 4 1 1 7 (Route.bc (Route.ab part197)) (Route.bc part1048))
private theorem part1050 : Route 4 5 6 2 4 11 4 :=
  (Route.split 4 5 3 3 2 0 2 2 4 7 4 (Route.bc (Route.ab part1047)) (Route.bc (Route.ab part1049)))
private theorem part1051 : Route 5 6 7 3 20 7 3 :=
  (Route.split 5 6 3 4 1 2 9 11 3 4 3 (Route.bc (Route.ab part1046)) (Route.bc (Route.ab part1050)))
private theorem part1052 : Route 6 7 10 6 15 5 17 :=
  (Route.split 6 7 5 5 3 3 8 7 2 3 17 (Route.bc (Route.ab part983)) (Route.bc (Route.ab part1051)))
private theorem part1053 : Route 6 10 14 11 34 33 0 :=
  (Route.split 6 10 7 7 6 5 15 19 17 16 0 (Route.bc part1052) (Route.bc part954))
private theorem part1054 : Route 10 12 14 22 66 23 0 :=
  (Route.bc (Route.split 10 14 6 6 11 11 33 33 0 0 23 (Route.bc (Route.ab part1053)) (Route.bc (Route.ab part1053))))
private theorem part1055 : Route 10 14 24 45 130 0 0 :=
  (Route.split 10 14 12 12 23 22 64 66 0 0 0 (Route.bc part1044) (Route.bc part1054))
private theorem part1056 : Route 14 20 24 90 0 85 0 :=
  (Route.bc (Route.split 14 24 10 10 45 45 0 0 0 0 85 (Route.bc (Route.ab part1055)) (Route.bc (Route.ab part1055))))
private theorem part1057 : Route 14 24 39 175 0 0 0 :=
  (Route.split 14 24 19 20 85 90 0 0 0 0 0 (Route.bc part1000) (Route.bc part1056))
theorem route_14_24_39 : Route 14 24 39 175 0 0 0 := part1057
private theorem part1058 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part97)) (Route.bc part191))
private theorem part1059 : Route 3 5 6 2 4 6 4 :=
  (Route.split 3 5 3 3 1 1 2 2 3 3 4 (Route.bc part314) (Route.bc part314))
private theorem part1060 : Route 3 6 9 3 7 8 5 :=
  (Route.split 3 6 4 5 1 2 3 4 4 4 5 (Route.bc part1058) (Route.bc part1059))
private theorem part1061 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part80) part134)
private theorem part1062 : Route 2 6 6 1 6 3 5 :=
  (Route.split 2 6 3 3 0 1 3 3 2 1 5 (Route.bc part1005) (Route.bc part1061))
private theorem part1063 : Route 2 6 9 1 9 5 5 :=
  (Route.split 2 6 3 6 0 1 3 6 2 3 5 (Route.bc part1005) part1062)
private theorem part1064 : Route 4 6 9 2 8 10 10 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 5 5 5 5 8 (Route.bc (Route.ab part1063)) (Route.bc (Route.ab part1063)))))
private theorem part1065 : Route 6 7 9 5 18 5 15 :=
  (Route.bc (Route.split 6 9 3 4 3 2 8 10 5 10 5 (Route.bc (Route.ab part1060)) (Route.bc (Route.ab part1064))))
private theorem part1066 : Route 2 3 9 1 9 2 2 :=
  (Route.split 2 3 4 5 1 0 3 6 1 1 2 part93 part258)
private theorem part1067 : Route 3 4 9 2 4 8 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 2 2 2 2 8 (Route.bc (Route.ab part1066)) (Route.bc (Route.ab part1066))))
private theorem part1068 : Route 3 6 9 3 6 7 6 :=
  (Route.bc (Route.split 3 9 2 4 1 2 2 4 2 4 7 (Route.bc (Route.ab part1066)) (Route.bc part1067)))
private theorem part1069 : Route 4 5 6 2 2 10 6 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 5 5 3 3 2 (Route.bc (Route.ab part883)) (Route.bc (Route.ab part883)))))
private theorem part1070 : Route 4 6 9 3 6 10 9 :=
  (Route.split 4 6 4 5 1 2 4 2 4 6 9 (Route.bc part1031) (Route.bc part1069))
private theorem part1071 : Route 6 7 9 6 17 3 15 :=
  (Route.bc (Route.split 6 9 3 4 3 3 7 10 6 9 3 (Route.bc (Route.ab part1068)) (Route.bc (Route.ab part1070))))
private theorem part1072 : Route 7 9 12 11 8 30 12 :=
  (Route.split 7 9 6 6 5 6 5 3 15 15 12 (Route.bc (Route.ab part1065)) (Route.bc (Route.ab part1071)))
private theorem part1073 : Route 9 12 14 19 69 22 0 :=
  (Route.split 9 12 7 7 8 11 39 30 10 12 0 (Route.bc (Route.ab part981)) (Route.bc (Route.ab part1072)))
private theorem part1074 : Route 9 12 14 18 70 24 0 :=
  (Route.split 9 12 7 7 9 9 35 35 12 12 0 (Route.bc (Route.ab part944)) (Route.bc (Route.ab part944)))
private theorem part1075 : Route 12 14 18 37 46 0 51 :=
  (Route.split 12 14 9 9 19 18 22 24 0 0 51 (Route.bc (Route.ab part1073)) (Route.bc (Route.ab part1074)))
private theorem part1076 : Route 7 7 18 10 10 32 16 :=
  (Route.split 7 7 9 9 5 5 5 5 16 16 16 part943 part943)
private theorem part1077 : Route 3 3 8 1 4 8 3 :=
  (Route.split 3 3 3 5 0 1 2 2 3 5 3 part287 part314)
private theorem part1078 : Route 3 4 8 1 9 4 5 :=
  (Route.split 3 4 4 4 1 0 5 4 1 3 5 part148 part482)
private theorem part1079 : Route 3 7 8 2 17 3 8 :=
  (Route.bc (Route.split 3 8 3 4 1 1 8 9 3 5 3 (Route.bc (Route.ab part1077)) (Route.bc part1078)))
private theorem part1080 : Route 3 4 8 1 5 7 5 :=
  (Route.split 3 4 3 5 0 1 2 3 3 4 5 (Route.bc part61) part877)
private theorem part1081 : Route 2 4 4 1 4 1 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 2 2 2 1 1 (Route.bc part549) (Route.bc (Route.ab part116))))
private theorem part1082 : Route 2 4 8 1 10 2 3 :=
  (Route.split 2 4 4 4 0 1 6 4 1 1 3 part123 part1081)
private theorem part1083 : Route 4 4 8 2 4 9 6 :=
  (Route.bc (Route.split 4 8 2 2 1 1 2 2 3 3 9 (Route.bc (Route.ab part1082)) (Route.bc (Route.ab part1082))))
private theorem part1084 : Route 4 7 8 3 16 3 11 :=
  (Route.bc (Route.split 4 8 3 4 1 2 7 9 5 6 3 (Route.bc (Route.ab part1080)) (Route.bc (Route.ab part1083))))
private theorem part1085 : Route 7 7 8 5 6 14 19 :=
  (Route.bc (Route.split 7 8 3 4 2 3 3 3 8 11 14 (Route.bc (Route.ab part1079)) (Route.bc (Route.ab part1084))))
private theorem part1086 : Route 3 3 7 1 4 11 1 :=
  (Route.split 3 3 3 4 0 1 1 3 6 5 1 (Route.bc part183) part166)
private theorem part1087 : Route 3 5 7 2 5 10 2 :=
  (Route.bc (Route.split 3 7 2 3 1 1 1 4 1 1 10 (Route.bc (Route.ab part332)) (Route.bc part1086)))
private theorem part1088 : Route 2 5 7 1 6 5 3 :=
  (Route.split 2 5 3 4 0 1 4 2 2 3 3 (Route.bc part663) (Route.bc part300))
private theorem part1089 : Route 4 5 7 2 5 10 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 5 5 3 3 5 (Route.bc (Route.ab part1088)) (Route.bc (Route.ab part1088)))))
private theorem part1090 : Route 5 7 7 4 20 3 8 :=
  (Route.bc (Route.split 5 7 3 4 2 2 10 10 2 6 3 (Route.bc (Route.ab part1087)) (Route.bc (Route.ab part1089))))
private theorem part1091 : Route 3 5 7 2 6 8 3 :=
  (Route.split 3 5 3 4 1 1 3 3 3 5 3 (Route.bc part1016) (Route.bc part877))
private theorem part1092 : Route 2 5 7 1 7 6 2 :=
  (Route.split 2 5 3 4 0 1 3 4 3 3 2 (Route.bc part556) (Route.bc part931))
private theorem part1093 : Route 4 5 7 2 6 12 4 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 6 6 2 2 6 (Route.bc (Route.ab part1092)) (Route.bc (Route.ab part1092)))))
private theorem part1094 : Route 5 7 7 4 20 4 7 :=
  (Route.bc (Route.split 5 7 3 4 2 2 8 12 3 4 4 (Route.bc (Route.ab part1091)) (Route.bc (Route.ab part1093))))
private theorem part1095 : Route 7 7 10 8 7 15 16 :=
  (Route.split 7 7 5 5 4 4 3 4 8 7 16 (Route.bc (Route.ab part1090)) (Route.bc (Route.ab part1094)))
private theorem part1096 : Route 7 7 18 13 13 29 11 :=
  (Route.split 7 7 8 10 5 8 6 7 14 15 11 part1085 part1095)
private theorem part1097 : Route 7 14 18 23 23 19 27 :=
  (Route.bc (Route.split 7 18 7 7 10 13 10 13 16 11 19 (Route.bc part1076) (Route.bc part1096)))
private theorem part1098 : Route 3 4 7 1 5 9 3 :=
  (Route.split 3 4 3 4 1 0 1 4 4 5 3 (Route.bc part252) (Route.bc part98))
private theorem part1099 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 1 0 0 2 1 1 2 (Route.bc part82) (Route.bc part246))
private theorem part1100 : Route 3 4 4 1 4 2 5 :=
  (Route.bc (Route.split 3 4 2 2 1 0 2 2 2 3 2 (Route.bc (Route.ab part1099)) (Route.bc (Route.ab part152))))
private theorem part1101 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part54)))
private theorem part1102 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part1101)))
private theorem part1103 : Route 2 2 2 0 1 1 3 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 3 (Route.bc (Route.ab part1102)) (Route.bc (Route.ab (Route.bc part1102))))
private theorem part1104 : Route 2 2 4 0 2 5 1 :=
  (Route.split 2 2 2 2 0 0 1 1 3 2 1 (Route.bc part1103) (Route.bc part11))
private theorem part1105 : Route 2 4 4 0 5 1 5 :=
  (Route.split 2 4 2 2 0 0 3 2 0 1 5 (Route.bc part119) (Route.bc part1104))
private theorem part1106 : Route 4 4 4 1 2 4 8 :=
  (Route.bc (Route.split 4 4 2 2 1 0 1 1 3 5 4 (Route.bc (Route.ab part1081)) (Route.bc (Route.ab part1105))))
private theorem part1107 : Route 4 4 7 2 4 13 3 :=
  (Route.split 4 4 3 4 1 1 2 2 5 8 3 (Route.bc (Route.ab part1100)) (Route.bc part1106))
private theorem part1108 : Route 4 7 7 3 22 3 6 :=
  (Route.bc (Route.split 4 7 3 4 1 2 9 13 3 3 3 (Route.bc (Route.ab part1098)) (Route.bc (Route.ab part1107))))
private theorem part1109 : Route 2 4 4 0 6 2 3 :=
  (Route.split 2 4 2 2 0 0 3 3 1 1 3 (Route.bc part223) (Route.bc part223))
private theorem part1110 : Route 3 4 4 1 5 2 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 2 3 3 1 2 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part134))))
private theorem part1111 : Route 4 4 5 1 4 7 5 :=
  (Route.split 4 4 2 3 0 1 2 2 3 4 5 (Route.bc (Route.ab part1109)) (Route.bc (Route.ab part1110)))
private theorem part1112 : Route 4 5 7 2 9 11 3 :=
  (Route.split 4 5 3 4 1 1 2 7 6 5 3 (Route.bc (Route.ab part932)) (Route.bc (Route.ab part1111)))
private theorem part1113 : Route 5 7 7 3 22 4 8 :=
  (Route.split 5 7 3 4 1 2 11 11 1 3 8 (Route.bc (Route.ab part811)) (Route.bc (Route.ab part1112)))
private theorem part1114 : Route 7 7 9 6 7 14 19 :=
  (Route.split 7 7 4 5 3 3 3 4 6 8 19 (Route.bc (Route.ab part1108)) (Route.bc (Route.ab part1113)))
private theorem part1115 : Route 3 7 9 2 9 8 8 :=
  (Route.split 3 7 4 5 1 1 5 4 3 5 8 (Route.bc part1098) (Route.bc part353))
private theorem part1116 : Route 2 4 7 1 15 2 1 :=
  (Route.split 2 4 3 4 0 1 7 8 1 1 1 (Route.bc part197) part117)
private theorem part1117 : Route 4 4 7 2 4 14 2 :=
  (Route.bc (Route.split 4 7 2 2 1 1 2 2 1 1 14 (Route.bc (Route.ab part1116)) (Route.bc (Route.ab part1116))))
private theorem part1118 : Route 4 7 9 3 8 7 13 :=
  (Route.split 4 7 4 5 2 1 4 4 2 5 13 (Route.bc part1117) (Route.bc part918))
private theorem part1119 : Route 7 7 9 5 6 15 21 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 2 3 8 7 8 13 6 (Route.bc (Route.ab part1115)) (Route.bc (Route.ab part1118)))))
private theorem part1120 : Route 7 9 14 11 13 40 9 :=
  (Route.split 7 9 7 7 6 5 7 6 19 21 9 (Route.bc part1114) (Route.bc part1119))
private theorem part1121 : Route 2 3 4 0 4 3 2 :=
  (Route.split 2 3 2 2 0 0 1 3 2 1 2 (Route.bc part80) (Route.bc (Route.ab part246)))
private theorem part1122 : Route 3 4 4 0 3 4 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 3 4 2 4 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part1121))))
private theorem part1123 : Route 4 4 4 2 1 3 7 :=
  (Route.split 4 4 2 2 1 1 0 1 2 1 7 (Route.bc (Route.ab part961)) (Route.bc (Route.ab part117)))
private theorem part1124 : Route 4 4 7 2 7 13 1 :=
  (Route.split 4 4 3 4 0 2 4 3 6 7 1 (Route.bc (Route.ab part1122)) (Route.bc (Route.ab part1123)))
private theorem part1125 : Route 4 7 9 4 17 2 11 :=
  (Route.split 4 7 4 5 2 2 7 10 1 1 11 (Route.bc part1124) (Route.bc part473))
private theorem part1126 : Route 7 7 9 7 5 14 18 :=
  (Route.bc (Route.split 7 9 3 4 3 4 3 2 7 11 14 (Route.bc (Route.ab part993)) (Route.bc (Route.ab part1125))))
private theorem part1127 : Route 7 9 14 12 10 39 9 :=
  (Route.split 7 9 7 7 5 7 5 5 21 18 9 (Route.bc part943) (Route.bc part1126))
private theorem part1128 : Route 7 14 18 23 23 18 28 :=
  (Route.split 7 14 9 9 11 12 13 10 9 9 28 (Route.bc part1120) (Route.bc part1127))
private theorem part1129 : Route 14 14 18 46 0 37 55 :=
  (Route.ab (Route.bc (Route.split 14 18 7 7 23 23 19 18 27 28 0 (Route.bc (Route.ab part1097)) (Route.bc (Route.ab part1128)))))
private theorem part1130 : Route 14 18 26 83 0 106 0 :=
  (Route.split 14 18 12 14 37 46 0 0 51 55 0 (Route.bc (Route.ab part1075)) (Route.bc part1129))
private theorem part1131 : Route 5 7 13 6 42 6 5 :=
  (Route.split 5 7 6 7 3 3 20 22 2 4 5 (Route.bc part983) part1113)
private theorem part1132 : Route 3 6 7 1 21 7 1 :=
  (Route.split 3 6 3 4 0 1 10 11 3 4 1 (Route.bc (Route.ab part955)) (Route.bc part603))
private theorem part1133 : Route 3 6 7 2 20 4 2 :=
  (Route.bc (Route.split 3 7 3 3 1 1 10 10 1 1 4 (Route.bc (Route.ab part988)) (Route.bc (Route.ab part988))))
private theorem part1134 : Route 6 6 7 3 11 19 3 :=
  (Route.bc (Route.split 6 7 3 3 1 2 7 4 1 2 19 (Route.bc (Route.ab part1132)) (Route.bc (Route.ab part1133))))
private theorem part1135 : Route 3 6 7 2 5 8 5 :=
  (Route.split 3 6 2 5 1 1 1 4 2 6 5 (Route.bc (Route.ab part28)) (Route.bc part67))
private theorem part1136 : Route 3 4 6 1 6 2 6 :=
  (Route.split 3 4 3 3 0 1 4 2 1 1 6 (Route.bc part1048) (Route.bc part135))
private theorem part1137 : Route 2 4 4 0 4 3 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 3 0 0 3 4 (Route.bc (Route.ab (Route.bc part480))) (Route.bc (Route.ab part480)))))
private theorem part1138 : Route 4 4 4 0 3 4 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 3 6 3 4 (Route.bc (Route.ab part481)) (Route.bc (Route.ab part1137))))
private theorem part1139 : Route 4 4 6 1 3 6 8 :=
  (Route.split 4 4 2 4 1 0 0 3 2 4 8 (Route.bc (Route.ab part961)) part1138)
private theorem part1140 : Route 4 6 7 2 5 14 5 :=
  (Route.split 4 6 3 4 1 1 2 3 6 8 5 (Route.bc (Route.ab part1136)) (Route.bc part1139))
private theorem part1141 : Route 6 7 7 4 22 3 10 :=
  (Route.bc (Route.split 6 7 3 4 2 2 8 14 5 5 3 (Route.bc (Route.ab part1135)) (Route.bc (Route.ab part1140))))
private theorem part1142 : Route 6 7 13 7 41 6 7 :=
  (Route.split 6 7 6 7 3 4 19 22 3 3 7 (Route.bc (Route.ab part1134)) part1141)
private theorem part1143 : Route 7 11 13 13 12 35 12 :=
  (Route.bc (Route.split 7 13 5 6 6 7 6 6 5 7 35 (Route.bc (Route.ab part1131)) (Route.bc (Route.ab part1142))))
private theorem part1144 : Route 1 3 6 0 3 5 0 :=
  (Route.split 1 3 3 3 0 0 0 3 3 2 0 (Route.bc part162) (Route.bc part39))
private theorem part1145 : Route 3 3 6 0 3 11 2 :=
  (Route.ab (Route.bc (Route.split 3 6 1 2 0 0 5 6 0 2 3 (Route.bc (Route.ab part1144)) (Route.bc (Route.ab part1005)))))
private theorem part1146 : Route 3 6 7 1 4 5 10 :=
  (Route.split 3 6 3 4 0 1 3 1 2 3 10 (Route.bc part1145) (Route.bc part708))
private theorem part1147 : Route 3 3 7 0 3 11 3 :=
  (Route.split 3 3 3 4 0 0 1 2 5 6 3 (Route.bc part101) part61)
private theorem part1148 : Route 3 4 7 1 6 10 2 :=
  (Route.split 3 4 2 5 0 1 2 4 3 7 2 (Route.bc (Route.ab part152)) part141)
private theorem part1149 : Route 3 7 7 1 9 5 10 :=
  (Route.split 3 7 3 4 0 1 3 6 3 2 10 (Route.bc part1147) (Route.bc part1148))
private theorem part1150 : Route 3 7 13 2 13 20 4 :=
  (Route.split 3 7 6 7 1 1 4 9 10 10 4 (Route.bc part1146) (Route.bc part1149))
private theorem part1151 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part163 part152)
private theorem part1152 : Route 2 6 7 1 6 4 5 :=
  (Route.bc (Route.split 2 7 3 3 1 0 3 3 2 3 4 (Route.bc part546) (Route.bc part1151)))
private theorem part1153 : Route 2 7 7 1 7 4 6 :=
  (Route.bc (Route.split 2 7 3 4 0 1 3 4 3 3 4 (Route.bc part1151) (Route.bc part545)))
private theorem part1154 : Route 2 7 13 2 13 11 3 :=
  (Route.split 2 7 6 7 1 1 6 7 5 6 3 (Route.bc part1152) (Route.bc part1153))
private theorem part1155 : Route 4 7 13 4 11 22 6 :=
  (Route.ab (Route.bc (Route.split 7 13 2 2 2 2 11 11 3 3 11 (Route.bc (Route.ab part1154)) (Route.bc (Route.ab part1154)))))
private theorem part1156 : Route 7 7 13 6 9 42 10 :=
  (Route.ab (Route.bc (Route.split 7 13 3 4 2 4 20 22 4 6 9 (Route.bc (Route.ab part1150)) (Route.bc (Route.ab part1155)))))
private theorem part1157 : Route 7 12 13 12 15 36 15 :=
  (Route.bc (Route.split 7 13 5 7 6 6 6 9 5 10 36 (Route.bc (Route.ab part1131)) (Route.bc part1156)))
private theorem part1158 : Route 7 13 23 25 27 27 23 :=
  (Route.split 7 13 11 12 13 12 12 15 12 15 23 (Route.bc part1143) (Route.bc part1157))
private theorem part1159 : Route 3 7 11 3 24 2 8 :=
  (Route.split 3 7 5 6 2 1 9 15 1 1 8 (Route.bc part945) (Route.bc part168))
private theorem part1160 : Route 6 7 11 6 21 4 16 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 3 3 2 2 8 8 21 (Route.bc (Route.ab part1159)) (Route.bc (Route.ab part1159)))))
private theorem part1161 : Route 4 4 5 2 2 5 6 :=
  (Route.bc (Route.split 4 5 2 2 1 1 1 1 3 3 5 (Route.bc (Route.ab part874)) (Route.bc (Route.ab part874))))
private theorem part1162 : Route 4 5 7 3 9 11 1 :=
  (Route.split 4 5 3 4 1 2 4 5 5 6 1 (Route.bc (Route.ab part877)) (Route.bc (Route.ab part1161)))
private theorem part1163 : Route 2 6 7 1 14 6 1 :=
  (Route.split 2 6 3 4 0 1 6 8 3 3 1 (Route.bc part25) (Route.bc part126))
private theorem part1164 : Route 4 6 7 2 13 12 2 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 6 6 1 1 13 (Route.bc (Route.ab part1163)) (Route.bc (Route.ab part1163)))))
private theorem part1165 : Route 4 7 11 5 22 3 9 :=
  (Route.split 4 7 5 6 3 2 9 13 1 2 9 (Route.bc part1162) (Route.bc part1164))
private theorem part1166 : Route 7 7 11 8 5 19 17 :=
  (Route.bc (Route.split 7 11 3 4 3 5 2 3 8 9 19 (Route.bc (Route.ab part1159)) (Route.bc (Route.ab part1165))))
private theorem part1167 : Route 7 11 13 14 9 33 13 :=
  (Route.split 7 11 6 7 6 8 4 5 16 17 13 (Route.bc (Route.ab part1160)) (Route.bc part1166))
private theorem part1168 : Route 2 2 6 0 3 3 2 :=
  (Route.split 2 2 3 3 0 0 1 2 2 1 2 part80 (Route.ab part80))
private theorem part1169 : Route 2 4 6 0 6 3 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 3 3 2 2 3 (Route.bc part1168) (Route.bc part1168)))
private theorem part1170 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part11) part223)
private theorem part1171 : Route 2 4 6 1 5 4 2 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 1 1 1 4 (Route.bc part1170) (Route.bc part83)))
private theorem part1172 : Route 4 4 6 1 5 7 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 3 4 4 2 5 (Route.bc (Route.ab part1169)) (Route.bc (Route.ab part1171)))))
private theorem part1173 : Route 4 6 7 2 11 11 4 :=
  (Route.split 4 6 3 4 1 1 4 7 5 6 4 (Route.bc (Route.ab part1036)) (Route.bc (Route.ab part1172)))
private theorem part1174 : Route 3 4 6 0 4 6 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 2 3 3 6 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25))))
private theorem part1175 : Route 4 6 7 1 12 14 3 :=
  (Route.split 4 6 3 4 0 1 6 6 6 8 3 (Route.bc (Route.ab part1174)) (Route.bc (Route.ab part1139)))
private theorem part1176 : Route 6 7 8 3 25 7 10 :=
  (Route.split 6 7 4 4 2 1 11 14 4 3 10 (Route.bc (Route.ab part1173)) (Route.bc (Route.ab part1175)))
private theorem part1177 : Route 6 7 13 5 42 10 8 :=
  (Route.split 6 7 5 8 2 3 17 25 3 7 8 (Route.bc (Route.ab part485)) part1176)
private theorem part1178 : Route 3 6 7 2 18 5 2 :=
  (Route.bc (Route.split 3 7 3 3 1 1 9 9 1 1 5 (Route.bc (Route.ab part951)) (Route.bc (Route.ab part951))))
private theorem part1179 : Route 3 4 7 2 14 1 2 :=
  (Route.split 3 4 3 4 1 1 5 9 1 0 2 (Route.bc (Route.ab part166)) part282)
private theorem part1180 : Route 3 7 7 2 25 1 5 :=
  (Route.bc (Route.split 3 7 3 4 0 2 11 14 3 2 1 (Route.bc (Route.ab part1147)) (Route.bc part1179)))
private theorem part1181 : Route 3 7 13 4 43 3 3 :=
  (Route.split 3 7 6 7 2 2 18 25 2 1 3 (Route.bc part1178) part1180)
private theorem part1182 : Route 6 7 13 8 39 6 6 :=
  (Route.ab (Route.bc (Route.split 7 13 3 3 4 4 3 3 3 3 39 (Route.bc (Route.ab part1181)) (Route.bc (Route.ab part1181)))))
private theorem part1183 : Route 7 12 13 13 16 34 14 :=
  (Route.bc (Route.split 7 13 6 6 5 8 10 6 8 6 34 (Route.bc (Route.ab part1177)) (Route.bc (Route.ab part1182))))
private theorem part1184 : Route 7 13 23 27 25 27 20 :=
  (Route.split 7 13 11 12 14 13 9 16 13 14 20 (Route.bc part1167) (Route.bc part1183))
private theorem part1185 : Route 13 14 23 52 54 0 43 :=
  (Route.bc (Route.split 13 23 7 7 25 27 27 27 23 20 0 (Route.bc (Route.ab part1158)) (Route.bc (Route.ab part1184))))
private theorem part1186 : Route 5 7 7 3 22 3 9 :=
  (Route.split 5 7 3 4 1 2 9 13 2 1 9 (Route.bc (Route.ab part952)) (Route.bc (Route.ab part473)))
private theorem part1187 : Route 5 7 13 6 41 5 6 :=
  (Route.split 5 7 6 7 3 3 19 22 2 3 6 (Route.bc part1008) part1186)
private theorem part1188 : Route 7 11 13 14 11 33 12 :=
  (Route.bc (Route.split 7 13 5 6 6 8 5 6 6 6 33 (Route.bc (Route.ab part1187)) (Route.bc (Route.ab part1182))))
private theorem part1189 : Route 7 13 23 27 27 26 20 :=
  (Route.split 7 13 11 12 14 13 11 16 12 14 20 (Route.bc part1188) (Route.bc part1183))
private theorem part1190 : Route 13 14 23 54 52 0 40 :=
  (Route.bc (Route.split 13 23 7 7 27 27 26 26 20 20 0 (Route.bc (Route.ab part1189)) (Route.bc (Route.ab part1189))))
private theorem part1191 : Route 14 23 26 106 0 83 0 :=
  (Route.split 14 23 13 13 52 54 0 0 43 40 0 (Route.bc (Route.ab part1185)) (Route.bc (Route.ab part1190)))
private theorem part1192 : Route 14 26 41 189 0 0 0 :=
  (Route.split 14 26 18 23 83 106 0 0 0 0 0 (Route.bc part1130) (Route.bc part1191))
theorem route_14_26_41 : Route 14 26 41 189 0 0 0 := part1192
private theorem part1193 : Route 3 5 7 1 5 10 4 :=
  (Route.split 3 5 3 4 0 1 2 3 5 5 4 (Route.bc part947) (Route.bc part877))
private theorem part1194 : Route 1 2 4 0 5 0 1 :=
  (Route.split 1 2 2 2 0 0 3 2 0 0 1 part1102 part10)
private theorem part1195 : Route 2 2 4 0 0 5 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part1194)) (Route.bc (Route.ab part1194))))
private theorem part1196 : Route 2 3 4 0 3 5 1 :=
  (Route.split 2 3 1 3 0 0 0 3 2 3 1 (Route.bc (Route.ab part375)) (Route.bc part21))
private theorem part1197 : Route 2 4 5 0 3 3 5 :=
  (Route.split 2 4 2 3 0 0 0 3 2 1 5 (Route.bc part1195) (Route.bc part1196))
private theorem part1198 : Route 4 4 5 1 2 6 8 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 1 3 3 5 3 2 (Route.bc (Route.ab part1197)) (Route.bc (Route.ab part300)))))
private theorem part1199 : Route 4 5 7 2 4 13 5 :=
  (Route.split 4 5 3 4 1 1 2 2 5 8 5 (Route.bc (Route.ab part1012)) (Route.bc part1198))
private theorem part1200 : Route 5 7 7 3 23 3 9 :=
  (Route.bc (Route.split 5 7 3 4 1 2 10 13 4 5 3 (Route.bc (Route.ab part1193)) (Route.bc (Route.ab part1199))))
private theorem part1201 : Route 5 7 14 6 45 6 6 :=
  (Route.split 5 7 7 7 3 3 22 23 3 3 6 part1186 part1200)
private theorem part1202 : Route 7 10 14 12 12 39 12 :=
  (Route.bc (Route.split 7 14 5 5 6 6 6 6 6 6 39 (Route.bc (Route.ab part1201)) (Route.bc (Route.ab part1201))))
private theorem part1203 : Route 7 7 11 6 6 20 20 :=
  (Route.split 7 7 5 6 2 4 3 3 10 10 20 (Route.bc (Route.ab part942)) (Route.bc (Route.ab part1141)))
private theorem part1204 : Route 3 3 7 1 2 11 2 :=
  (Route.split 3 3 3 4 0 1 1 1 5 6 2 (Route.bc part101) part211)
private theorem part1205 : Route 3 7 7 2 23 1 6 :=
  (Route.bc (Route.split 3 7 3 4 1 1 11 12 2 4 1 (Route.bc (Route.ab part1204)) (Route.bc part660)))
private theorem part1206 : Route 3 3 4 1 2 5 2 :=
  (Route.split 3 3 2 2 1 0 1 1 2 3 2 (Route.bc (Route.ab part348)) (Route.bc (Route.ab part21)))
private theorem part1207 : Route 3 3 7 1 3 10 2 :=
  (Route.split 3 3 3 4 0 1 1 2 5 5 2 (Route.bc part101) part1206)
private theorem part1208 : Route 3 4 4 0 8 2 4 :=
  (Route.split 3 4 2 2 0 0 4 4 1 1 4 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part358)))
private theorem part1209 : Route 3 4 7 1 13 3 3 :=
  (Route.split 3 4 3 4 1 0 5 8 1 2 3 (Route.bc (Route.ab part166)) part1208)
private theorem part1210 : Route 3 7 7 2 23 2 5 :=
  (Route.bc (Route.split 3 7 3 4 1 1 10 13 2 3 2 (Route.bc (Route.ab part1207)) (Route.bc part1209)))
private theorem part1211 : Route 6 7 7 4 21 3 11 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 2 2 1 2 6 5 21 (Route.bc (Route.ab part1205)) (Route.bc (Route.ab part1210)))))
private theorem part1212 : Route 7 7 11 7 7 19 18 :=
  (Route.split 7 7 5 6 3 4 4 3 8 11 18 (Route.bc (Route.ab part1113)) (Route.bc (Route.ab part1211)))
private theorem part1213 : Route 7 11 14 13 13 38 13 :=
  (Route.split 7 11 7 7 6 7 6 7 20 18 13 (Route.bc part1203) (Route.bc part1212))
private theorem part1214 : Route 7 14 21 25 25 25 26 :=
  (Route.split 7 14 10 11 12 13 12 13 12 13 26 (Route.bc part1202) (Route.bc part1213))
private theorem part1215 : Route 7 14 22 26 26 26 25 :=
  (Route.split 7 14 11 11 13 13 13 13 13 13 25 (Route.bc part1213) (Route.bc part1213))
private theorem part1216 : Route 7 14 43 51 51 51 0 :=
  (Route.split 7 14 21 22 25 26 25 26 25 26 0 part1214 part1215)
private theorem part1217 : Route 7 28 43 102 102 0 0 :=
  (Route.bc (Route.split 7 43 14 14 51 51 51 51 0 0 0 (Route.bc part1216) (Route.bc part1216)))
private theorem part1218 : Route 14 28 43 204 0 0 0 :=
  (Route.ab (Route.bc (Route.split 28 43 7 7 102 102 0 0 0 0 0 (Route.bc (Route.ab part1217)) (Route.bc (Route.ab part1217)))))
theorem route_14_28_43 : Route 14 28 43 204 0 0 0 := part1218

end RectangularH3.SplitRoute26
