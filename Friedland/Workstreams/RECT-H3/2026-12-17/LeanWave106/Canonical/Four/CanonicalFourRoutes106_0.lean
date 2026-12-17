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
private theorem part3 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part4 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part3)
private theorem part5 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part6 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part7 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part4 part6)
private theorem part8 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part9 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part8 part3)
private theorem part10 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part6 part9)
private theorem part11 : Route 2 2 13 0 2 11 2 :=
  (Route.split 2 2 6 7 0 0 1 1 5 6 2 part7 part10)
private theorem part12 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part13 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part12)
private theorem part14 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part13) (Route.bc part13)))
private theorem part15 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part13) (Route.bc part14))
private theorem part16 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part15)) (Route.bc (Route.ab (Route.bc part15))))))
private theorem part17 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part18 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part17)
private theorem part19 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part18) (Route.bc part1))
private theorem part20 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part19)
private theorem part21 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part5)) (Route.bc part21))
private theorem part23 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 0 1 0 0 3 2 2 part16 part22)
private theorem part24 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part25 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part6) (Route.bc part24))
private theorem part26 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part16 part25)
private theorem part27 : Route 2 3 13 1 3 10 2 :=
  (Route.split 2 3 6 7 1 0 0 3 5 5 2 part23 part26)
private theorem part28 : Route 2 5 13 1 5 10 4 :=
  (Route.bc (Route.split 2 13 2 3 0 1 2 3 2 2 10 (Route.bc part11) (Route.bc part27)))
private theorem part29 : Route 4 5 13 2 4 20 8 :=
  (Route.ab (Route.bc (Route.split 5 13 2 2 1 1 10 10 4 4 4 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part28)))))
private theorem part30 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part5)
private theorem part31 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30))))
private theorem part32 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part33 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part32)) part1)
private theorem part34 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part35 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part33) (Route.bc part34)))
private theorem part36 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part35)) (Route.bc part24))
private theorem part37 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part24) part36)
private theorem part38 : Route 2 5 5 0 13 0 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 5 8 2 3 0 (Route.bc (Route.ab part31)) (Route.bc part37)))
private theorem part39 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part8 part4)
private theorem part40 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part39) (Route.bc part39)))
private theorem part41 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part34) (Route.bc part34)))
private theorem part42 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part41) (Route.bc part41))
private theorem part43 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42)))))
private theorem part44 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part24) (Route.bc part21))
private theorem part45 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part44))))
private theorem part46 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part43)) (Route.bc part45))
private theorem part47 : Route 4 5 5 1 12 1 7 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 8 4 3 1 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part46))))
private theorem part48 : Route 5 5 6 1 1 12 12 :=
  (Route.split 5 5 2 4 0 1 0 1 5 7 12 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part47)))
private theorem part49 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part20)) (Route.bc part24))
private theorem part50 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part4)) (Route.bc part49))
private theorem part51 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part34) (Route.bc part41))
private theorem part52 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part5) (Route.bc part51))
private theorem part53 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part50)))))
private theorem part54 : Route 3 5 5 2 11 0 4 :=
  (Route.split 3 5 2 3 1 1 4 7 0 0 4 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part53)))
private theorem part55 : Route 5 5 7 3 1 11 10 :=
  (Route.split 5 5 3 4 2 1 0 1 4 7 10 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part47)))
private theorem part56 : Route 5 5 13 4 2 23 9 :=
  (Route.split 5 5 6 7 1 3 1 1 12 11 9 part48 part55)
private theorem part57 : Route 5 9 13 6 43 0 17 :=
  (Route.bc (Route.split 5 13 4 5 2 4 20 23 8 9 0 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part56))))
private theorem part58 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part5) (Route.bc part5))
private theorem part59 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34))))
private theorem part60 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part32)))
private theorem part61 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part60)))
private theorem part62 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part61)
private theorem part63 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part62))))
private theorem part64 : Route 2 3 4 0 6 3 1 :=
  (Route.split 2 3 2 2 0 0 4 2 1 2 1 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part4)))
private theorem part65 : Route 3 3 4 0 5 6 1 :=
  (Route.bc (Route.split 3 4 1 2 0 0 2 3 0 1 6 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part64))))
private theorem part66 : Route 3 3 9 1 10 13 0 :=
  (Route.split 3 3 4 5 0 1 5 5 6 7 0 part65 part53)
private theorem part67 : Route 3 6 9 2 26 9 0 :=
  (Route.bc (Route.split 3 9 3 3 1 1 13 13 0 0 9 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part66))))
private theorem part68 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))
private theorem part69 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part52)))))
private theorem part70 : Route 3 3 5 0 6 9 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 0 3 6 0 0 6 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part69)))))
private theorem part71 : Route 3 3 9 0 12 15 0 :=
  (Route.split 3 3 4 5 0 0 6 6 6 9 0 part68 part70)
private theorem part72 : Route 3 3 9 1 11 12 0 :=
  (Route.split 3 3 4 5 0 1 6 5 5 7 0 (Route.ab part65) part53)
private theorem part73 : Route 3 6 9 1 27 11 0 :=
  (Route.bc (Route.split 3 9 3 3 0 1 15 12 0 0 11 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part72))))
private theorem part74 : Route 6 6 9 3 20 25 0 :=
  (Route.bc (Route.split 6 9 3 3 2 1 9 11 0 0 25 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part73))))
private theorem part75 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part2) (Route.bc part2))
private theorem part76 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part75) (Route.bc part75))
private theorem part77 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part3) (Route.ab (Route.bc part3)))
private theorem part78 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part12) (Route.bc part12))
private theorem part79 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part78)) part24)
private theorem part80 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part77) (Route.bc (Route.ab part79)))
private theorem part81 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part80)))))
private theorem part82 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part34)) (Route.bc part20))
private theorem part83 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part59) part82)
private theorem part84 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part34)) (Route.bc part59))
private theorem part85 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part5) (Route.bc part84))
private theorem part86 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part85)))))
private theorem part87 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part85)))))
private theorem part88 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part87))))
private theorem part89 : Route 3 4 9 1 14 13 0 :=
  (Route.split 3 4 4 5 0 1 8 6 5 8 0 (Route.bc part81) part88)
private theorem part90 : Route 3 7 9 2 24 12 0 :=
  (Route.bc (Route.split 3 9 3 4 1 1 10 14 0 0 12 (Route.bc part66) (Route.bc part89)))
private theorem part91 : Route 6 7 9 4 22 24 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 2 12 12 0 0 22 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part90)))))
private theorem part92 : Route 6 9 13 7 42 0 21 :=
  (Route.split 6 9 6 7 3 4 20 22 0 0 21 (Route.bc part74) (Route.bc part91))
private theorem part93 : Route 9 11 13 13 0 36 38 :=
  (Route.bc (Route.split 9 13 5 6 6 7 0 0 17 21 36 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part92))))
private theorem part94 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part6 part6)
private theorem part95 : Route 2 5 6 1 0 5 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 0 0 2 2 5 (Route.bc part94) (Route.bc part23)))
private theorem part96 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 1 0 0 1 2 2 1 part21 part4)
private theorem part97 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part7) (Route.bc part96)))
private theorem part98 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part7) (Route.bc part97)))
private theorem part99 : Route 2 6 11 2 3 8 4 :=
  (Route.split 2 6 5 6 1 1 0 3 4 4 4 (Route.bc part95) part98)
private theorem part100 : Route 4 6 11 4 1 16 8 :=
  (Route.ab (Route.bc (Route.split 6 11 2 2 2 2 8 8 4 4 1 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part99)))))
private theorem part101 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part34)
private theorem part102 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part101))))
private theorem part103 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part102) (Route.bc part85))
private theorem part104 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part78))))
private theorem part105 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part104) part24)
private theorem part106 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part84)) (Route.bc (Route.ab (Route.bc part84))))))
private theorem part107 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part4)) part106)
private theorem part108 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part105)) (Route.bc part107))
private theorem part109 : Route 3 5 5 0 15 1 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 2 3 15 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part108)))))
private theorem part110 : Route 3 5 5 0 15 0 6 :=
  (Route.split 3 5 2 3 0 0 6 9 0 0 6 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part70)))
private theorem part111 : Route 5 5 6 0 1 11 15 :=
  (Route.split 5 5 3 3 0 0 1 0 5 6 15 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part110)))
private theorem part112 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part5)) (Route.bc part24))
private theorem part113 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part112))))
private theorem part114 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part113) (Route.bc part113))
private theorem part115 : Route 3 6 6 0 4 6 10 :=
  (Route.split 3 6 3 3 0 0 2 2 3 3 10 (Route.bc part114) (Route.bc part114))
private theorem part116 : Route 5 6 6 1 3 10 15 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 1 0 4 6 5 10 3 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part115)))))
private theorem part117 : Route 5 6 11 1 4 30 10 :=
  (Route.split 5 6 5 6 0 1 1 3 15 15 10 (Route.bc part111) (Route.bc part116))
private theorem part118 : Route 6 9 11 5 46 0 18 :=
  (Route.bc (Route.split 6 11 4 5 4 1 16 30 8 10 0 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part117))))
private theorem part119 : Route 2 4 5 0 10 0 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 2 2 0 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31))))
private theorem part120 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part2)))
private theorem part121 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part120 part4)
private theorem part122 : Route 2 2 5 0 2 6 1 :=
  (Route.split 2 2 2 3 0 0 1 1 2 4 1 (Route.bc part3) part63)
private theorem part123 : Route 2 4 5 1 9 1 2 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 6 1 1 1 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part122))))
private theorem part124 : Route 4 4 5 1 1 9 6 :=
  (Route.bc (Route.split 4 5 2 2 0 1 0 1 4 2 9 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part123))))
private theorem part125 : Route 4 5 9 2 21 13 0 :=
  (Route.split 4 5 4 5 1 1 9 12 6 7 0 (Route.bc (Route.ab part124)) (Route.bc part47))
private theorem part126 : Route 4 6 9 2 26 13 0 :=
  (Route.bc (Route.split 4 9 3 3 1 1 13 13 0 0 13 (Route.bc (Route.ab part89)) (Route.bc (Route.ab part89))))
private theorem part127 : Route 4 9 11 4 47 0 11 :=
  (Route.split 4 9 5 6 2 2 21 26 0 0 11 (Route.bc part125) (Route.bc part126))
private theorem part128 : Route 8 9 11 8 43 0 22 :=
  (Route.ab (Route.bc (Route.split 9 11 4 4 4 4 0 0 11 11 43 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part127)))))
private theorem part129 : Route 9 11 14 13 0 40 38 :=
  (Route.split 9 11 6 8 5 8 0 0 18 22 38 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part128)))
private theorem part130 : Route 9 11 27 26 0 76 25 :=
  (Route.split 9 11 13 14 13 13 0 0 36 40 25 part93 part129)
private theorem part131 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6)))
private theorem part132 : Route 2 4 6 0 12 0 4 :=
  (Route.split 2 4 3 3 0 0 6 6 0 0 4 (Route.bc part131) (Route.bc part131))
private theorem part133 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part21)))
private theorem part134 : Route 3 4 6 1 11 1 4 :=
  (Route.split 3 4 2 4 1 0 3 8 0 1 4 (Route.bc (Route.ab part133)) part81)
private theorem part135 : Route 4 5 6 1 1 11 8 :=
  (Route.bc (Route.split 4 6 2 3 0 1 0 1 4 4 11 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part134))))
private theorem part136 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part4 part9)
private theorem part137 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 3 4 1 0 0 3 2 2 2 part22 part25)
private theorem part138 : Route 2 5 7 1 5 4 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 2 3 2 2 4 (Route.bc part136) (Route.bc part137)))
private theorem part139 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part51)) (Route.bc (Route.ab (Route.bc part51))))))
private theorem part140 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part4) part139)
private theorem part141 : Route 2 5 7 0 6 6 4 :=
  (Route.split 2 5 3 4 0 0 4 2 2 4 4 (Route.bc part140) (Route.bc part40))
private theorem part142 : Route 4 5 7 1 5 10 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 0 4 6 4 4 5 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part141)))))
private theorem part143 : Route 4 5 13 2 6 21 7 :=
  (Route.split 4 5 6 7 1 1 1 5 11 10 7 part135 part142)
private theorem part144 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part53)))
private theorem part145 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part4)) (Route.bc part112))
private theorem part146 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part86))))
private theorem part147 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part146)))
private theorem part148 : Route 5 5 6 2 1 9 12 :=
  (Route.split 5 5 3 3 1 1 0 1 5 4 12 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part147)))
private theorem part149 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part3 part120)
private theorem part150 : Route 2 4 5 2 5 3 0 :=
  (Route.split 2 4 2 3 1 1 2 3 1 2 0 (Route.bc (Route.ab part149)) (Route.bc part44))
private theorem part151 : Route 4 5 5 3 11 0 4 :=
  (Route.split 4 5 2 3 2 1 3 8 0 0 4 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part88)))
private theorem part152 : Route 5 5 7 4 1 8 10 :=
  (Route.split 5 5 3 4 1 3 1 0 4 4 10 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part151)))
private theorem part153 : Route 5 5 13 6 2 17 8 :=
  (Route.split 5 5 6 7 2 4 1 1 9 8 8 part148 part152)
private theorem part154 : Route 5 9 13 8 38 0 15 :=
  (Route.bc (Route.split 5 13 4 5 2 6 21 17 7 8 0 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part153))))
private theorem part155 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10))))
private theorem part156 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part8)) part24)
private theorem part157 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part156) (Route.bc part156)))
private theorem part158 : Route 2 5 7 1 15 0 4 :=
  (Route.split 2 5 3 4 1 0 5 10 0 0 4 (Route.bc part50) (Route.bc part157))
private theorem part159 : Route 2 7 9 1 27 8 0 :=
  (Route.split 2 7 4 5 0 1 12 15 4 4 0 (Route.bc part155) (Route.bc part158))
private theorem part160 : Route 1 3 9 0 12 5 0 :=
  (Route.split 1 3 4 5 0 0 6 6 2 3 0 part58 part52)
private theorem part161 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part162 : Route 1 1 9 0 4 5 0 :=
  (Route.split 1 1 4 5 0 0 2 2 2 3 0 part161 part101)
private theorem part163 : Route 1 2 9 0 8 5 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 4 4 0 0 5 (Route.bc part162) (Route.bc part162)))
private theorem part164 : Route 1 4 9 0 16 5 0 :=
  (Route.bc (Route.split 1 9 2 2 0 0 8 8 0 0 5 (Route.bc part163) (Route.bc part163)))
private theorem part165 : Route 1 7 9 0 28 5 0 :=
  (Route.bc (Route.split 1 9 3 4 0 0 12 16 0 0 5 (Route.bc part160) (Route.bc part164)))
private theorem part166 : Route 3 7 9 1 27 13 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 2 0 1 5 8 0 0 27 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part159)))))
private theorem part167 : Route 5 7 9 2 26 21 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 1 1 8 13 0 0 26 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part166)))))
private theorem part168 : Route 5 9 14 4 52 0 19 :=
  (Route.split 5 9 7 7 2 2 26 26 0 0 19 (Route.bc part167) (Route.bc part167))
private theorem part169 : Route 5 9 27 12 90 0 11 :=
  (Route.split 5 9 13 14 8 4 38 52 0 0 11 part154 part168)
private theorem part170 : Route 3 8 9 2 28 12 0 :=
  (Route.bc (Route.split 3 9 4 4 1 1 14 14 0 0 12 (Route.bc part89) (Route.bc part89)))
private theorem part171 : Route 3 9 12 3 42 0 11 :=
  (Route.split 3 9 4 8 1 2 14 28 0 0 11 (Route.bc part89) (Route.bc part170))
private theorem part172 : Route 6 9 12 6 39 0 22 :=
  (Route.ab (Route.bc (Route.split 9 12 3 3 3 3 0 0 11 11 39 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part171)))))
private theorem part173 : Route 6 7 9 3 24 25 0 :=
  (Route.bc (Route.split 6 9 3 4 1 2 11 13 0 0 25 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part126))))
private theorem part174 : Route 6 8 9 4 26 24 0 :=
  (Route.ab (Route.bc (Route.split 8 9 3 3 2 2 12 12 0 0 26 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part170)))))
private theorem part175 : Route 6 9 15 7 50 0 21 :=
  (Route.split 6 9 7 8 3 4 24 26 0 0 21 (Route.bc part173) (Route.bc part174))
private theorem part176 : Route 6 9 27 13 89 0 15 :=
  (Route.split 6 9 12 15 6 7 39 50 0 0 15 part172 part175)
private theorem part177 : Route 9 11 27 25 0 77 26 :=
  (Route.bc (Route.split 9 27 5 6 12 13 0 0 11 15 77 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part176))))
private theorem part178 : Route 9 22 27 51 0 51 51 :=
  (Route.bc (Route.split 9 27 11 11 26 25 0 0 25 26 51 (Route.bc part130) (Route.bc part177)))
private theorem part179 : Route 9 27 44 102 0 102 0 :=
  (Route.split 9 27 22 22 51 51 0 0 51 51 0 (Route.bc part178) (Route.bc part178))
private theorem part180 : Route 9 44 54 204 0 0 0 :=
  (Route.split 9 44 27 27 102 102 0 0 0 0 0 (Route.bc part179) (Route.bc part179))
theorem route_9_44_54 : Route 9 44 54 204 0 0 0 := part180
private theorem part181 : Route 3 4 5 1 9 1 4 :=
  (Route.split 3 4 2 3 1 0 3 6 0 1 4 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part65)))
private theorem part182 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part32)
private theorem part183 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part182)
private theorem part184 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part183) (Route.bc (Route.ab part34))))
private theorem part185 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part2 part184)
private theorem part186 : Route 2 3 5 0 2 4 3 :=
  (Route.bc (Route.split 2 5 1 2 0 0 1 1 1 2 4 (Route.bc (Route.ab part185)) (Route.bc part39)))
private theorem part187 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part12 part34)
private theorem part188 : Route 1 1 2 0 0 2 1 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 1 part32 part32)
private theorem part189 : Route 1 1 3 0 0 3 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 1 part32 part188)
private theorem part190 : Route 1 1 5 0 0 4 1 :=
  (Route.split 1 1 2 3 0 0 0 0 1 3 1 part182 part189)
private theorem part191 : Route 1 2 5 0 1 4 1 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 0 0 1 4 (Route.bc part187) (Route.bc part190)))
private theorem part192 : Route 1 3 5 0 2 4 1 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 1 0 1 4 (Route.bc part187) (Route.bc part191)))
private theorem part193 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part17 part32)
private theorem part194 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part193)
private theorem part195 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part194) (Route.bc part34)))
private theorem part196 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part184)))))
private theorem part197 : Route 2 3 3 1 1 2 2 :=
  (Route.split 2 3 1 2 0 1 0 1 1 1 2 (Route.bc (Route.ab part5)) (Route.bc part196))
private theorem part198 : Route 2 3 5 1 1 4 2 :=
  (Route.split 2 3 2 3 0 1 0 1 2 2 2 (Route.bc part6) part197)
private theorem part199 : Route 3 3 5 1 1 8 3 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 4 4 1 2 1 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part198)))))
private theorem part200 : Route 3 5 5 1 12 1 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 4 8 3 3 1 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part199))))
private theorem part201 : Route 3 5 9 2 21 10 0 :=
  (Route.split 3 5 4 5 1 1 9 12 4 6 0 (Route.bc part181) (Route.bc part200))
private theorem part202 : Route 3 9 11 3 48 0 9 :=
  (Route.split 3 9 5 6 2 1 21 27 0 0 9 (Route.bc part201) (Route.bc part73))
private theorem part203 : Route 7 9 11 7 44 0 20 :=
  (Route.ab (Route.bc (Route.split 9 11 3 4 3 4 0 0 9 11 44 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part127)))))
private theorem part204 : Route 9 11 13 12 0 38 39 :=
  (Route.split 9 11 6 7 5 7 0 0 18 20 39 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part203)))
private theorem part205 : Route 9 11 27 25 0 78 26 :=
  (Route.split 9 11 13 14 12 13 0 0 38 40 26 part204 part129)
private theorem part206 : Route 9 22 27 50 0 53 52 :=
  (Route.bc (Route.split 9 27 11 11 25 25 0 0 26 26 53 (Route.bc part205) (Route.bc part205)))
private theorem part207 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part59))))
private theorem part208 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part120))
private theorem part209 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part207)) (Route.bc part208))
private theorem part210 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 1 0 1 4 1 0 5 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part131)))
private theorem part211 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 3 4 0 1 6 5 0 1 5 (Route.bc part68) part210)
private theorem part212 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part182))
private theorem part213 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part212 part2)
private theorem part214 : Route 1 2 7 0 6 1 1 :=
  (Route.split 1 2 3 4 0 0 3 3 0 1 1 part5 part213)
private theorem part215 : Route 2 3 7 0 2 6 3 :=
  (Route.bc (Route.split 2 7 1 2 0 0 1 1 1 2 6 (Route.bc (Route.ab part214)) (Route.bc part10)))
private theorem part216 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part32 (Route.ab part193))
private theorem part217 : Route 1 2 3 1 3 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 2 0 0 1 (Route.bc part216) (Route.bc part33)))
private theorem part218 : Route 1 3 3 1 4 0 1 :=
  (Route.split 1 3 1 2 0 1 1 3 0 0 1 (Route.bc part34) (Route.bc part217))
private theorem part219 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part33) (Route.bc part35))
private theorem part220 : Route 2 3 3 1 4 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 1 2 4 (Route.bc (Route.ab part218)) (Route.bc (Route.ab part219)))))
private theorem part221 : Route 3 3 4 1 0 6 4 :=
  (Route.split 3 3 2 2 1 0 0 0 3 3 4 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part36)))
private theorem part222 : Route 3 3 7 1 1 9 4 :=
  (Route.split 3 3 3 4 0 1 1 0 3 6 4 part113 part221)
private theorem part223 : Route 3 5 7 1 15 1 7 :=
  (Route.bc (Route.split 3 7 2 3 0 1 6 9 3 4 1 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part222))))
private theorem part224 : Route 3 7 9 2 26 12 0 :=
  (Route.split 3 7 4 5 1 1 11 15 5 7 0 (Route.bc part211) (Route.bc part223))
private theorem part225 : Route 3 9 15 4 54 0 10 :=
  (Route.split 3 9 7 8 2 2 26 28 0 0 10 (Route.bc part224) (Route.bc part170))
private theorem part226 : Route 3 9 27 7 96 0 7 :=
  (Route.split 3 9 12 15 3 4 42 54 0 0 7 part171 part225)
private theorem part227 : Route 6 9 27 14 89 0 14 :=
  (Route.ab (Route.bc (Route.split 9 27 3 3 7 7 0 0 7 7 89 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part226)))))
private theorem part228 : Route 9 12 27 28 0 75 28 :=
  (Route.bc (Route.split 9 27 6 6 14 14 0 0 14 14 75 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part227))))
private theorem part229 : Route 9 23 27 53 0 50 54 :=
  (Route.bc (Route.split 9 27 11 12 25 28 0 0 26 28 50 (Route.bc part205) (Route.bc part228)))
private theorem part230 : Route 9 27 45 103 0 106 0 :=
  (Route.split 9 27 22 23 50 53 0 0 52 54 0 (Route.bc part206) (Route.bc part229))
private theorem part231 : Route 9 14 22 26 0 76 27 :=
  (Route.split 9 14 11 11 13 13 0 0 38 38 27 (Route.bc part129) (Route.bc part129))
private theorem part232 : Route 6 9 14 7 46 0 21 :=
  (Route.split 6 9 7 7 4 3 22 24 0 0 21 (Route.bc part91) (Route.bc part173))
private theorem part233 : Route 9 12 14 14 0 39 42 :=
  (Route.bc (Route.split 9 14 6 6 7 7 0 0 21 21 39 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part232))))
private theorem part234 : Route 9 14 23 27 0 80 26 :=
  (Route.split 9 14 11 12 13 14 0 0 38 42 26 (Route.bc part129) (Route.bc part233))
private theorem part235 : Route 9 14 45 53 0 156 0 :=
  (Route.split 9 14 22 23 26 27 0 0 76 80 0 part231 part234)
private theorem part236 : Route 9 28 45 106 0 103 0 :=
  (Route.bc (Route.split 9 45 14 14 53 53 0 0 0 0 103 (Route.bc part235) (Route.bc part235)))
private theorem part237 : Route 9 45 55 209 0 0 0 :=
  (Route.split 9 45 27 28 103 106 0 0 0 0 0 (Route.bc part230) (Route.bc part236))
theorem route_9_45_55 : Route 9 45 55 209 0 0 0 := part237
private theorem part238 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part79) (Route.bc part79))
private theorem part239 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part79) part238)
private theorem part240 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part4 part4)
private theorem part241 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 4 2 1 1 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part96))))
private theorem part242 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 3 5 8 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part239))))
private theorem part243 : Route 4 6 6 1 1 8 13 :=
  (Route.bc (Route.split 4 6 2 4 0 1 0 1 5 8 8 (Route.bc (Route.ab part239)) (Route.bc part242)))
private theorem part244 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part4) (Route.bc part4))
private theorem part245 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part4) part244)
private theorem part246 : Route 3 4 6 0 12 3 4 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 2 2 3 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part245))))
private theorem part247 : Route 4 6 6 1 4 8 11 :=
  (Route.split 4 6 3 3 1 0 1 3 4 4 11 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part246)))
private theorem part248 : Route 4 6 12 2 5 24 7 :=
  (Route.split 4 6 6 6 1 1 1 4 13 11 7 (Route.bc part243) (Route.bc part247))
private theorem part249 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part16 part112)
private theorem part250 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part49)))
private theorem part251 : Route 3 3 6 3 0 6 1 :=
  (Route.split 3 3 2 4 1 2 0 0 2 4 1 (Route.bc (Route.ab part49)) part250)
private theorem part252 : Route 3 5 6 3 10 0 4 :=
  (Route.bc (Route.split 3 6 2 3 0 3 4 6 3 1 0 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part251))))
private theorem part253 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part7) (Route.bc part7)))
private theorem part254 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part24) (Route.bc part24))
private theorem part255 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part254)) (Route.bc (Route.ab part209)))
private theorem part256 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part254)) part255)
private theorem part257 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab part253)) (Route.bc (Route.ab part256))))
private theorem part258 : Route 5 6 7 4 1 13 9 :=
  (Route.split 5 6 3 4 3 1 0 1 4 9 9 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part257)))
private theorem part259 : Route 5 6 12 5 2 25 8 :=
  (Route.split 5 6 5 7 1 4 1 1 12 13 8 (Route.bc part48) part258)
private theorem part260 : Route 6 9 12 7 49 0 15 :=
  (Route.bc (Route.split 6 12 4 5 2 5 24 25 7 8 0 (Route.bc (Route.ab part248)) (Route.bc (Route.ab part259))))
private theorem part261 : Route 6 7 9 2 26 26 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 1 13 13 0 0 26 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part166)))))
private theorem part262 : Route 7 9 12 4 52 0 24 :=
  (Route.split 7 9 6 6 2 2 26 26 0 0 24 (Route.bc (Route.ab part261)) (Route.bc (Route.ab part261)))
private theorem part263 : Route 9 12 13 11 0 39 45 :=
  (Route.split 9 12 6 7 7 4 0 0 15 24 45 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part262)))
private theorem part264 : Route 9 12 27 25 0 78 31 :=
  (Route.split 9 12 13 14 11 14 0 0 39 39 31 part263 part233)
private theorem part265 : Route 3 4 6 0 12 0 6 :=
  (Route.split 3 4 3 3 0 0 6 6 0 0 6 (Route.bc part68) (Route.bc part68))
private theorem part266 : Route 4 6 6 1 1 10 11 :=
  (Route.split 4 6 3 3 0 1 0 1 6 4 11 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part134)))
private theorem part267 : Route 4 6 6 2 2 9 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 5 4 4 5 2 (Route.bc (Route.ab (Route.bc part98))) (Route.bc (Route.ab part98)))))
private theorem part268 : Route 4 6 12 3 3 20 8 :=
  (Route.split 4 6 6 6 1 2 1 2 11 9 8 (Route.bc part266) part267)
private theorem part269 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part84)))))
private theorem part270 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part41)) (Route.bc part208))
private theorem part271 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part269 part270)
private theorem part272 : Route 2 5 6 1 13 1 3 :=
  (Route.bc (Route.split 2 6 2 3 0 1 4 9 2 1 1 (Route.bc (Route.ab part240)) (Route.bc part271)))
private theorem part273 : Route 2 5 6 0 18 0 4 :=
  (Route.split 2 5 3 3 0 0 9 9 0 0 4 (Route.bc part87) (Route.bc part87))
private theorem part274 : Route 2 5 12 1 31 1 3 :=
  (Route.split 2 5 6 6 1 0 13 18 1 0 3 part272 part273)
private theorem part275 : Route 4 5 12 2 30 2 6 :=
  (Route.ab (Route.bc (Route.split 5 12 2 2 1 1 1 1 3 3 30 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part274)))))
private theorem part276 : Route 5 6 12 3 3 29 9 :=
  (Route.bc (Route.split 5 12 2 4 1 2 1 2 3 6 29 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part275))))
private theorem part277 : Route 6 9 12 6 49 0 17 :=
  (Route.bc (Route.split 6 12 4 5 3 3 20 29 8 9 0 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part276))))
private theorem part278 : Route 9 12 12 12 0 34 43 :=
  (Route.split 9 12 6 6 6 6 0 0 17 17 43 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part277)))
private theorem part279 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part21 part9)
private theorem part280 : Route 2 4 7 1 10 1 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 5 5 1 2 1 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part136))))
private theorem part281 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part4) (Route.bc (Route.ab part207)))
private theorem part282 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part269 part281)
private theorem part283 : Route 2 5 7 1 16 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 0 5 11 1 2 1 (Route.bc (Route.ab part279)) (Route.bc part282)))
private theorem part284 : Route 2 7 9 2 26 6 0 :=
  (Route.split 2 7 4 5 1 1 10 16 3 3 0 (Route.bc part280) (Route.bc part283))
private theorem part285 : Route 3 7 9 2 26 11 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 2 0 2 5 6 0 0 26 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part284)))))
private theorem part286 : Route 6 7 9 3 25 24 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 1 11 13 0 0 25 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part166)))))
private theorem part287 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part8 part120)
private theorem part288 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part9 part287)
private theorem part289 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part9 part9)
private theorem part290 : Route 2 4 8 1 12 1 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 6 6 1 2 1 (Route.bc (Route.ab part288)) (Route.bc (Route.ab part289))))
private theorem part291 : Route 4 4 8 2 2 11 6 :=
  (Route.bc (Route.split 4 8 2 2 1 1 1 1 3 3 11 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part290))))
private theorem part292 : Route 4 6 8 3 3 10 9 :=
  (Route.bc (Route.split 4 8 2 4 1 2 1 2 3 6 10 (Route.bc (Route.ab part290)) (Route.bc part291)))
private theorem part293 : Route 3 4 5 1 7 6 1 :=
  (Route.split 3 4 2 3 0 1 4 3 2 4 1 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part45)))
private theorem part294 : Route 3 5 8 2 14 2 5 :=
  (Route.split 3 5 4 4 1 1 7 7 1 1 5 (Route.bc part293) (Route.bc part293))
private theorem part295 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part101) (Route.bc part101)))
private theorem part296 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part295) (Route.bc part52))
private theorem part297 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part24) part112)
private theorem part298 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part39)) (Route.bc part297)))
private theorem part299 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part296)) (Route.bc (Route.ab part298)))))
private theorem part300 : Route 3 5 8 1 15 1 7 :=
  (Route.split 3 5 3 5 1 0 5 10 0 1 7 (Route.bc part53) part299)
private theorem part301 : Route 5 6 8 3 3 13 12 :=
  (Route.bc (Route.split 5 8 3 3 2 1 2 1 5 7 13 (Route.bc (Route.ab part294)) (Route.bc (Route.ab part300))))
private theorem part302 : Route 6 8 9 6 23 21 0 :=
  (Route.split 6 8 4 5 3 3 10 13 9 12 0 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part301)))
private theorem part303 : Route 6 9 15 9 48 0 18 :=
  (Route.split 6 9 7 8 3 6 25 23 0 0 18 (Route.bc part286) (Route.bc part302))
private theorem part304 : Route 9 12 15 16 0 41 39 :=
  (Route.bc (Route.split 9 15 6 6 9 7 0 0 18 21 41 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part175))))
private theorem part305 : Route 9 12 27 28 0 75 27 :=
  (Route.split 9 12 12 15 12 16 0 0 34 41 27 part278 part304)
private theorem part306 : Route 9 24 27 53 0 50 58 :=
  (Route.bc (Route.split 9 27 12 12 25 28 0 0 31 27 50 (Route.bc part264) (Route.bc part305)))
private theorem part307 : Route 9 27 46 103 0 110 0 :=
  (Route.split 9 27 22 24 50 53 0 0 52 58 0 (Route.bc part206) (Route.bc part306))
private theorem part308 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part309 : Route 2 2 4 0 0 4 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part308))))
private theorem part310 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part309 part39)
private theorem part311 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 1 0 0 1 3 4 1 part287 part39)
private theorem part312 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 1 1 1 2 7 (Route.bc part311) (Route.bc part310)))
private theorem part313 : Route 2 6 9 1 3 7 5 :=
  (Route.bc (Route.split 2 9 2 4 0 1 1 2 2 3 7 (Route.bc part310) (Route.bc part312)))
private theorem part314 : Route 4 6 9 2 2 14 10 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 7 7 5 5 2 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part313)))))
private theorem part315 : Route 1 1 5 0 2 4 0 :=
  (Route.split 1 1 2 3 0 0 1 1 2 2 0 part60 part34)
private theorem part316 : Route 1 2 5 0 7 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 3 0 0 2 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part101))))
private theorem part317 : Route 2 3 5 0 5 7 0 :=
  (Route.bc (Route.split 2 5 1 2 0 0 2 3 0 0 7 (Route.bc (Route.ab part316)) (Route.bc part105)))
private theorem part318 : Route 3 4 5 0 12 5 1 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 7 1 0 5 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part317))))
private theorem part319 : Route 3 5 9 1 25 2 4 :=
  (Route.split 3 5 4 5 0 1 12 13 1 1 4 (Route.bc part318) part147)
private theorem part320 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part69))))
private theorem part321 : Route 3 5 9 1 25 0 5 :=
  (Route.split 3 5 4 5 1 0 10 15 0 0 5 (Route.bc part320) part110)
private theorem part322 : Route 5 6 9 2 2 24 9 :=
  (Route.bc (Route.split 5 9 3 3 1 1 2 0 4 5 24 (Route.bc (Route.ab part319)) (Route.bc (Route.ab part321))))
private theorem part323 : Route 6 9 9 4 38 0 19 :=
  (Route.bc (Route.split 6 9 4 5 2 2 14 24 10 9 0 (Route.bc (Route.ab part314)) (Route.bc (Route.ab part322))))
private theorem part324 : Route 4 9 9 3 39 0 12 :=
  (Route.split 4 9 3 6 1 2 13 26 0 0 12 (Route.bc (Route.ab part89)) (Route.bc part126))
private theorem part325 : Route 8 9 9 6 36 0 24 :=
  (Route.ab (Route.bc (Route.split 9 9 4 4 3 3 0 0 12 12 36 (Route.bc (Route.ab part324)) (Route.bc (Route.ab part324)))))
private theorem part326 : Route 9 9 14 10 0 43 32 :=
  (Route.split 9 9 6 8 4 6 0 0 19 24 32 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part325)))
private theorem part327 : Route 4 4 7 0 2 12 8 :=
  (Route.bc (Route.split 4 7 2 2 0 0 1 1 4 4 12 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part155))))
private theorem part328 : Route 4 7 7 1 3 11 13 :=
  (Route.bc (Route.split 4 7 3 4 1 0 1 2 5 8 11 (Route.bc (Route.ab part211)) (Route.bc part327)))
private theorem part329 : Route 3 5 7 2 17 0 4 :=
  (Route.split 3 5 3 4 1 1 7 10 0 0 4 (Route.bc (Route.ab part53)) (Route.bc part320))
private theorem part330 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part10) (Route.bc part10)))
private theorem part331 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part269)))
private theorem part332 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part43))))
private theorem part333 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 0 1 0 1 6 6 3 (Route.bc part331) (Route.bc part332))
private theorem part334 : Route 4 5 7 1 18 1 7 :=
  (Route.bc (Route.split 4 7 2 3 0 1 6 12 4 3 1 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part333))))
private theorem part335 : Route 5 7 7 3 1 11 16 :=
  (Route.split 5 7 3 4 2 1 0 1 4 7 16 (Route.bc (Route.ab part329)) (Route.bc (Route.ab part334)))
private theorem part336 : Route 7 7 9 4 22 29 0 :=
  (Route.split 7 7 4 5 1 3 11 11 13 16 0 (Route.bc (Route.ab part328)) (Route.bc (Route.ab part335)))
private theorem part337 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part269)))
private theorem part338 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part51)))))
private theorem part339 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part338)) (Route.bc (Route.ab part112)))
private theorem part340 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 0 1 6 7 3 (Route.bc part337) part339)
private theorem part341 : Route 3 7 7 1 2 6 12 :=
  (Route.split 3 7 3 4 0 1 1 1 3 3 12 (Route.bc part340) (Route.bc part333))
private theorem part342 : Route 6 7 7 2 1 18 18 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 1 1 6 12 12 6 1 (Route.bc (Route.ab part341)) (Route.bc (Route.ab (Route.bc part341))))))
private theorem part343 : Route 7 7 9 3 24 30 0 :=
  (Route.split 7 7 3 6 1 2 6 18 12 18 0 (Route.bc (Route.ab part341)) (Route.bc (Route.ab part342)))
private theorem part344 : Route 7 9 14 7 46 0 26 :=
  (Route.split 7 9 7 7 4 3 22 24 0 0 26 (Route.bc part336) (Route.bc part343))
private theorem part345 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part12 part1)
private theorem part346 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part13 part345)
private theorem part347 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part346) (Route.bc part346)))
private theorem part348 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part346) (Route.bc part347)))
private theorem part349 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part113 part45)
private theorem part350 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part348)) (Route.bc (Route.ab part349))))
private theorem part351 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part131)))
private theorem part352 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part309)) (Route.bc (Route.ab part309))))
private theorem part353 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part80)))
private theorem part354 : Route 4 4 7 0 1 13 8 :=
  (Route.split 4 4 3 4 0 0 0 1 6 7 8 (Route.bc (Route.ab part351)) part353)
private theorem part355 : Route 4 7 7 1 3 12 12 :=
  (Route.split 4 7 3 4 1 0 2 1 4 8 12 (Route.bc (Route.ab part350)) (Route.bc part354))
private theorem part356 : Route 7 7 9 4 23 28 0 :=
  (Route.split 7 7 4 5 1 3 12 11 12 16 0 (Route.bc (Route.ab part355)) (Route.bc (Route.ab part335)))
private theorem part357 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 1 1 1 2 5 (Route.bc part279) (Route.bc part10)))
private theorem part358 : Route 4 4 7 2 1 10 6 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 5 5 3 3 1 (Route.bc (Route.ab part357)) (Route.bc (Route.ab part357)))))
private theorem part359 : Route 4 7 7 3 2 9 11 :=
  (Route.bc (Route.split 4 7 3 4 1 2 1 1 5 6 9 (Route.bc (Route.ab part211)) (Route.bc part358)))
private theorem part360 : Route 3 4 5 0 8 9 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 4 0 0 9 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part87))))
private theorem part361 : Route 3 5 7 0 14 0 9 :=
  (Route.split 3 5 3 4 0 0 6 8 0 0 9 (Route.bc part70) (Route.bc part360))
private theorem part362 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part4 part149)
private theorem part363 : Route 2 4 7 1 4 4 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 2 2 1 2 4 (Route.bc part362) (Route.bc part136)))
private theorem part364 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part112 part254)
private theorem part365 : Route 2 3 7 1 8 3 1 :=
  (Route.split 2 3 3 4 1 0 3 5 1 2 1 part270 part281)
private theorem part366 : Route 3 4 7 1 4 8 4 :=
  (Route.bc (Route.split 3 7 2 2 0 1 1 3 3 1 8 (Route.bc (Route.ab part364)) (Route.bc (Route.ab part365))))
private theorem part367 : Route 4 5 7 2 12 3 7 :=
  (Route.bc (Route.split 4 7 2 3 1 1 4 8 3 4 3 (Route.bc (Route.ab part363)) (Route.bc (Route.ab part366))))
private theorem part368 : Route 5 7 7 2 3 12 16 :=
  (Route.bc (Route.split 5 7 3 4 0 2 0 3 9 7 12 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part367))))
private theorem part369 : Route 7 7 9 5 21 27 0 :=
  (Route.split 7 7 4 5 3 2 9 12 11 16 0 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part368)))
private theorem part370 : Route 7 9 14 9 44 0 23 :=
  (Route.split 7 9 7 7 4 5 23 21 0 0 23 (Route.bc part356) (Route.bc part369))
private theorem part371 : Route 9 14 14 16 0 37 49 :=
  (Route.bc (Route.split 9 14 7 7 7 9 0 0 26 23 37 (Route.bc (Route.ab part344)) (Route.bc (Route.ab part370))))
private theorem part372 : Route 9 14 23 26 0 81 27 :=
  (Route.split 9 14 9 14 10 16 0 0 32 49 27 (Route.bc part326) (Route.bc part371))
private theorem part373 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 part6 part287)
private theorem part374 : Route 2 4 7 1 12 0 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 6 6 1 2 0 (Route.bc (Route.ab part373)) (Route.bc (Route.ab part10))))
private theorem part375 : Route 4 5 7 2 2 11 7 :=
  (Route.bc (Route.split 4 7 2 3 1 1 0 2 3 4 11 (Route.bc (Route.ab part374)) (Route.bc (Route.ab part350))))
private theorem part376 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part3) (Route.bc part3))
private theorem part377 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part149))))
private theorem part378 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part79)) part377)
private theorem part379 : Route 4 4 6 1 1 11 6 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 2 4 11 (Route.bc (Route.ab part378)) (Route.bc (Route.ab part132))))
private theorem part380 : Route 4 6 7 1 1 12 11 :=
  (Route.split 4 6 3 4 0 1 0 1 6 6 11 (Route.bc (Route.ab part265)) (Route.bc part379))
private theorem part381 : Route 4 7 11 3 3 18 10 :=
  (Route.split 4 7 5 6 2 1 2 1 7 11 10 (Route.bc part375) (Route.bc part380))
private theorem part382 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part309 part9)
private theorem part383 : Route 2 4 8 0 14 1 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 7 7 2 2 1 (Route.bc (Route.ab part382)) (Route.bc (Route.ab part382))))
private theorem part384 : Route 3 4 8 1 13 1 5 :=
  (Route.split 3 4 4 4 0 1 8 5 0 1 5 part351 part210)
private theorem part385 : Route 4 5 8 1 2 13 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 1 1 4 5 13 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part384))))
private theorem part386 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part9) (Route.bc part9)))
private theorem part387 : Route 2 4 6 0 3 6 3 :=
  (Route.split 2 4 2 4 0 0 1 2 2 4 3 (Route.bc part9) (Route.bc part386))
private theorem part388 : Route 4 4 6 1 2 10 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 6 4 3 3 2 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part97)))))
private theorem part389 : Route 4 6 8 2 4 12 9 :=
  (Route.split 4 6 4 4 1 1 2 2 6 6 9 (Route.bc part388) (Route.bc part388))
private theorem part390 : Route 4 8 11 3 6 18 11 :=
  (Route.split 4 8 5 6 1 2 2 4 9 9 11 (Route.bc part385) (Route.bc part389))
private theorem part391 : Route 4 11 15 6 9 21 15 :=
  (Route.split 4 11 7 8 3 3 3 6 10 11 15 (Route.bc part381) (Route.bc part390))
private theorem part392 : Route 4 6 15 3 3 24 9 :=
  (Route.split 4 6 6 9 1 2 1 2 10 14 9 part266 part314)
private theorem part393 : Route 4 12 15 6 6 21 18 :=
  (Route.bc (Route.split 4 15 6 6 3 3 3 3 9 9 21 (Route.bc part392) (Route.bc part392)))
private theorem part394 : Route 4 15 23 12 15 33 15 :=
  (Route.split 4 15 11 12 6 6 9 6 15 18 15 (Route.bc part391) (Route.bc part393))
private theorem part395 : Route 1 4 5 0 8 3 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 4 4 0 0 3 (Route.bc part295) (Route.bc part295)))
private theorem part396 : Route 1 5 7 0 14 0 3 :=
  (Route.split 1 5 3 4 0 0 6 8 0 0 3 (Route.bc part52) (Route.bc part395))
private theorem part397 : Route 2 5 7 0 14 0 6 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 0 0 3 3 14 (Route.bc (Route.ab part396)) (Route.bc (Route.ab part396)))))
private theorem part398 : Route 4 5 7 0 14 0 12 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 0 0 0 6 6 14 (Route.bc (Route.ab part397)) (Route.bc (Route.ab part397)))))
private theorem part399 : Route 5 7 11 2 3 28 12 :=
  (Route.split 5 7 4 7 0 2 0 3 12 16 12 (Route.bc (Route.ab part398)) (Route.bc part368))
private theorem part400 : Route 3 5 6 2 14 0 4 :=
  (Route.split 3 5 3 3 1 1 7 7 0 0 4 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part53)))
private theorem part401 : Route 4 5 6 1 15 1 7 :=
  (Route.split 4 5 3 3 0 1 9 6 0 1 7 (Route.bc (Route.ab part360)) (Route.bc (Route.ab part293)))
private theorem part402 : Route 5 6 7 3 1 11 13 :=
  (Route.split 5 6 3 4 2 1 0 1 4 7 13 (Route.bc (Route.ab part400)) (Route.bc (Route.ab part401)))
private theorem part403 : Route 5 7 12 6 2 26 8 :=
  (Route.split 5 7 6 6 3 3 1 1 13 13 8 (Route.bc part402) (Route.bc part402))
private theorem part404 : Route 5 7 23 8 5 54 6 :=
  (Route.split 5 7 11 12 2 6 3 2 28 26 6 part399 part403)
private theorem part405 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part102))))
private theorem part406 : Route 2 4 5 0 8 6 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 0 0 6 (Route.bc part405) (Route.bc part405)))
private theorem part407 : Route 2 5 8 0 16 0 6 :=
  (Route.split 2 5 4 4 0 0 8 8 0 0 6 (Route.bc part406) (Route.bc part406))
private theorem part408 : Route 5 5 8 1 1 15 13 :=
  (Route.bc (Route.split 5 8 2 3 0 1 0 1 6 7 15 (Route.bc (Route.ab part407)) (Route.bc (Route.ab part300))))
private theorem part409 : Route 5 6 8 2 2 14 14 :=
  (Route.split 5 6 4 4 1 1 1 1 7 7 14 (Route.bc (Route.ab part401)) (Route.bc (Route.ab part401)))
private theorem part410 : Route 5 8 11 3 3 27 13 :=
  (Route.split 5 8 5 6 1 2 1 2 13 14 13 (Route.bc part408) (Route.bc part409))
private theorem part411 : Route 5 8 12 4 4 28 12 :=
  (Route.bc (Route.split 5 12 4 4 2 2 2 2 6 6 28 (Route.bc (Route.ab part275)) (Route.bc (Route.ab part275))))
private theorem part412 : Route 5 8 23 7 7 55 9 :=
  (Route.split 5 8 11 12 3 4 3 4 27 28 9 part410 part411)
private theorem part413 : Route 5 15 23 15 12 47 15 :=
  (Route.bc (Route.split 5 23 7 8 8 7 5 7 6 9 47 (Route.bc part404) (Route.bc part412)))
private theorem part414 : Route 9 15 23 27 0 80 30 :=
  (Route.ab (Route.bc (Route.split 15 23 4 5 12 15 33 47 15 15 0 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part413)))))
private theorem part415 : Route 9 23 29 53 0 57 54 :=
  (Route.split 9 23 14 15 26 27 0 0 27 30 54 (Route.bc part372) (Route.bc part414))
private theorem part416 : Route 9 11 12 10 0 36 41 :=
  (Route.split 9 11 6 6 5 5 0 0 18 18 41 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part118)))
private theorem part417 : Route 4 4 5 0 1 9 8 :=
  (Route.split 4 4 2 3 0 0 0 1 4 5 8 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part81)))
private theorem part418 : Route 4 5 11 2 3 19 7 :=
  (Route.split 4 5 4 7 0 2 1 2 8 11 7 (Route.bc part417) part375)
private theorem part419 : Route 4 10 11 4 6 17 14 :=
  (Route.bc (Route.split 4 11 5 5 2 2 3 3 7 7 17 (Route.bc part418) (Route.bc part418)))
private theorem part420 : Route 4 11 17 7 9 24 14 :=
  (Route.split 4 11 7 10 3 4 3 6 10 14 14 (Route.bc part381) (Route.bc part419))
private theorem part421 : Route 5 5 9 3 1 14 11 :=
  (Route.split 5 5 3 6 1 2 0 1 5 9 11 (Route.bc (Route.ab part144)) part148)
private theorem part422 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part107)) (Route.bc part53))
private theorem part423 : Route 5 5 6 2 2 14 7 :=
  (Route.split 5 5 3 3 1 1 1 1 7 7 7 (Route.bc (Route.ab part422)) (Route.bc (Route.ab part422)))
private theorem part424 : Route 5 6 9 3 3 14 13 :=
  (Route.split 5 6 4 5 1 2 1 2 7 7 13 (Route.bc (Route.ab part401)) (Route.bc part423))
private theorem part425 : Route 5 9 11 6 4 24 11 :=
  (Route.split 5 9 5 6 3 3 1 3 11 13 11 (Route.bc part421) (Route.bc part424))
private theorem part426 : Route 5 11 17 9 7 24 21 :=
  (Route.split 5 11 8 9 3 6 3 4 13 11 21 (Route.bc part410) (Route.bc part425))
private theorem part427 : Route 9 11 17 16 0 48 35 :=
  (Route.ab (Route.bc (Route.split 11 17 4 5 7 9 24 24 14 21 0 (Route.bc (Route.ab part420)) (Route.bc (Route.ab part426)))))
private theorem part428 : Route 9 11 29 26 0 84 25 :=
  (Route.split 9 11 12 17 10 16 0 0 36 48 25 part416 part427)
private theorem part429 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part39) (Route.bc part121)))
private theorem part430 : Route 2 5 6 1 3 5 3 :=
  (Route.split 2 5 2 4 0 1 1 2 2 3 3 (Route.bc part39) (Route.bc part429))
private theorem part431 : Route 2 5 6 0 3 6 4 :=
  (Route.split 2 5 2 4 0 0 1 2 2 4 4 (Route.bc part39) (Route.bc part40))
private theorem part432 : Route 2 5 12 1 6 11 3 :=
  (Route.split 2 5 6 6 1 0 3 3 5 6 3 part430 part431)
private theorem part433 : Route 4 5 12 2 5 22 6 :=
  (Route.ab (Route.bc (Route.split 5 12 2 2 1 1 11 11 3 3 5 (Route.bc (Route.ab part432)) (Route.bc (Route.ab part432)))))
private theorem part434 : Route 2 2 12 1 2 9 1 :=
  (Route.split 2 2 6 6 0 1 1 1 5 4 1 part7 part96)
private theorem part435 : Route 2 3 12 1 3 9 2 :=
  (Route.split 2 3 6 6 0 1 3 0 4 5 2 part249 part23)
private theorem part436 : Route 2 5 12 2 5 8 3 :=
  (Route.bc (Route.split 2 12 2 3 1 1 2 3 1 2 8 (Route.bc part434) (Route.bc part435)))
private theorem part437 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part271)) (Route.bc part114)))
private theorem part438 : Route 3 3 5 0 0 5 6 :=
  (Route.split 3 3 2 3 0 0 0 0 2 3 6 (Route.bc (Route.ab part269)) part337)
private theorem part439 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part82)) part45)
private theorem part440 : Route 3 5 6 2 1 9 3 :=
  (Route.split 3 5 3 3 0 2 0 1 6 3 3 (Route.bc part438) (Route.bc part439))
private theorem part441 : Route 3 5 12 3 4 18 2 :=
  (Route.split 3 5 6 6 1 2 3 1 9 9 2 part437 part440)
private theorem part442 : Route 5 5 12 5 2 26 5 :=
  (Route.ab (Route.bc (Route.split 5 12 2 3 2 3 8 18 3 2 2 (Route.bc (Route.ab part436)) (Route.bc (Route.ab part441)))))
private theorem part443 : Route 5 9 12 7 48 0 11 :=
  (Route.bc (Route.split 5 12 4 5 2 5 22 26 6 5 0 (Route.bc (Route.ab part433)) (Route.bc (Route.ab part442))))
private theorem part444 : Route 9 11 12 13 0 42 28 :=
  (Route.bc (Route.split 9 12 5 6 7 6 0 0 11 17 42 (Route.bc (Route.ab part443)) (Route.bc (Route.ab part277))))
private theorem part445 : Route 9 12 17 19 0 45 36 :=
  (Route.split 9 12 6 11 6 13 0 0 17 28 36 (Route.bc (Route.ab part277)) (Route.bc part444))
private theorem part446 : Route 9 12 29 31 0 79 24 :=
  (Route.split 9 12 12 17 12 19 0 0 34 45 24 part278 part445)
private theorem part447 : Route 9 23 29 57 0 53 49 :=
  (Route.bc (Route.split 9 29 11 12 26 31 0 0 25 24 53 (Route.bc part428) (Route.bc part446)))
private theorem part448 : Route 9 29 46 110 0 103 0 :=
  (Route.split 9 29 23 23 53 57 0 0 54 49 0 (Route.bc part415) (Route.bc part447))
private theorem part449 : Route 9 46 56 213 0 0 0 :=
  (Route.split 9 46 27 29 103 110 0 0 0 0 0 (Route.bc part307) (Route.bc part448))
theorem route_9_46_56 : Route 9 46 56 213 0 0 0 := part449
private theorem part450 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part34) (Route.bc part35))
private theorem part451 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part450)) (Route.bc (Route.ab part49))))
private theorem part452 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part212)) (Route.bc part3))
private theorem part453 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part452)))
private theorem part454 : Route 3 3 4 0 1 5 5 :=
  (Route.split 3 3 2 2 0 0 0 1 3 2 5 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part453)))
private theorem part455 : Route 3 3 7 1 1 8 4 :=
  (Route.split 3 3 3 4 1 0 0 1 3 5 4 part451 part454)
private theorem part456 : Route 3 5 7 1 14 1 7 :=
  (Route.bc (Route.split 3 7 2 3 0 1 6 8 3 4 1 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part455))))
private theorem part457 : Route 3 7 9 2 25 12 0 :=
  (Route.split 3 7 4 5 1 1 11 14 5 7 0 (Route.bc part211) (Route.bc part456))
private theorem part458 : Route 6 7 9 4 23 24 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 2 12 12 0 0 23 (Route.bc (Route.ab part457)) (Route.bc (Route.ab part457)))))
private theorem part459 : Route 7 9 12 7 49 0 20 :=
  (Route.split 7 9 6 6 4 3 24 25 0 0 20 (Route.bc (Route.ab part458)) (Route.bc (Route.ab part173)))
private theorem part460 : Route 7 9 23 14 93 0 13 :=
  (Route.split 7 9 11 12 7 7 44 49 0 0 13 part203 part459)
private theorem part461 : Route 4 5 7 1 2 11 9 :=
  (Route.bc (Route.split 4 7 2 3 0 1 1 1 4 5 11 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part211))))
private theorem part462 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part6) part22)
private theorem part463 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part34)) (Route.bc part184))
private theorem part464 : Route 1 3 5 0 8 1 1 :=
  (Route.split 1 3 2 3 0 0 4 4 0 1 1 (Route.bc part59) part463)
private theorem part465 : Route 3 3 5 0 1 8 4 :=
  (Route.bc (Route.split 3 5 1 2 0 0 1 0 1 3 8 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part37))))
private theorem part466 : Route 3 5 5 1 12 0 6 :=
  (Route.bc (Route.split 3 5 2 3 1 0 4 8 2 4 0 (Route.bc (Route.ab part462)) (Route.bc (Route.ab part465))))
private theorem part467 : Route 5 5 7 2 1 13 11 :=
  (Route.split 5 5 3 4 1 1 0 1 6 7 11 (Route.bc (Route.ab part466)) (Route.bc (Route.ab part47)))
private theorem part468 : Route 5 7 9 3 24 20 0 :=
  (Route.split 5 7 4 5 1 2 11 13 9 11 0 (Route.bc (Route.ab part461)) (Route.bc (Route.ab part467)))
private theorem part469 : Route 7 9 11 6 45 0 21 :=
  (Route.split 7 9 5 6 3 3 20 25 0 0 21 (Route.bc (Route.ab part468)) (Route.bc (Route.ab part173)))
private theorem part470 : Route 7 9 23 13 94 0 14 :=
  (Route.split 7 9 11 12 6 7 45 49 0 0 14 part469 part459)
private theorem part471 : Route 9 14 23 27 0 80 27 :=
  (Route.bc (Route.split 9 23 7 7 14 13 0 0 13 14 80 (Route.bc (Route.ab part460)) (Route.bc (Route.ab part470))))
private theorem part472 : Route 9 23 28 53 0 54 54 :=
  (Route.split 9 23 14 14 27 26 0 0 27 27 54 (Route.bc part471) (Route.bc part372))
private theorem part473 : Route 7 9 12 7 48 0 20 :=
  (Route.split 7 9 5 7 3 4 20 28 0 0 20 (Route.bc (Route.ab part468)) (Route.bc (Route.ab part356)))
private theorem part474 : Route 9 12 13 13 0 37 42 :=
  (Route.split 9 12 6 7 6 7 0 0 17 20 42 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part473)))
private theorem part475 : Route 9 12 28 29 0 78 26 :=
  (Route.split 9 12 13 15 13 16 0 0 37 41 26 part474 part304)
private theorem part476 : Route 9 12 15 14 0 43 42 :=
  (Route.bc (Route.split 9 15 6 6 7 7 0 0 21 21 43 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part175))))
private theorem part477 : Route 9 12 28 25 0 82 31 :=
  (Route.split 9 12 13 15 11 14 0 0 39 43 31 part263 part476)
private theorem part478 : Route 9 24 28 54 0 53 57 :=
  (Route.bc (Route.split 9 28 12 12 29 25 0 0 26 31 53 (Route.bc part475) (Route.bc part477)))
private theorem part479 : Route 9 28 47 107 0 111 0 :=
  (Route.split 9 28 23 24 53 54 0 0 54 57 0 (Route.bc part472) (Route.bc part478))
private theorem part480 : Route 9 14 14 18 0 35 46 :=
  (Route.bc (Route.split 9 14 7 7 9 9 0 0 23 23 35 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part370))))
private theorem part481 : Route 9 14 23 28 0 78 25 :=
  (Route.split 9 14 9 14 10 18 0 0 32 46 25 (Route.bc part326) (Route.bc part480))
private theorem part482 : Route 7 9 11 5 45 0 23 :=
  (Route.split 7 9 5 6 2 3 21 24 0 0 23 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part286)))
private theorem part483 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part9))))
private theorem part484 : Route 4 4 5 1 2 9 5 :=
  (Route.split 4 4 2 3 0 1 1 1 4 5 5 (Route.bc (Route.ab part483)) (Route.bc (Route.ab part210)))
private theorem part485 : Route 4 5 8 2 3 11 8 :=
  (Route.split 4 5 4 4 1 1 1 2 6 5 8 (Route.bc part124) (Route.bc part484))
private theorem part486 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part6) (Route.bc part6))
private theorem part487 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part486 part25)
private theorem part488 : Route 2 5 8 0 5 6 5 :=
  (Route.bc (Route.split 2 8 2 3 0 0 2 3 2 3 6 (Route.bc part289) (Route.bc part487)))
private theorem part489 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part24) part49)
private theorem part490 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part207)) part139)
private theorem part491 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 0 2 2 2 6 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part490))))
private theorem part492 : Route 3 4 5 2 0 5 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 0 0 2 2 5 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part489))))
private theorem part493 : Route 3 5 8 3 2 8 4 :=
  (Route.split 3 5 4 4 1 2 2 0 4 4 4 (Route.bc part491) (Route.bc part492))
private theorem part494 : Route 5 5 8 3 2 14 9 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 0 3 6 8 5 4 2 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part493)))))
private theorem part495 : Route 5 8 9 5 25 17 0 :=
  (Route.split 5 8 4 5 2 3 11 14 8 9 0 (Route.bc (Route.ab part485)) (Route.bc (Route.ab part494)))
private theorem part496 : Route 8 9 11 9 41 0 21 :=
  (Route.split 8 9 5 6 5 4 17 24 0 0 21 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part174)))
private theorem part497 : Route 9 11 15 14 0 44 36 :=
  (Route.split 9 11 7 8 5 9 0 0 23 21 36 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part496)))
private theorem part498 : Route 3 9 15 3 55 0 11 :=
  (Route.split 3 9 7 8 1 2 27 28 0 0 11 (Route.bc part166) (Route.bc part170))
private theorem part499 : Route 6 9 15 6 52 0 22 :=
  (Route.ab (Route.bc (Route.split 9 15 3 3 3 3 0 0 11 11 52 (Route.bc (Route.ab part498)) (Route.bc (Route.ab part498)))))
private theorem part500 : Route 9 12 15 12 0 46 44 :=
  (Route.bc (Route.split 9 15 6 6 6 6 0 0 22 22 46 (Route.bc (Route.ab part499)) (Route.bc (Route.ab part499))))
private theorem part501 : Route 9 15 23 26 0 80 32 :=
  (Route.split 9 15 11 12 14 12 0 0 36 44 32 (Route.bc part497) (Route.bc part500))
private theorem part502 : Route 9 23 29 54 0 57 52 :=
  (Route.split 9 23 14 15 28 26 0 0 25 32 52 (Route.bc part481) (Route.bc part501))
private theorem part503 : Route 3 9 14 4 49 0 10 :=
  (Route.split 3 9 7 7 2 2 24 25 0 0 10 (Route.bc part90) (Route.bc part457))
private theorem part504 : Route 3 9 29 7 104 0 7 :=
  (Route.split 3 9 14 15 4 3 49 55 0 0 7 part503 part498)
private theorem part505 : Route 6 9 29 14 97 0 14 :=
  (Route.ab (Route.bc (Route.split 9 29 3 3 7 7 0 0 7 7 97 (Route.bc (Route.ab part504)) (Route.bc (Route.ab part504)))))
private theorem part506 : Route 9 12 29 28 0 83 28 :=
  (Route.bc (Route.split 9 29 6 6 14 14 0 0 14 14 83 (Route.bc (Route.ab part505)) (Route.bc (Route.ab part505))))
private theorem part507 : Route 6 9 15 8 50 0 20 :=
  (Route.ab (Route.bc (Route.split 9 15 3 3 4 4 0 0 10 10 50 (Route.bc (Route.ab part225)) (Route.bc (Route.ab part225)))))
private theorem part508 : Route 6 9 29 15 96 0 13 :=
  (Route.split 6 9 14 15 7 8 46 50 0 0 13 part232 part507)
private theorem part509 : Route 9 12 29 29 0 82 27 :=
  (Route.bc (Route.split 9 29 6 6 15 14 0 0 13 14 82 (Route.bc (Route.ab part508)) (Route.bc (Route.ab part505))))
private theorem part510 : Route 9 24 29 57 0 54 55 :=
  (Route.bc (Route.split 9 29 12 12 28 29 0 0 28 27 54 (Route.bc part506) (Route.bc part509)))
private theorem part511 : Route 9 29 47 111 0 107 0 :=
  (Route.split 9 29 23 24 54 57 0 0 52 55 0 (Route.bc part502) (Route.bc part510))
private theorem part512 : Route 9 47 57 218 0 0 0 :=
  (Route.split 9 47 28 29 107 111 0 0 0 0 0 (Route.bc part479) (Route.bc part511))
theorem route_9_47_57 : Route 9 47 57 218 0 0 0 := part512
private theorem part513 : Route 2 4 8 1 2 6 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 1 1 1 2 6 (Route.bc part288) (Route.bc part382)))
private theorem part514 : Route 2 6 8 1 3 6 5 :=
  (Route.bc (Route.split 2 8 2 4 0 1 1 2 2 3 6 (Route.bc part382) (Route.bc part513)))
private theorem part515 : Route 2 8 12 2 6 10 5 :=
  (Route.split 2 8 6 6 1 1 3 3 5 5 5 (Route.bc part514) (Route.bc part514))
private theorem part516 : Route 4 8 12 4 4 20 10 :=
  (Route.ab (Route.bc (Route.split 8 12 2 2 2 2 10 10 5 5 4 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part515)))))
private theorem part517 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part24) part254)
private theorem part518 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part139 part269)
private theorem part519 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part517)) (Route.bc (Route.ab part518))))
private theorem part520 : Route 2 3 6 0 10 0 3 :=
  (Route.split 2 3 3 3 0 0 5 5 0 0 3 part36 part36)
private theorem part521 : Route 3 4 6 1 1 9 4 :=
  (Route.bc (Route.split 3 6 2 2 0 1 0 1 3 1 9 (Route.bc (Route.ab part520)) (Route.bc (Route.ab part271))))
private theorem part522 : Route 3 4 12 1 3 18 4 :=
  (Route.split 3 4 6 6 0 1 2 1 9 9 4 part519 part521)
private theorem part523 : Route 3 8 12 2 6 17 8 :=
  (Route.bc (Route.split 3 12 4 4 1 1 3 3 4 4 17 (Route.bc part522) (Route.bc part522)))
private theorem part524 : Route 5 8 12 4 4 27 13 :=
  (Route.ab (Route.bc (Route.split 8 12 2 3 2 2 10 17 5 8 4 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part523)))))
private theorem part525 : Route 8 9 12 8 47 0 23 :=
  (Route.bc (Route.split 8 12 4 5 4 4 20 27 10 13 0 (Route.bc (Route.ab part516)) (Route.bc (Route.ab part524))))
private theorem part526 : Route 9 12 15 15 0 43 40 :=
  (Route.split 9 12 7 8 7 8 0 0 20 23 40 (Route.bc (Route.ab part473)) (Route.bc (Route.ab part525)))
private theorem part527 : Route 9 15 24 27 0 84 31 :=
  (Route.split 9 15 12 12 12 15 0 0 44 40 31 (Route.bc part500) (Route.bc part526))
private theorem part528 : Route 9 15 24 30 0 81 27 :=
  (Route.split 9 15 12 12 16 14 0 0 39 42 27 (Route.bc part304) (Route.bc part476))
private theorem part529 : Route 9 24 30 57 0 58 54 :=
  (Route.split 9 24 15 15 27 30 0 0 31 27 54 (Route.bc part527) (Route.bc part528))
private theorem part530 : Route 9 24 58 111 0 111 0 :=
  (Route.split 9 24 28 30 54 57 0 0 53 58 0 part478 part529)
private theorem part531 : Route 9 48 58 222 0 0 0 :=
  (Route.bc (Route.split 9 58 24 24 111 111 0 0 0 0 0 (Route.bc part530) (Route.bc part530)))
theorem route_9_48_58 : Route 9 48 58 222 0 0 0 := part531
private theorem part532 : Route 7 9 24 14 97 0 13 :=
  (Route.split 7 9 12 12 7 7 49 48 0 0 13 part459 part473)
private theorem part533 : Route 9 14 24 28 0 83 26 :=
  (Route.bc (Route.split 9 24 7 7 14 14 0 0 13 13 83 (Route.bc (Route.ab part532)) (Route.bc (Route.ab part532))))
private theorem part534 : Route 9 24 29 55 0 57 56 :=
  (Route.split 9 24 14 15 28 27 0 0 26 31 56 (Route.bc part533) (Route.bc part527))
private theorem part535 : Route 7 9 13 6 55 0 21 :=
  (Route.split 7 9 6 7 3 3 25 30 0 0 21 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part343)))
private theorem part536 : Route 7 9 25 13 103 0 14 :=
  (Route.split 7 9 12 13 7 6 48 55 0 0 14 part473 part535)
private theorem part537 : Route 7 9 13 7 53 0 20 :=
  (Route.split 7 9 6 7 3 4 25 28 0 0 20 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part356)))
private theorem part538 : Route 7 9 25 14 102 0 13 :=
  (Route.split 7 9 12 13 7 7 49 53 0 0 13 part459 part537)
private theorem part539 : Route 9 14 25 27 0 89 27 :=
  (Route.bc (Route.split 9 25 7 7 13 14 0 0 14 13 89 (Route.bc (Route.ab part536)) (Route.bc (Route.ab part538))))
private theorem part540 : Route 3 4 4 0 7 1 6 :=
  (Route.split 3 4 2 2 0 0 3 4 1 0 6 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part131)))
private theorem part541 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part542 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 0 1 0 part541 part194)
private theorem part543 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 0 3 0 0 1 (Route.bc part542) (Route.bc (Route.ab part101))))
private theorem part544 : Route 2 2 5 1 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 1 3 1 0 0 3 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part543)))))
private theorem part545 : Route 2 3 5 1 7 3 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part544))))
private theorem part546 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part6)) (Route.bc part36))
private theorem part547 : Route 3 4 5 1 8 7 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 5 0 0 7 (Route.bc (Route.ab part545)) (Route.bc (Route.ab part546))))
private theorem part548 : Route 3 4 9 1 15 13 0 :=
  (Route.split 3 4 4 5 0 1 7 8 6 7 0 (Route.bc part540) part547)
private theorem part549 : Route 3 8 9 2 29 12 0 :=
  (Route.bc (Route.split 3 9 4 4 1 1 14 15 0 0 12 (Route.bc part89) (Route.bc part548)))
private theorem part550 : Route 6 8 9 4 27 24 0 :=
  (Route.ab (Route.bc (Route.split 8 9 3 3 2 2 12 12 0 0 27 (Route.bc (Route.ab part549)) (Route.bc (Route.ab part549)))))
private theorem part551 : Route 1 2 4 0 5 2 0 :=
  (Route.split 1 2 2 2 0 0 3 2 1 1 0 (Route.bc part61) (Route.bc part2))
private theorem part552 : Route 2 2 4 0 4 5 0 :=
  (Route.bc (Route.split 2 4 1 1 0 0 2 2 0 0 5 (Route.bc (Route.ab part551)) (Route.bc (Route.ab part551))))
private theorem part553 : Route 2 4 4 0 7 0 5 :=
  (Route.split 2 4 2 2 0 0 4 3 0 0 5 (Route.bc part552) (Route.bc part79))
private theorem part554 : Route 2 4 4 1 6 0 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 3 3 1 2 0 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part9))))
private theorem part555 : Route 4 4 4 1 0 6 8 :=
  (Route.bc (Route.split 4 4 2 2 0 1 0 0 5 3 6 (Route.bc (Route.ab part553)) (Route.bc (Route.ab part554))))
private theorem part556 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part483))))
private theorem part557 : Route 4 4 8 1 1 12 8 :=
  (Route.split 4 4 4 4 1 0 0 1 6 6 8 part555 part556)
private theorem part558 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part382) (Route.bc part382)))
private theorem part559 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part254)) (Route.bc (Route.ab part254)))
private theorem part560 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part559 part255)
private theorem part561 : Route 4 5 8 1 17 1 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 7 10 4 5 1 (Route.bc (Route.ab part558)) (Route.bc (Route.ab part560))))
private theorem part562 : Route 4 8 9 2 29 17 0 :=
  (Route.split 4 8 4 5 1 1 12 17 8 9 0 (Route.bc (Route.ab part557)) (Route.bc part561))
private theorem part563 : Route 7 8 9 4 27 29 0 :=
  (Route.ab (Route.bc (Route.split 8 9 3 4 2 2 12 17 0 0 27 (Route.bc (Route.ab part549)) (Route.bc (Route.ab part562)))))
private theorem part564 : Route 8 9 13 8 53 0 23 :=
  (Route.split 8 9 6 7 4 4 24 29 0 0 23 (Route.bc (Route.ab part550)) (Route.bc (Route.ab part563)))
private theorem part565 : Route 8 9 25 16 100 0 15 :=
  (Route.split 8 9 12 13 8 8 47 53 0 0 15 part525 part564)
private theorem part566 : Route 9 15 25 30 0 86 28 :=
  (Route.bc (Route.split 9 25 7 8 14 16 0 0 13 15 86 (Route.bc (Route.ab part538)) (Route.bc (Route.ab part565))))
private theorem part567 : Route 9 25 29 57 0 55 59 :=
  (Route.split 9 25 14 15 27 30 0 0 27 28 59 (Route.bc part539) (Route.bc part566))
private theorem part568 : Route 9 29 49 112 0 115 0 :=
  (Route.split 9 29 24 25 55 57 0 0 56 59 0 (Route.bc part534) (Route.bc part567))
private theorem part569 : Route 4 4 6 0 0 12 8 :=
  (Route.bc (Route.split 4 6 2 2 0 0 0 0 4 4 12 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part132))))
private theorem part570 : Route 4 6 8 1 1 14 11 :=
  (Route.split 4 6 4 4 0 1 0 1 8 6 11 (Route.bc part569) (Route.bc part379))
private theorem part571 : Route 2 3 4 0 2 3 3 :=
  (Route.bc (Route.split 2 4 1 2 0 0 1 1 1 2 3 (Route.bc (Route.ab part213)) (Route.bc part9)))
private theorem part572 : Route 2 3 8 0 2 7 3 :=
  (Route.split 2 3 4 4 0 0 0 2 4 3 3 part486 part571)
private theorem part573 : Route 2 7 8 1 4 6 6 :=
  (Route.bc (Route.split 2 8 3 4 0 1 2 2 3 3 6 (Route.bc part572) (Route.bc part513)))
private theorem part574 : Route 2 7 8 1 4 7 5 :=
  (Route.split 2 7 4 4 0 1 2 2 4 3 5 (Route.bc part330) (Route.bc part357))
private theorem part575 : Route 4 7 8 2 3 13 11 :=
  (Route.ab (Route.bc (Route.split 7 8 2 2 1 1 6 7 6 5 3 (Route.bc (Route.ab part573)) (Route.bc (Route.ab part574)))))
private theorem part576 : Route 4 8 13 3 4 22 12 :=
  (Route.split 4 8 6 7 1 2 1 3 11 11 12 (Route.bc part570) (Route.bc part575))
private theorem part577 : Route 1 1 5 1 1 2 0 :=
  (Route.split 1 1 2 3 0 1 0 1 1 1 0 part182 part216)
private theorem part578 : Route 1 2 5 1 3 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 1 2 1 0 0 2 (Route.bc part101) (Route.bc part577)))
private theorem part579 : Route 2 2 5 1 3 5 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 1 0 2 3 0 0 3 (Route.bc (Route.ab part578)) (Route.bc (Route.ab part295)))))
private theorem part580 : Route 2 4 5 1 7 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 1 4 3 0 0 5 (Route.bc part405) (Route.bc part579)))
private theorem part581 : Route 2 5 8 1 15 0 5 :=
  (Route.split 2 5 4 4 1 0 7 8 0 0 5 (Route.bc part580) (Route.bc part406))
private theorem part582 : Route 4 5 8 1 15 0 11 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 0 0 0 5 6 15 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part407)))))
private theorem part583 : Route 5 7 8 2 1 14 18 :=
  (Route.bc (Route.split 5 8 3 4 1 1 1 0 7 11 14 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part582))))
private theorem part584 : Route 5 8 13 4 3 32 12 :=
  (Route.split 5 8 6 7 2 2 2 1 14 18 12 (Route.bc part409) (Route.bc part583))
private theorem part585 : Route 8 9 13 7 54 0 24 :=
  (Route.bc (Route.split 8 13 4 5 3 4 22 32 12 12 0 (Route.bc (Route.ab part576)) (Route.bc (Route.ab part584))))
private theorem part586 : Route 8 9 25 15 101 0 16 :=
  (Route.split 8 9 12 13 8 7 47 54 0 0 16 part525 part585)
private theorem part587 : Route 9 15 25 28 0 88 30 :=
  (Route.bc (Route.split 9 25 7 8 13 15 0 0 14 16 88 (Route.bc (Route.ab part536)) (Route.bc (Route.ab part586))))
private theorem part588 : Route 2 3 7 0 0 7 3 :=
  (Route.split 2 3 3 4 0 0 0 0 3 4 3 part16 part486)
private theorem part589 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part6) (Route.bc part21))
private theorem part590 : Route 2 3 7 1 0 6 2 :=
  (Route.split 2 3 3 4 0 1 0 0 3 3 2 part16 part589)
private theorem part591 : Route 2 6 7 1 0 6 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 0 0 3 2 6 (Route.bc part588) (Route.bc part590)))
private theorem part592 : Route 2 6 15 2 3 12 4 :=
  (Route.split 2 6 7 8 1 1 0 3 6 6 4 part591 part514)
private theorem part593 : Route 2 3 7 0 5 6 2 :=
  (Route.split 2 3 3 4 0 0 3 2 2 4 2 part139 part244)
private theorem part594 : Route 2 7 7 1 7 5 5 :=
  (Route.split 2 7 3 4 0 1 5 2 2 3 5 (Route.bc part593) (Route.bc part357))
private theorem part595 : Route 2 7 15 2 11 12 4 :=
  (Route.split 2 7 7 8 1 1 7 4 5 7 4 part594 part574)
private theorem part596 : Route 2 13 15 4 14 10 8 :=
  (Route.bc (Route.split 2 15 6 7 2 2 3 11 4 4 10 (Route.bc part592) (Route.bc part595)))
private theorem part597 : Route 2 3 15 1 3 12 2 :=
  (Route.split 2 3 7 8 1 0 0 3 6 6 2 part590 part487)
private theorem part598 : Route 2 6 15 2 6 11 4 :=
  (Route.bc (Route.split 2 15 3 3 1 1 3 3 2 2 11 (Route.bc part597) (Route.bc part597)))
private theorem part599 : Route 2 2 15 1 2 12 1 :=
  (Route.split 2 2 7 8 0 1 1 1 6 6 1 part10 part288)
private theorem part600 : Route 2 4 15 2 4 11 2 :=
  (Route.bc (Route.split 2 15 2 2 1 1 2 2 1 1 11 (Route.bc part599) (Route.bc part599)))
private theorem part601 : Route 2 7 15 3 7 10 4 :=
  (Route.bc (Route.split 2 15 3 4 1 2 3 4 2 2 10 (Route.bc part597) (Route.bc part600)))
private theorem part602 : Route 2 13 15 5 13 8 8 :=
  (Route.bc (Route.split 2 15 6 7 2 3 6 7 4 4 8 (Route.bc part598) (Route.bc part601)))
private theorem part603 : Route 4 13 15 9 9 18 16 :=
  (Route.ab (Route.bc (Route.split 13 15 2 2 4 5 10 8 8 8 9 (Route.bc (Route.ab part596)) (Route.bc (Route.ab part602)))))
private theorem part604 : Route 4 15 25 15 15 34 12 :=
  (Route.split 4 15 12 13 6 9 6 9 18 16 12 (Route.bc part393) (Route.bc part603))
private theorem part605 : Route 3 4 5 0 12 6 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 6 6 0 0 6 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part69))))
private theorem part606 : Route 3 5 8 1 22 0 5 :=
  (Route.split 3 5 4 4 0 1 12 10 0 0 5 (Route.bc part605) (Route.bc part320))
private theorem part607 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 4 4 1 0 0 3 3 2 2 part589 part25)
private theorem part608 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part112)))
private theorem part609 : Route 3 3 8 0 4 12 3 :=
  (Route.split 3 3 4 4 0 0 2 2 6 6 3 part608 part608)
private theorem part610 : Route 3 5 8 1 17 3 5 :=
  (Route.bc (Route.split 3 8 2 3 1 0 5 12 2 3 3 (Route.bc (Route.ab part607)) (Route.bc (Route.ab part609))))
private theorem part611 : Route 3 5 16 2 39 3 4 :=
  (Route.split 3 5 8 8 1 1 22 17 0 3 4 part606 part610)
private theorem part612 : Route 3 5 25 3 64 3 3 :=
  (Route.split 3 5 9 16 1 2 25 39 0 3 3 part321 part611)
private theorem part613 : Route 2 5 13 1 34 1 3 :=
  (Route.split 2 5 6 7 0 1 18 16 0 1 3 part273 part283)
private theorem part614 : Route 2 5 25 2 65 2 2 :=
  (Route.split 2 5 12 13 1 1 31 34 1 1 2 part274 part613)
private theorem part615 : Route 4 5 25 4 63 4 4 :=
  (Route.ab (Route.bc (Route.split 5 25 2 2 2 2 2 2 2 2 63 (Route.bc (Route.ab part614)) (Route.bc (Route.ab part614)))))
private theorem part616 : Route 5 7 25 7 7 60 7 :=
  (Route.bc (Route.split 5 25 3 4 3 4 3 4 3 4 60 (Route.bc (Route.ab part612)) (Route.bc (Route.ab part615))))
private theorem part617 : Route 5 8 25 8 8 59 8 :=
  (Route.bc (Route.split 5 25 4 4 4 4 4 4 4 4 59 (Route.bc (Route.ab part615)) (Route.bc (Route.ab part615))))
private theorem part618 : Route 5 15 25 15 15 52 15 :=
  (Route.bc (Route.split 5 25 7 8 7 8 7 8 7 8 52 (Route.bc part616) (Route.bc part617)))
private theorem part619 : Route 9 15 25 30 0 86 27 :=
  (Route.ab (Route.bc (Route.split 15 25 4 5 15 15 34 52 12 15 0 (Route.bc (Route.ab part604)) (Route.bc (Route.ab part618)))))
private theorem part620 : Route 9 25 30 58 0 57 58 :=
  (Route.split 9 25 15 15 28 30 0 0 30 27 58 (Route.bc part587) (Route.bc part619))
private theorem part621 : Route 9 30 49 115 0 112 0 :=
  (Route.split 9 30 24 25 57 58 0 0 54 58 0 (Route.bc part529) (Route.bc part620))
private theorem part622 : Route 9 49 59 227 0 0 0 :=
  (Route.split 9 49 29 30 112 115 0 0 0 0 0 (Route.bc part568) (Route.bc part621))
theorem route_9_49_59 : Route 9 49 59 227 0 0 0 := part622

end RectangularH3.SplitRoute26
