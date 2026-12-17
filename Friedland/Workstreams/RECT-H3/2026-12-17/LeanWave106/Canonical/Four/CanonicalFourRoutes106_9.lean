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
private theorem part3 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part4 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part3))
private theorem part5 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab (Route.bc part4))))))
private theorem part6 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part7 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part6)) (Route.bc (Route.ab (Route.bc part6))))
private theorem part8 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part6)) part7)
private theorem part9 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part10 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part9)
private theorem part11 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part10) (Route.bc part1))
private theorem part12 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part6)))
private theorem part13 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part6)) (Route.ab part12))
private theorem part14 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part8) (Route.bc part13))
private theorem part15 : Route 2 3 7 1 5 5 1 :=
  (Route.split 2 3 3 4 0 1 3 2 2 3 1 part5 part14)
private theorem part16 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part17 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part16 part1)
private theorem part18 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part17) (Route.bc part17)))
private theorem part19 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part17) (Route.bc part18)))
private theorem part20 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part14)))))
private theorem part21 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part22 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part6)
private theorem part23 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part11)
private theorem part24 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part23))))
private theorem part25 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part21) (Route.bc part24))
private theorem part26 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part3) (Route.bc part3))
private theorem part27 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part26)))))
private theorem part28 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part27))))
private theorem part29 : Route 3 4 7 2 3 4 5 :=
  (Route.split 3 4 3 4 1 1 2 1 1 3 5 (Route.bc part20) part28)
private theorem part30 : Route 3 6 7 3 8 3 6 :=
  (Route.bc (Route.split 3 7 2 4 1 2 5 3 1 5 3 (Route.bc (Route.ab part15)) (Route.bc part29)))
private theorem part31 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part8) (Route.bc part8))
private theorem part32 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19)))))
private theorem part33 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 2 2 0 1 6 3 0 1 2 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part14)))
private theorem part34 : Route 3 4 6 1 13 4 1 :=
  (Route.split 3 4 2 4 0 1 4 9 2 2 1 (Route.bc (Route.ab part31)) (Route.bc part33))
private theorem part35 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part7) (Route.bc (Route.ab part12)))
private theorem part36 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part7) part35)
private theorem part37 : Route 1 2 6 0 4 4 0 :=
  (Route.split 1 2 3 3 0 0 2 2 2 2 0 part3 part3)
private theorem part38 : Route 2 2 6 0 4 8 0 :=
  (Route.ab (Route.bc (Route.split 2 6 1 1 0 0 4 4 0 0 4 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part37)))))
private theorem part39 : Route 2 4 6 1 13 3 0 :=
  (Route.bc (Route.split 2 6 2 2 1 0 5 8 0 0 3 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part38))))
private theorem part40 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part7) (Route.bc part7))
private theorem part41 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part40))))
private theorem part42 : Route 2 4 6 0 14 2 2 :=
  (Route.split 2 4 3 3 0 0 7 7 1 1 2 (Route.bc part41) (Route.bc part41))
private theorem part43 : Route 4 4 6 1 5 13 2 :=
  (Route.bc (Route.split 4 6 2 2 1 0 3 2 0 2 13 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part42))))
private theorem part44 : Route 4 6 7 2 9 3 12 :=
  (Route.split 4 6 3 4 1 1 4 5 1 2 12 (Route.bc (Route.ab part34)) (Route.bc part43))
private theorem part45 : Route 6 7 7 5 6 6 18 :=
  (Route.bc (Route.split 6 7 3 4 3 2 3 3 6 12 6 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part44))))
private theorem part46 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part22)) (Route.bc part21))
private theorem part47 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part46))))
private theorem part48 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part25))))
private theorem part49 : Route 3 3 7 1 4 4 4 :=
  (Route.split 3 3 3 4 0 1 1 3 3 1 4 part47 (Route.ab part48))
private theorem part50 : Route 3 6 7 2 8 3 8 :=
  (Route.bc (Route.split 3 7 3 3 1 1 4 4 4 4 3 (Route.bc part49) (Route.bc part49)))
private theorem part51 : Route 3 4 4 0 4 2 7 :=
  (Route.split 3 4 2 2 0 0 2 2 1 1 7 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41)))
private theorem part52 : Route 3 4 7 1 6 3 6 :=
  (Route.split 3 4 3 4 1 0 2 4 1 2 6 (Route.bc part20) part51)
private theorem part53 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part54 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part53)
private theorem part55 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part54)
private theorem part56 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part55) (Route.bc (Route.ab part2))))
private theorem part57 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part56)) (Route.bc part13)))
private theorem part58 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22))))
private theorem part59 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part58) (Route.bc part21))
private theorem part60 : Route 2 3 7 1 5 3 2 :=
  (Route.split 2 3 3 4 1 0 2 3 1 2 2 part57 part59)
private theorem part61 : Route 2 3 7 0 6 3 3 :=
  (Route.split 2 3 3 4 0 0 3 3 1 2 3 part46 part59)
private theorem part62 : Route 3 4 7 1 6 5 5 :=
  (Route.bc (Route.split 3 7 2 2 1 0 3 3 2 3 5 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part61))))
private theorem part63 : Route 4 6 7 2 8 5 11 :=
  (Route.bc (Route.split 4 7 3 3 1 1 3 5 6 5 5 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part62))))
private theorem part64 : Route 6 7 7 4 8 6 19 :=
  (Route.bc (Route.split 6 7 3 4 2 2 3 5 8 11 6 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part63))))
private theorem part65 : Route 6 7 14 9 14 12 14 :=
  (Route.split 6 7 7 7 5 4 6 8 6 6 14 part45 part64)
private theorem part66 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part5))))
private theorem part67 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part3)) (Route.bc part13))
private theorem part68 : Route 3 3 4 2 2 2 2 :=
  (Route.split 3 3 2 2 1 1 1 1 1 1 2 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part67)))
private theorem part69 : Route 3 3 7 2 4 5 2 :=
  (Route.split 3 3 3 4 0 2 2 2 3 2 2 part66 part68)
private theorem part70 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part46 part25)
private theorem part71 : Route 3 4 7 2 4 5 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 2 2 2 2 5 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70))))
private theorem part72 : Route 3 7 7 4 8 3 6 :=
  (Route.bc (Route.split 3 7 3 4 2 2 4 4 2 4 3 (Route.bc part69) (Route.bc part71)))
private theorem part73 : Route 3 4 4 0 8 3 3 :=
  (Route.split 3 4 2 2 0 0 2 6 3 0 3 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part32)))
private theorem part74 : Route 3 4 7 1 14 4 2 :=
  (Route.split 3 4 3 4 1 0 6 8 1 3 2 (Route.bc (Route.ab part20)) part73)
private theorem part75 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part7 part7)
private theorem part76 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part7 part12)
private theorem part77 : Route 2 4 4 1 4 1 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 2 2 2 1 1 (Route.bc part75) (Route.bc (Route.ab part76))))
private theorem part78 : Route 4 4 4 2 2 3 6 :=
  (Route.bc (Route.split 4 4 2 2 1 1 1 1 3 3 3 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part77))))
private theorem part79 : Route 4 4 7 2 5 13 2 :=
  (Route.split 4 4 3 4 0 2 2 3 7 6 2 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part78)))
private theorem part80 : Route 4 7 7 3 9 4 12 :=
  (Route.split 4 7 3 4 1 2 4 5 2 2 12 (Route.bc (Route.ab part74)) (Route.bc part79))
private theorem part81 : Route 7 7 7 7 5 7 18 :=
  (Route.ab (Route.bc (Route.split 7 7 3 4 4 3 3 4 6 12 5 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part80)))))
private theorem part82 : Route 2 2 7 0 3 4 2 :=
  (Route.split 2 2 3 4 0 0 1 2 2 2 2 part8 part75)
private theorem part83 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part8 part76)
private theorem part84 : Route 2 4 7 1 8 2 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 4 4 2 1 2 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part83))))
private theorem part85 : Route 2 7 7 1 14 2 6 :=
  (Route.bc (Route.split 2 7 3 4 0 1 6 8 3 3 2 (Route.bc part61) (Route.bc part84)))
private theorem part86 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part23)) (Route.bc part21))
private theorem part87 : Route 2 3 7 2 6 1 1 :=
  (Route.split 2 3 3 4 1 1 3 3 0 1 1 part86 part25)
private theorem part88 : Route 3 3 4 2 1 3 2 :=
  (Route.split 3 3 2 2 1 1 0 1 2 1 2 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part67)))
private theorem part89 : Route 3 3 7 2 3 6 2 :=
  (Route.split 3 3 3 4 0 2 2 1 3 3 2 part66 part88)
private theorem part90 : Route 3 5 7 4 4 4 3 :=
  (Route.bc (Route.split 3 7 2 3 2 2 1 3 1 2 4 (Route.bc (Route.ab part87)) (Route.bc part89)))
private theorem part91 : Route 2 2 7 1 3 3 1 :=
  (Route.split 2 2 3 4 1 0 1 2 1 2 1 part13 part75)
private theorem part92 : Route 2 4 7 1 6 3 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 3 3 1 2 3 (Route.bc part91) (Route.bc part82)))
private theorem part93 : Route 4 5 7 2 6 5 9 :=
  (Route.bc (Route.split 4 7 2 3 1 1 3 3 3 6 5 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part52))))
private theorem part94 : Route 5 7 7 6 9 2 12 :=
  (Route.bc (Route.split 5 7 3 4 4 2 4 5 3 9 2 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part93))))
private theorem part95 : Route 7 7 7 7 4 8 18 :=
  (Route.bc (Route.split 7 7 2 5 1 6 2 2 6 12 8 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part94))))
private theorem part96 : Route 7 7 14 14 9 15 11 :=
  (Route.split 7 7 7 7 7 7 5 4 7 8 11 part81 part95)
private theorem part97 : Route 7 13 14 23 27 0 25 :=
  (Route.bc (Route.split 7 14 6 7 9 14 12 15 14 11 0 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part96))))
private theorem part98 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part22)) (Route.bc part24))
private theorem part99 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 3 4 1 0 0 3 2 2 2 part98 part59)
private theorem part100 : Route 3 6 7 2 10 2 8 :=
  (Route.bc (Route.split 3 7 2 4 1 1 4 6 2 6 2 (Route.bc (Route.ab part99)) (Route.bc part52)))
private theorem part101 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part46)))
private theorem part102 : Route 3 4 6 1 11 4 2 :=
  (Route.split 3 4 3 3 0 1 5 6 3 1 2 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part20)))
private theorem part103 : Route 2 4 6 1 6 5 1 :=
  (Route.split 2 4 3 3 1 0 3 3 2 3 1 (Route.bc part25) (Route.bc part59))
private theorem part104 : Route 4 4 6 2 5 10 2 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 5 5 1 1 5 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103)))))
private theorem part105 : Route 4 6 7 3 9 4 9 :=
  (Route.split 4 6 3 4 1 2 4 5 2 2 9 (Route.bc (Route.ab part102)) (Route.bc part104))
private theorem part106 : Route 6 7 7 5 6 7 17 :=
  (Route.bc (Route.split 6 7 3 4 2 3 2 4 8 9 7 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part105))))
private theorem part107 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part108 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part107))))
private theorem part109 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part108)) part67)
private theorem part110 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part107))
private theorem part111 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part110)) (Route.bc (Route.ab (Route.bc part110))))))
private theorem part112 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part8)) part111)
private theorem part113 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 3 1 1 7 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part112))))
private theorem part114 : Route 3 4 7 1 6 10 2 :=
  (Route.split 3 4 2 5 0 1 2 4 3 7 2 (Route.bc (Route.ab part59)) part113)
private theorem part115 : Route 3 7 8 2 12 4 9 :=
  (Route.split 3 7 4 4 1 1 6 6 2 2 9 (Route.bc part114) (Route.bc part114))
private theorem part116 : Route 2 3 7 1 10 4 0 :=
  (Route.split 2 3 3 4 1 0 3 7 2 2 0 (Route.bc part86) part41)
private theorem part117 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part54))
private theorem part118 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part117)) (Route.bc part7))
private theorem part119 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part118)))
private theorem part120 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part108)) (Route.bc part13))
private theorem part121 : Route 2 3 7 1 10 2 1 :=
  (Route.split 2 3 3 4 0 1 5 5 1 1 1 part119 part120)
private theorem part122 : Route 3 4 7 2 6 9 1 :=
  (Route.bc (Route.split 3 7 2 2 1 1 4 2 0 1 9 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part121))))
private theorem part123 : Route 3 4 4 2 2 2 4 :=
  (Route.split 3 4 2 2 1 1 1 1 1 1 4 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part120)))
private theorem part124 : Route 3 4 7 3 3 8 1 :=
  (Route.split 3 4 3 4 1 2 1 2 4 4 1 (Route.bc part48) (Route.bc part123))
private theorem part125 : Route 3 7 8 5 9 2 6 :=
  (Route.split 3 7 4 4 2 3 6 3 1 1 6 (Route.bc part122) (Route.bc part124))
private theorem part126 : Route 6 7 8 7 7 6 15 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 2 5 4 2 9 6 7 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part125)))))
private theorem part127 : Route 6 7 15 12 13 13 10 :=
  (Route.split 6 7 7 8 5 7 6 7 7 6 10 part106 part126)
private theorem part128 : Route 3 7 7 4 8 2 7 :=
  (Route.bc (Route.split 3 7 3 4 2 2 5 3 2 5 2 (Route.bc (Route.ab part69)) (Route.bc part29)))
private theorem part129 : Route 7 7 7 7 5 6 19 :=
  (Route.ab (Route.bc (Route.split 7 7 3 4 4 3 2 4 7 12 5 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part80)))))
private theorem part130 : Route 4 7 7 3 23 4 4 :=
  (Route.split 4 7 3 4 1 2 10 13 2 2 4 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part79)))
private theorem part131 : Route 3 4 7 1 7 11 1 :=
  (Route.split 3 4 3 4 1 0 3 4 4 7 1 (Route.bc (Route.ab part48)) (Route.bc part51))
private theorem part132 : Route 2 4 7 1 7 6 1 :=
  (Route.split 2 4 3 4 0 1 3 4 3 3 1 (Route.bc part59) (Route.bc part77))
private theorem part133 : Route 4 4 7 2 6 12 2 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 6 6 1 1 6 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part132)))))
private theorem part134 : Route 4 7 7 3 23 3 5 :=
  (Route.split 4 7 3 4 1 2 11 12 1 2 5 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part133)))
private theorem part135 : Route 7 7 8 6 7 9 20 :=
  (Route.split 7 7 4 4 3 3 4 3 4 5 20 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part134)))
private theorem part136 : Route 7 7 15 13 12 15 13 :=
  (Route.split 7 7 7 8 7 6 5 7 6 9 13 part129 part135)
private theorem part137 : Route 7 13 15 25 28 0 23 :=
  (Route.bc (Route.split 7 15 6 7 12 13 13 15 10 13 0 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part136))))
private theorem part138 : Route 7 13 29 48 55 0 0 :=
  (Route.split 7 13 14 15 23 25 27 28 0 0 0 part97 part137)
private theorem part139 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part8) part14)
private theorem part140 : Route 2 6 7 2 9 2 4 :=
  (Route.split 2 6 3 4 1 1 3 6 1 1 4 (Route.bc part139) (Route.bc part103))
private theorem part141 : Route 4 6 7 4 7 4 8 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 2 2 2 2 4 4 7 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part140)))))
private theorem part142 : Route 6 7 8 6 7 20 5 :=
  (Route.split 6 7 4 4 2 4 3 4 12 8 5 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part141)))
private theorem part143 : Route 3 3 4 0 4 4 3 :=
  (Route.split 3 3 2 2 0 0 2 2 2 2 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))
private theorem part144 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8)))
private theorem part145 : Route 3 4 4 1 5 3 3 :=
  (Route.split 3 4 2 2 0 1 4 1 1 2 3 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part25)))
private theorem part146 : Route 3 4 7 1 9 6 3 :=
  (Route.split 3 4 3 4 0 1 4 5 3 3 3 (Route.bc part143) part145)
private theorem part147 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4)))))
private theorem part148 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part46)))
private theorem part149 : Route 3 4 7 1 2 6 6 :=
  (Route.split 3 4 3 4 0 1 1 1 3 3 6 (Route.bc part148) part28)
private theorem part150 : Route 3 7 8 2 11 9 5 :=
  (Route.split 3 7 4 4 1 1 9 2 3 6 5 (Route.bc part146) (Route.bc part149))
private theorem part151 : Route 2 4 4 2 2 1 2 :=
  (Route.bc (Route.split 2 4 2 2 1 1 1 1 1 1 1 (Route.bc part76) (Route.bc part76)))
private theorem part152 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18)))))
private theorem part153 : Route 2 4 4 0 4 0 6 :=
  (Route.split 2 4 2 2 0 0 2 2 0 0 6 (Route.bc part152) (Route.bc part152))
private theorem part154 : Route 4 4 4 2 1 2 8 :=
  (Route.bc (Route.split 4 4 2 2 2 0 1 0 2 6 2 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part153))))
private theorem part155 : Route 4 4 7 3 2 4 7 :=
  (Route.split 4 4 3 4 1 2 1 1 2 2 7 (Route.bc (Route.ab part33)) part154)
private theorem part156 : Route 4 4 7 2 5 6 6 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 3 3 3 3 5 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part92)))))
private theorem part157 : Route 4 7 8 5 8 13 2 :=
  (Route.split 4 7 4 4 3 2 2 6 7 6 2 (Route.bc part155) (Route.bc (Route.ab part156)))
private theorem part158 : Route 7 7 8 7 6 22 7 :=
  (Route.ab (Route.bc (Route.split 7 8 3 4 2 5 9 13 5 2 6 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part157)))))
private theorem part159 : Route 7 8 13 13 42 12 0 :=
  (Route.split 7 8 6 7 6 7 20 22 5 7 0 (Route.bc (Route.ab part142)) (Route.bc (Route.ab part158)))
private theorem part160 : Route 8 13 14 26 24 0 29 :=
  (Route.split 8 13 7 7 13 13 12 12 0 0 29 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part159)))
private theorem part161 : Route 2 2 6 0 3 6 1 :=
  (Route.split 2 2 2 4 0 0 1 2 2 4 1 (Route.bc part7) part40)
private theorem part162 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part9 part53)
private theorem part163 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part162)
private theorem part164 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part163) (Route.bc part2)))
private theorem part165 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part164)))))
private theorem part166 : Route 2 2 7 1 3 7 0 :=
  (Route.split 2 2 3 4 1 0 1 2 3 4 0 part165 part40)
private theorem part167 : Route 2 2 13 1 6 13 0 :=
  (Route.split 2 2 6 7 0 1 3 3 6 7 0 part161 part166)
private theorem part168 : Route 2 4 13 2 26 5 0 :=
  (Route.bc (Route.split 2 13 2 2 1 1 13 13 0 0 5 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part167))))
private theorem part169 : Route 2 4 6 1 12 2 1 :=
  (Route.split 2 4 3 3 0 1 7 5 1 1 1 (Route.bc part41) (Route.bc part120))
private theorem part170 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part76))))
private theorem part171 : Route 2 4 7 1 13 3 1 :=
  (Route.split 2 4 3 4 0 1 7 6 1 2 1 (Route.bc part41) (Route.bc part170))
private theorem part172 : Route 2 4 13 2 25 5 0 :=
  (Route.split 2 4 6 7 1 1 12 13 2 3 0 part169 part171)
private theorem part173 : Route 2 8 13 4 51 3 0 :=
  (Route.bc (Route.split 2 13 4 4 2 2 26 25 0 0 3 (Route.bc part168) (Route.bc part172)))
private theorem part174 : Route 4 8 13 8 47 6 0 :=
  (Route.ab (Route.bc (Route.split 8 13 2 2 4 4 3 3 0 0 47 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part173)))))
private theorem part175 : Route 8 8 13 16 12 39 0 :=
  (Route.bc (Route.split 8 13 4 4 8 8 6 6 0 0 39 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part174))))
private theorem part176 : Route 8 13 15 29 24 0 26 :=
  (Route.split 8 13 7 8 13 16 12 12 0 0 26 (Route.bc (Route.ab part159)) (Route.bc part175))
private theorem part177 : Route 8 13 29 55 48 0 0 :=
  (Route.split 8 13 14 15 26 29 24 24 0 0 0 part160 part176)
private theorem part178 : Route 13 15 29 103 0 0 0 :=
  (Route.bc (Route.split 13 29 7 8 48 55 0 0 0 0 0 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part177))))
theorem route_13_15_29 : Route 13 15 29 103 0 0 0 := part178
private theorem part179 : Route 2 3 4 0 7 1 2 :=
  (Route.split 2 3 2 2 0 0 3 4 1 0 2 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part108)))
private theorem part180 : Route 3 4 4 0 3 3 7 :=
  (Route.split 3 4 2 2 0 0 1 2 2 1 7 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part41)))
private theorem part181 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6)))
private theorem part182 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part181 part7)
private theorem part183 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc part76) (Route.bc part182)))
private theorem part184 : Route 4 4 4 2 1 4 6 :=
  (Route.ab (Route.bc (Route.split 4 4 2 2 1 1 2 2 3 3 1 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part183)))))
private theorem part185 : Route 4 4 7 2 7 13 1 :=
  (Route.split 4 4 3 4 0 2 3 4 7 6 1 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part184)))
private theorem part186 : Route 4 4 13 3 12 26 0 :=
  (Route.split 4 4 6 7 1 2 5 7 13 13 0 part43 part185)
private theorem part187 : Route 2 4 13 2 13 11 0 :=
  (Route.split 2 4 6 7 1 1 6 7 5 6 0 part103 part132)
private theorem part188 : Route 4 4 13 4 11 22 0 :=
  (Route.ab (Route.bc (Route.split 4 13 2 2 2 2 11 11 0 0 11 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part187)))))
private theorem part189 : Route 4 8 13 7 48 8 0 :=
  (Route.bc (Route.split 4 13 4 4 3 4 26 22 0 0 8 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part188))))
private theorem part190 : Route 8 8 13 14 16 41 0 :=
  (Route.bc (Route.split 8 13 4 4 7 7 8 8 0 0 41 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part189))))
private theorem part191 : Route 8 13 15 27 28 0 28 :=
  (Route.split 8 13 7 8 13 14 12 16 0 0 28 (Route.bc (Route.ab part159)) (Route.bc part190))
private theorem part192 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part53 part54)
private theorem part193 : Route 1 2 3 0 1 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 0 2 (Route.bc part192) (Route.bc part2)))
private theorem part194 : Route 1 2 6 0 3 3 1 :=
  (Route.split 1 2 3 3 0 0 2 1 1 2 1 part56 part193)
private theorem part195 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part196 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part2 part195)
private theorem part197 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part53 (Route.ab part53))
private theorem part198 : Route 1 1 4 1 1 2 0 :=
  (Route.split 1 1 2 2 0 1 1 0 1 1 0 part197 part162)
private theorem part199 : Route 1 1 7 1 1 3 0 :=
  (Route.split 1 1 3 4 0 1 0 1 1 2 0 part55 part198)
private theorem part200 : Route 1 2 7 1 4 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 1 3 1 0 0 3 (Route.bc part196) (Route.bc part199)))
private theorem part201 : Route 1 2 13 1 7 6 0 :=
  (Route.split 1 2 6 7 0 1 3 4 3 3 0 part194 part200)
private theorem part202 : Route 1 1 6 0 2 4 0 :=
  (Route.split 1 1 3 3 0 0 1 1 2 2 0 part2 part2)
private theorem part203 : Route 1 1 7 0 2 5 0 :=
  (Route.split 1 1 3 4 0 0 1 1 2 3 0 part2 part17)
private theorem part204 : Route 1 1 13 0 4 9 0 :=
  (Route.split 1 1 6 7 0 0 2 2 4 5 0 part202 part203)
private theorem part205 : Route 1 2 13 0 8 9 0 :=
  (Route.bc (Route.split 1 13 1 1 0 0 4 4 0 0 9 (Route.bc part204) (Route.bc part204)))
private theorem part206 : Route 2 2 13 1 7 15 0 :=
  (Route.ab (Route.bc (Route.split 2 13 1 1 1 0 6 9 0 0 7 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part205)))))
private theorem part207 : Route 1 1 3 1 0 2 0 :=
  (Route.split 1 1 1 2 0 1 0 0 1 1 0 part53 part162)
private theorem part208 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part197)
private theorem part209 : Route 1 1 6 1 1 3 0 :=
  (Route.split 1 1 3 3 1 0 0 1 2 1 0 part207 part208)
private theorem part210 : Route 1 2 6 1 3 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 1 2 1 0 0 3 (Route.bc part202) (Route.bc part209)))
private theorem part211 : Route 2 2 6 1 3 7 0 :=
  (Route.ab (Route.bc (Route.split 2 6 1 1 1 0 3 4 0 0 3 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part37)))))
private theorem part212 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part53)))
private theorem part213 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part212)))
private theorem part214 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part213)
private theorem part215 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part214))))
private theorem part216 : Route 2 2 7 0 3 8 1 :=
  (Route.split 2 2 3 4 0 0 1 2 4 4 1 part215 part40)
private theorem part217 : Route 2 2 13 1 6 15 0 :=
  (Route.split 2 2 6 7 1 0 3 3 7 8 0 part211 part216)
private theorem part218 : Route 2 4 13 2 13 14 0 :=
  (Route.bc (Route.split 2 13 2 2 1 1 7 6 0 0 14 (Route.bc part206) (Route.bc part217)))
private theorem part219 : Route 4 4 13 4 11 25 0 :=
  (Route.ab (Route.bc (Route.split 4 13 2 2 2 2 14 11 0 0 11 (Route.bc (Route.ab part218)) (Route.bc (Route.ab part187)))))
private theorem part220 : Route 4 8 13 8 47 7 0 :=
  (Route.bc (Route.split 4 13 4 4 4 4 22 25 0 0 7 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part219))))
private theorem part221 : Route 8 8 13 15 15 40 0 :=
  (Route.bc (Route.split 8 13 4 4 7 8 8 7 0 0 40 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part220))))
private theorem part222 : Route 8 13 15 28 27 0 27 :=
  (Route.split 8 13 7 8 13 15 12 15 0 0 27 (Route.bc (Route.ab part159)) (Route.bc part221))
private theorem part223 : Route 13 15 16 55 0 55 0 :=
  (Route.split 13 15 8 8 27 28 0 0 28 27 0 (Route.bc (Route.ab part191)) (Route.bc (Route.ab part222)))
private theorem part224 : Route 13 16 30 110 0 0 0 :=
  (Route.split 13 16 15 15 55 55 0 0 0 0 0 (Route.bc part223) (Route.bc part223))
theorem route_13_16_30 : Route 13 16 30 110 0 0 0 := part224
private theorem part225 : Route 2 3 3 0 2 1 4 :=
  (Route.split 2 3 1 2 0 0 1 1 0 1 4 (Route.bc (Route.ab part107)) (Route.bc part215))
private theorem part226 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part53 (Route.ab part162))
private theorem part227 : Route 1 2 3 1 1 1 1 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 0 0 1 1 (Route.bc part226) (Route.bc part192)))
private theorem part228 : Route 1 3 4 1 3 1 1 :=
  (Route.split 1 3 2 2 0 1 2 1 0 1 1 (Route.bc part3) (Route.bc part227))
private theorem part229 : Route 2 3 4 1 3 1 3 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 0 1 0 1 2 3 (Route.bc (Route.ab part228)) (Route.bc (Route.ab part26)))))
private theorem part230 : Route 2 3 7 1 5 2 3 :=
  (Route.split 2 3 3 4 0 1 2 3 1 1 3 part225 part229)
private theorem part231 : Route 3 4 7 1 5 5 6 :=
  (Route.bc (Route.split 3 7 2 2 1 0 2 3 3 3 5 (Route.bc (Route.ab part230)) (Route.bc (Route.ab part61))))
private theorem part232 : Route 4 6 7 3 10 3 10 :=
  (Route.bc (Route.split 4 7 3 3 2 1 5 5 4 6 3 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part231))))
private theorem part233 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part23))
private theorem part234 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part107) part233)
private theorem part235 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part22) (Route.bc part110))
private theorem part236 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part235)))))
private theorem part237 : Route 3 3 5 2 2 7 0 :=
  (Route.bc (Route.split 3 5 1 2 1 1 0 2 0 0 7 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part236))))
private theorem part238 : Route 3 3 5 0 4 6 3 :=
  (Route.split 3 3 2 3 0 0 2 2 2 4 3 (Route.bc (Route.ab part5)) (Route.bc part66))
private theorem part239 : Route 3 5 6 2 13 3 2 :=
  (Route.split 3 5 3 3 2 0 7 6 0 3 2 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part238)))
private theorem part240 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part108)) part5)
private theorem part241 : Route 2 5 6 1 14 3 1 :=
  (Route.split 2 5 3 3 1 0 7 7 1 2 1 (Route.bc part109) (Route.bc part240))
private theorem part242 : Route 4 5 6 2 13 6 2 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 3 3 1 1 13 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part241)))))
private theorem part243 : Route 5 6 7 4 9 4 11 :=
  (Route.split 5 6 3 4 2 2 3 6 2 2 11 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part242)))
private theorem part244 : Route 6 7 9 7 7 21 6 :=
  (Route.split 6 7 4 5 3 4 3 4 10 11 6 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part243)))
private theorem part245 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46)))
private theorem part246 : Route 3 4 7 1 15 5 1 :=
  (Route.split 3 4 3 4 0 1 6 9 3 2 1 (Route.bc (Route.ab part245)) (Route.bc part33))
private theorem part247 : Route 3 3 7 1 5 10 1 :=
  (Route.split 3 3 3 4 0 1 3 2 4 6 1 (Route.bc (Route.ab part66)) part20)
private theorem part248 : Route 3 5 7 2 15 4 2 :=
  (Route.bc (Route.split 3 7 2 3 1 1 5 10 1 1 4 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part247))))
private theorem part249 : Route 3 7 9 3 30 3 3 :=
  (Route.split 3 7 4 5 1 2 15 15 1 2 3 (Route.bc part246) (Route.bc part248))
private theorem part250 : Route 2 4 5 0 11 2 2 :=
  (Route.split 2 4 2 3 0 0 4 7 1 1 2 (Route.bc (Route.ab part40)) (Route.bc part41))
private theorem part251 : Route 2 5 7 1 18 3 1 :=
  (Route.split 2 5 3 4 1 0 7 11 1 2 1 (Route.bc part109) (Route.bc part250))
private theorem part252 : Route 2 7 9 2 31 2 2 :=
  (Route.split 2 7 4 5 1 1 13 18 1 1 2 (Route.bc part171) (Route.bc part251))
private theorem part253 : Route 4 7 9 4 29 4 4 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 2 2 2 2 2 2 29 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part252)))))
private theorem part254 : Route 7 7 9 7 7 26 7 :=
  (Route.bc (Route.split 7 9 3 4 3 4 3 4 3 4 26 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part253))))
private theorem part255 : Route 7 9 13 14 47 13 0 :=
  (Route.split 7 9 6 7 7 7 21 26 6 7 0 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part254)))
private theorem part256 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part164))
private theorem part257 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 1 2 2 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part4)))))
private theorem part258 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 1 0 0 1 3 3 2 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part46)))
private theorem part259 : Route 3 4 6 1 12 5 1 :=
  (Route.split 3 4 3 3 0 1 6 6 3 2 1 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part258)))
private theorem part260 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part7) (Route.ab (Route.bc part7)))
private theorem part261 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part7) part260)
private theorem part262 : Route 2 4 6 0 13 4 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 8 5 0 1 4 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part261))))
private theorem part263 : Route 4 4 6 1 6 12 2 :=
  (Route.bc (Route.split 4 6 2 2 0 1 4 2 1 1 12 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part169))))
private theorem part264 : Route 4 6 7 2 11 3 11 :=
  (Route.split 4 6 3 4 1 1 5 6 1 2 11 (Route.bc (Route.ab part259)) (Route.bc part263))
private theorem part265 : Route 6 7 9 6 7 22 7 :=
  (Route.split 6 7 4 5 2 4 3 4 11 11 7 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part243)))
private theorem part266 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part21) (Route.bc part21))
private theorem part267 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part120)))
private theorem part268 : Route 3 4 7 1 3 7 5 :=
  (Route.split 3 4 3 4 0 1 2 1 3 4 5 (Route.bc part245) part267)
private theorem part269 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part86)) part66)
private theorem part270 : Route 3 4 5 1 5 5 3 :=
  (Route.split 3 4 2 3 1 0 1 4 2 3 3 (Route.bc (Route.ab part25)) (Route.bc part143))
private theorem part271 : Route 3 5 7 2 7 6 4 :=
  (Route.split 3 5 3 4 1 1 2 5 3 3 4 (Route.bc part269) (Route.bc part270))
private theorem part272 : Route 3 7 9 3 10 9 5 :=
  (Route.split 3 7 4 5 1 2 3 7 5 4 5 (Route.bc part268) (Route.bc part271))
private theorem part273 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part152)))
private theorem part274 : Route 4 4 4 0 3 3 10 :=
  (Route.split 4 4 2 2 0 0 2 1 1 2 10 (Route.bc (Route.ab (Route.bc part273))) (Route.bc (Route.ab part273)))
private theorem part275 : Route 4 4 7 1 4 5 9 :=
  (Route.split 4 4 3 4 1 0 1 3 2 3 9 (Route.bc (Route.ab part33)) part274)
private theorem part276 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part2)
private theorem part277 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part276))))
private theorem part278 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part277) (Route.bc part277)))
private theorem part279 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part12 part8)
private theorem part280 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part16 part2)
private theorem part281 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part280) (Route.bc part280)))
private theorem part282 : Route 2 2 5 0 2 8 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 0 4 4 0 0 2 (Route.bc (Route.ab part281)) (Route.bc (Route.ab part281)))))
private theorem part283 : Route 2 4 5 1 11 1 1 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 8 1 0 1 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part282))))
private theorem part284 : Route 3 4 5 1 11 3 1 :=
  (Route.ab (Route.bc (Route.split 4 5 1 2 0 1 2 1 0 1 11 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part283)))))
private theorem part285 : Route 4 4 5 2 2 10 2 :=
  (Route.bc (Route.split 4 5 2 2 1 1 1 1 1 1 10 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part283))))
private theorem part286 : Route 4 5 7 3 5 3 9 :=
  (Route.split 4 5 3 4 1 2 3 2 1 2 9 (Route.bc (Route.ab part284)) (Route.bc part285))
private theorem part287 : Route 4 7 9 4 9 18 2 :=
  (Route.split 4 7 4 5 1 3 4 5 9 9 2 (Route.bc part275) (Route.bc part286))
private theorem part288 : Route 7 7 9 7 6 27 7 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 3 4 9 18 5 2 6 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part287)))))
private theorem part289 : Route 7 9 13 13 49 14 0 :=
  (Route.split 7 9 6 7 6 7 22 27 7 7 0 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part288)))
private theorem part290 : Route 7 13 18 27 96 0 0 :=
  (Route.split 7 13 9 9 14 13 47 49 0 0 0 (Route.bc part255) (Route.bc part289))
private theorem part291 : Route 13 14 18 54 0 69 0 :=
  (Route.bc (Route.split 13 18 7 7 27 27 0 0 0 0 69 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part290))))
private theorem part292 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part120)) (Route.bc part245))
private theorem part293 : Route 3 4 8 1 5 7 5 :=
  (Route.split 3 4 3 5 0 1 2 3 3 4 5 (Route.bc part245) part292)
private theorem part294 : Route 3 4 10 2 6 8 4 :=
  (Route.split 3 4 5 5 1 1 3 3 4 4 4 part292 part292)
private theorem part295 : Route 3 4 18 3 11 15 3 :=
  (Route.split 3 4 8 10 1 2 5 6 7 8 3 part293 part294)
private theorem part296 : Route 3 4 5 1 4 2 6 :=
  (Route.split 3 4 2 3 0 1 2 2 1 1 6 (Route.bc (Route.ab part41)) (Route.bc part20))
private theorem part297 : Route 3 4 9 2 5 5 5 :=
  (Route.split 3 4 4 5 1 1 1 4 3 2 5 part28 part296)
private theorem part298 : Route 3 4 18 4 10 10 3 :=
  (Route.split 3 4 9 9 2 2 5 5 5 5 3 part297 part297)
private theorem part299 : Route 4 6 18 7 25 7 6 :=
  (Route.bc (Route.split 4 18 3 3 3 4 15 10 3 3 7 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part298))))
private theorem part300 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part46)) (Route.bc part47))
private theorem part301 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part109)) (Route.bc part300))
private theorem part302 : Route 3 5 9 2 7 6 6 :=
  (Route.split 3 5 4 5 1 1 4 3 2 4 6 (Route.bc part113) part301)
private theorem part303 : Route 3 5 18 4 14 12 4 :=
  (Route.split 3 5 9 9 2 2 7 7 6 6 4 part302 part302)
private theorem part304 : Route 5 6 18 8 24 10 8 :=
  (Route.bc (Route.split 5 18 3 3 4 4 12 12 4 4 10 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part303))))
private theorem part305 : Route 6 9 18 15 17 17 14 :=
  (Route.bc (Route.split 6 18 4 5 7 8 7 10 6 8 17 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part304))))
private theorem part306 : Route 3 5 6 2 4 6 4 :=
  (Route.split 3 5 3 3 1 1 2 2 3 3 4 (Route.bc part269) (Route.bc part269))
private theorem part307 : Route 3 5 9 3 6 9 3 :=
  (Route.split 3 5 3 6 1 2 2 4 3 6 3 (Route.bc part269) part306)
private theorem part308 : Route 4 4 5 1 3 3 9 :=
  (Route.split 4 4 2 3 0 1 2 1 1 2 9 (Route.bc (Route.ab (Route.bc part273))) (Route.bc (Route.ab part33)))
private theorem part309 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part280) (Route.bc part281)))
private theorem part310 : Route 1 5 5 0 5 0 4 :=
  (Route.split 1 5 2 3 0 0 2 3 0 0 4 (Route.bc part281) (Route.bc part309))
private theorem part311 : Route 2 5 5 0 5 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 4 4 5 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part310)))))
private theorem part312 : Route 2 5 5 0 5 4 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 4 4 0 5 (Route.bc (Route.ab part310)) (Route.bc (Route.ab (Route.bc part310))))))
private theorem part313 : Route 4 5 5 0 5 4 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 4 8 4 5 (Route.bc (Route.ab part311)) (Route.bc (Route.ab part312)))))
private theorem part314 : Route 4 5 9 1 8 21 3 :=
  (Route.split 4 5 4 5 1 0 3 5 9 12 3 (Route.bc part308) (Route.bc part313))
private theorem part315 : Route 5 7 9 4 30 5 6 :=
  (Route.bc (Route.split 5 9 3 4 3 1 9 21 3 3 5 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part314))))
private theorem part316 : Route 2 3 6 0 6 2 3 :=
  (Route.split 2 3 3 3 0 0 3 3 1 1 3 part46 part46)
private theorem part317 : Route 3 4 6 0 4 6 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 2 3 3 6 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part316))))
private theorem part318 : Route 3 4 5 2 2 6 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 1 1 1 1 6 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part109))))
private theorem part319 : Route 3 5 6 3 3 3 5 :=
  (Route.split 3 5 2 4 1 2 1 2 1 2 5 (Route.bc (Route.ab part109)) (Route.bc part318))
private theorem part320 : Route 3 6 9 3 7 11 3 :=
  (Route.split 3 6 4 5 0 3 4 3 6 5 3 (Route.bc part317) (Route.bc part319))
private theorem part321 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part16) (Route.bc part16))
private theorem part322 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part321)) part21)
private theorem part323 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part322)) (Route.bc (Route.ab part35)))
private theorem part324 : Route 1 4 4 0 4 0 3 :=
  (Route.split 1 4 2 2 0 0 2 2 0 0 3 (Route.bc part18) (Route.bc part18))
private theorem part325 : Route 2 4 4 0 4 3 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 3 0 0 3 4 (Route.bc (Route.ab (Route.bc part324))) (Route.bc (Route.ab part324)))))
private theorem part326 : Route 4 4 4 0 3 4 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 3 6 3 4 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part325))))
private theorem part327 : Route 4 4 6 1 3 6 8 :=
  (Route.split 4 4 2 4 1 0 0 3 2 4 8 (Route.bc (Route.ab part323)) part326)
private theorem part328 : Route 2 2 6 1 2 3 1 :=
  (Route.split 2 2 3 3 1 0 1 1 1 2 1 part13 part8)
private theorem part329 : Route 2 2 6 0 3 3 2 :=
  (Route.split 2 2 3 3 0 0 1 2 2 1 2 part8 (Route.ab part8))
private theorem part330 : Route 2 4 6 1 6 2 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 3 3 1 2 2 (Route.bc (Route.ab part328)) (Route.bc part329)))
private theorem part331 : Route 1 3 4 0 7 2 0 :=
  (Route.split 1 3 2 2 0 0 4 3 1 1 0 (Route.bc part214) (Route.bc part22))
private theorem part332 : Route 3 3 4 0 4 7 1 :=
  (Route.bc (Route.split 3 4 1 2 0 0 2 2 0 1 7 (Route.bc (Route.ab part331)) (Route.bc (Route.ab part41))))
private theorem part333 : Route 3 4 6 1 6 2 6 :=
  (Route.split 3 4 3 3 1 0 2 4 1 1 6 (Route.bc part20) (Route.bc part332))
private theorem part334 : Route 4 5 6 2 4 5 9 :=
  (Route.bc (Route.split 4 6 2 3 1 1 2 2 3 6 5 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part333))))
private theorem part335 : Route 4 6 9 3 7 17 4 :=
  (Route.split 4 6 4 5 1 2 3 4 8 9 4 (Route.bc part327) (Route.bc part334))
private theorem part336 : Route 6 7 9 6 28 4 7 :=
  (Route.bc (Route.split 6 9 3 4 3 3 11 17 3 4 4 (Route.bc (Route.ab part320)) (Route.bc (Route.ab part335))))
private theorem part337 : Route 7 9 11 10 9 13 24 :=
  (Route.split 7 9 5 6 4 6 5 4 6 7 24 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part336)))
private theorem part338 : Route 7 9 18 17 15 20 17 :=
  (Route.split 7 9 7 11 7 10 6 9 7 13 17 (Route.bc part288) part337)
private theorem part339 : Route 9 13 18 32 37 0 31 :=
  (Route.bc (Route.split 9 18 6 7 15 17 17 20 14 17 0 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part338))))
private theorem part340 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part7 part8)
private theorem part341 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part7 part13)
private theorem part342 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part340) (Route.bc part341)))
private theorem part343 : Route 4 4 5 2 3 4 6 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 2 2 3 3 3 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part342)))))
private theorem part344 : Route 4 5 6 3 6 9 2 :=
  (Route.split 4 5 2 4 1 2 2 4 3 6 2 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part343)))
private theorem part345 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part346 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part345)
private theorem part347 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part346) (Route.bc (Route.ab part55))))
private theorem part348 : Route 2 3 4 0 3 5 1 :=
  (Route.split 2 3 1 3 0 0 0 3 2 3 1 (Route.bc (Route.ab part347)) (Route.bc part46))
private theorem part349 : Route 2 3 7 0 6 8 1 :=
  (Route.split 2 3 3 4 0 0 3 3 3 5 1 (Route.bc part46) part348)
private theorem part350 : Route 3 4 7 1 13 5 2 :=
  (Route.bc (Route.split 3 7 2 2 1 0 5 8 1 1 5 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part349))))
private theorem part351 : Route 4 5 7 2 8 12 3 :=
  (Route.bc (Route.split 4 7 2 3 1 1 3 5 1 2 12 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part350))))
private theorem part352 : Route 4 5 13 5 14 21 0 :=
  (Route.split 4 5 6 7 3 2 6 8 9 12 0 part344 part351)
private theorem part353 : Route 4 9 13 9 25 17 0 :=
  (Route.bc (Route.split 4 13 4 5 4 5 11 14 0 0 17 (Route.bc part188) (Route.bc part352)))
private theorem part354 : Route 2 5 13 2 32 6 0 :=
  (Route.split 2 5 6 7 1 1 14 18 3 3 0 part241 part251)
private theorem part355 : Route 4 5 13 4 30 12 0 :=
  (Route.ab (Route.bc (Route.split 5 13 2 2 2 2 6 6 0 0 30 (Route.bc (Route.ab part354)) (Route.bc (Route.ab part354)))))
private theorem part356 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part24) part46)
private theorem part357 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part340) (Route.bc part356)))
private theorem part358 : Route 4 5 5 2 4 3 9 :=
  (Route.bc (Route.split 4 5 2 3 1 1 2 2 3 6 3 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part296))))
private theorem part359 : Route 5 5 6 3 5 13 3 :=
  (Route.split 5 5 2 4 1 2 2 3 4 9 3 (Route.bc (Route.ab part357)) (Route.bc (Route.ab part358)))
private theorem part360 : Route 3 3 5 0 3 4 5 :=
  (Route.split 3 3 2 3 0 0 2 1 1 3 5 (Route.bc (Route.ab (Route.bc part119))) part47)
private theorem part361 : Route 3 5 5 1 5 3 7 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 3 2 5 3 (Route.bc (Route.ab part356)) (Route.bc part360)))
private theorem part362 : Route 4 5 5 2 4 4 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 2 2 4 4 4 (Route.bc (Route.ab part357)) (Route.bc (Route.ab part357)))))
private theorem part363 : Route 5 5 7 3 7 15 3 :=
  (Route.split 5 5 3 4 1 2 3 4 7 8 3 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part362)))
private theorem part364 : Route 5 5 13 6 12 28 0 :=
  (Route.split 5 5 6 7 3 3 5 7 13 15 0 part359 part363)
private theorem part365 : Route 5 9 13 10 24 24 0 :=
  (Route.bc (Route.split 5 13 4 5 4 6 12 12 0 0 24 (Route.bc (Route.ab part355)) (Route.bc part364)))
private theorem part366 : Route 9 9 13 19 15 41 0 :=
  (Route.ab (Route.bc (Route.split 9 13 4 5 9 10 17 24 0 0 15 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part365)))))
private theorem part367 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 3 1 2 1 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part340))))
private theorem part368 : Route 2 5 6 1 9 5 1 :=
  (Route.split 2 5 2 4 0 1 3 6 2 3 1 (Route.bc (Route.ab part340)) (Route.bc part367))
private theorem part369 : Route 2 6 9 2 15 2 4 :=
  (Route.split 2 6 4 5 1 1 6 9 1 1 4 (Route.bc part103) (Route.bc part368))
private theorem part370 : Route 4 6 9 4 13 4 8 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 2 2 2 2 4 4 13 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part369)))))
private theorem part371 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part110)))))
private theorem part372 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part371)) (Route.bc (Route.ab part111)))
private theorem part373 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part372)))
private theorem part374 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part233)) part48)
private theorem part375 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part67)) part66)
private theorem part376 : Route 3 5 6 3 4 6 2 :=
  (Route.split 3 5 3 3 2 1 1 3 3 3 2 (Route.bc part374) (Route.bc part375))
private theorem part377 : Route 3 6 9 3 14 3 6 :=
  (Route.split 3 6 4 5 0 3 10 4 1 2 6 (Route.bc part373) (Route.bc part376))
private theorem part378 : Route 5 6 9 5 12 5 10 :=
  (Route.ab (Route.bc (Route.split 6 9 2 3 2 3 2 3 4 6 12 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part377)))))
private theorem part379 : Route 6 9 9 9 9 8 18 :=
  (Route.bc (Route.split 6 9 4 5 4 5 4 5 8 10 8 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part378))))
private theorem part380 : Route 5 7 9 5 28 5 5 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 2 3 2 3 2 3 28 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part249)))))
private theorem part381 : Route 7 9 9 9 9 9 24 :=
  (Route.split 7 9 4 5 4 5 4 5 4 5 24 (Route.bc (Route.ab part253)) (Route.bc (Route.ab part380)))
private theorem part382 : Route 9 9 13 18 17 42 0 :=
  (Route.split 9 9 6 7 9 9 8 9 18 24 0 (Route.bc (Route.ab part379)) (Route.bc (Route.ab part381)))
private theorem part383 : Route 9 13 18 37 32 0 23 :=
  (Route.split 9 13 9 9 19 18 15 17 0 0 23 (Route.bc part366) (Route.bc part382))
private theorem part384 : Route 13 18 18 69 0 0 54 :=
  (Route.bc (Route.split 13 18 9 9 32 37 0 0 31 23 0 (Route.bc (Route.ab part339)) (Route.bc (Route.ab part383))))
private theorem part385 : Route 13 18 32 123 0 0 0 :=
  (Route.split 13 18 14 18 54 69 0 0 0 0 0 (Route.bc part291) part384)
theorem route_13_18_32 : Route 13 18 32 123 0 0 0 := part385

end RectangularH3.SplitRoute26
