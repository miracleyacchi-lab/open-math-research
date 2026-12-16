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
private theorem part5 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part3 part4)
private theorem part6 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part7 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part6)
private theorem part8 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part7) (Route.bc part1))
private theorem part9 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part2)))
private theorem part10 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part9 part4)
private theorem part11 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 3 1 2 1 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part5))))
private theorem part12 : Route 2 5 6 1 9 5 1 :=
  (Route.split 2 5 2 4 0 1 3 6 2 3 1 (Route.bc (Route.ab part5)) (Route.bc part11))
private theorem part13 : Route 4 5 6 2 8 10 2 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 5 5 1 1 8 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12)))))
private theorem part14 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part15 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14))))
private theorem part16 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part15))))
private theorem part17 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part14) (Route.bc part14)))
private theorem part18 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part14) (Route.bc part17))
private theorem part19 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part18)) (Route.bc (Route.ab (Route.bc part18))))))
private theorem part20 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part16)) part19)
private theorem part21 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part22 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part23 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part6 part22)
private theorem part24 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part22 (Route.ab part23))
private theorem part25 : Route 1 2 3 1 2 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 1 0 0 1 (Route.bc part14) (Route.bc part24)))
private theorem part26 : Route 1 3 3 1 3 0 1 :=
  (Route.split 1 3 1 2 0 1 1 2 0 0 1 (Route.bc part14) (Route.bc part25))
private theorem part27 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part22)
private theorem part28 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part27)
private theorem part29 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part28) (Route.bc (Route.ab part14))))
private theorem part30 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part14)) (Route.bc part29))
private theorem part31 : Route 2 3 3 1 3 1 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 1 1 1 3 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part30)))))
private theorem part32 : Route 2 3 5 1 6 1 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 1 2 (Route.bc part21) part31)
private theorem part33 : Route 3 4 5 1 3 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 1 2 2 6 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part32))))
private theorem part34 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part9))
private theorem part35 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part16)) (Route.bc part34))
private theorem part36 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part37 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part36)) (Route.bc part21))
private theorem part38 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part37)))
private theorem part39 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part35)) (Route.bc part38))
private theorem part40 : Route 4 5 6 2 10 9 2 :=
  (Route.split 4 5 3 3 1 1 6 4 4 5 2 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part39)))
private theorem part41 : Route 4 5 12 4 18 19 0 :=
  (Route.split 4 5 6 6 2 2 8 10 10 9 0 part13 part40)
private theorem part42 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part4) part19)
private theorem part43 : Route 2 5 5 1 5 3 3 :=
  (Route.split 2 5 2 3 1 0 1 4 1 2 3 (Route.bc part10) (Route.bc part42))
private theorem part44 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part8)
private theorem part45 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part44))))
private theorem part46 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part45) part37)
private theorem part47 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part5) (Route.bc part46)))
private theorem part48 : Route 4 5 5 2 4 5 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 2 3 4 3 4 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part43)))))
private theorem part49 : Route 5 5 6 3 8 10 3 :=
  (Route.split 5 5 2 4 1 2 3 5 3 7 3 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part48)))
private theorem part50 : Route 5 5 12 6 16 20 0 :=
  (Route.split 5 5 6 6 3 3 8 8 10 10 0 part49 part49)
private theorem part51 : Route 5 9 12 10 39 12 0 :=
  (Route.bc (Route.split 5 12 4 5 4 6 19 20 0 0 12 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part50))))
private theorem part52 : Route 5 10 12 12 40 10 0 :=
  (Route.bc (Route.split 5 12 5 5 6 6 20 20 0 0 10 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part50))))
private theorem part53 : Route 5 12 19 22 79 0 0 :=
  (Route.split 5 12 9 10 10 12 39 40 0 0 0 (Route.bc part51) (Route.bc part52))
private theorem part54 : Route 10 12 19 44 57 0 0 :=
  (Route.ab (Route.bc (Route.split 12 19 5 5 22 22 0 0 0 0 57 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part53)))))
private theorem part55 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 1 0 1 1 1 2 1 (Route.bc part34) (Route.bc part4))
private theorem part56 : Route 2 3 9 1 6 7 1 :=
  (Route.split 2 3 4 5 1 0 2 4 3 4 1 part55 part42)
private theorem part57 : Route 3 4 9 2 14 5 2 :=
  (Route.bc (Route.split 3 9 2 2 1 1 7 7 1 1 5 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part56))))
private theorem part58 : Route 3 6 9 3 21 4 3 :=
  (Route.bc (Route.split 3 9 2 4 1 2 7 14 1 2 4 (Route.bc (Route.ab part56)) (Route.bc part57)))
private theorem part59 : Route 6 6 9 6 8 18 6 :=
  (Route.bc (Route.split 6 9 3 3 3 3 4 4 3 3 18 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58))))
private theorem part60 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part37)))
private theorem part61 : Route 2 2 3 2 0 1 0 :=
  (Route.bc (Route.split 2 3 1 1 1 1 0 0 0 0 1 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part44))))
private theorem part62 : Route 2 3 4 2 3 0 1 :=
  (Route.split 2 3 2 2 0 2 3 0 0 0 1 (Route.bc part21) (Route.bc part61))
private theorem part63 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part4) (Route.bc (Route.ab part16)))
private theorem part64 : Route 3 4 4 2 2 3 3 :=
  (Route.split 3 4 2 2 2 0 0 2 1 2 3 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part63)))
private theorem part65 : Route 3 4 7 2 5 6 3 :=
  (Route.split 3 4 3 4 0 2 3 2 3 3 3 (Route.bc part60) part64)
private theorem part66 : Route 4 6 7 4 12 3 6 :=
  (Route.bc (Route.split 4 7 3 3 2 2 6 6 3 3 3 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part65))))
private theorem part67 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part9 part3)
private theorem part68 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part4 part67)
private theorem part69 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part36)) (Route.bc part45))
private theorem part70 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part36))))
private theorem part71 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part70) (Route.bc part21))
private theorem part72 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 3 4 1 0 0 3 2 2 2 part69 part71)
private theorem part73 : Route 2 5 7 2 5 3 3 :=
  (Route.bc (Route.split 2 7 2 3 1 1 2 3 1 2 3 (Route.bc part68) (Route.bc part72)))
private theorem part74 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part75 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part74 part4)
private theorem part76 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 1 1 2 3 (Route.bc part10) (Route.bc part75)))
private theorem part77 : Route 2 5 7 1 6 5 3 :=
  (Route.split 2 5 3 4 0 1 4 2 2 3 3 (Route.bc part42) (Route.bc part76))
private theorem part78 : Route 4 5 7 3 4 8 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 2 1 3 5 3 3 4 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part77)))))
private theorem part79 : Route 5 6 7 5 11 2 9 :=
  (Route.bc (Route.split 5 7 2 4 2 3 3 8 3 6 2 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part78))))
private theorem part80 : Route 6 7 9 9 5 15 7 :=
  (Route.split 6 7 4 5 4 5 3 2 6 9 7 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part79)))
private theorem part81 : Route 6 9 13 15 13 13 9 :=
  (Route.split 6 9 6 7 6 9 8 5 6 7 9 (Route.bc part59) (Route.bc part80))
private theorem part82 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part17)) (Route.bc part34))
private theorem part83 : Route 2 3 6 1 6 3 1 :=
  (Route.split 2 3 3 3 0 1 3 3 2 1 1 part19 part82)
private theorem part84 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part44)) (Route.bc part21))
private theorem part85 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part37) (Route.bc part84))
private theorem part86 : Route 3 4 6 2 8 5 1 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 5 1 0 5 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part85))))
private theorem part87 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part19))))
private theorem part88 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part84)) part87)
private theorem part89 : Route 3 3 5 0 3 7 3 :=
  (Route.split 3 3 2 3 0 0 1 2 3 4 3 (Route.bc (Route.ab part37)) (Route.bc part87))
private theorem part90 : Route 3 5 6 1 12 6 2 :=
  (Route.split 3 5 3 3 1 0 5 7 3 3 2 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part89)))
private theorem part91 : Route 3 6 9 3 20 3 4 :=
  (Route.split 3 6 4 5 2 1 8 12 1 2 4 (Route.bc part86) (Route.bc part90))
private theorem part92 : Route 6 6 9 6 6 17 8 :=
  (Route.bc (Route.split 6 9 3 3 3 3 3 3 4 4 17 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part91))))
private theorem part93 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part45) (Route.bc part21))
private theorem part94 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part37 part93)
private theorem part95 : Route 3 4 7 2 4 5 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 2 2 2 2 5 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94))))
private theorem part96 : Route 3 3 5 0 4 6 3 :=
  (Route.split 3 3 2 3 0 0 2 2 2 4 3 (Route.bc (Route.ab part19)) (Route.bc part87))
private theorem part97 : Route 3 3 4 0 4 4 3 :=
  (Route.split 3 3 2 2 0 0 2 2 2 2 3 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19)))
private theorem part98 : Route 3 4 5 1 5 5 3 :=
  (Route.split 3 4 2 3 1 0 1 4 2 3 3 (Route.bc (Route.ab part93)) (Route.bc part97))
private theorem part99 : Route 3 5 7 1 9 6 5 :=
  (Route.split 3 5 3 4 0 1 4 5 3 3 5 (Route.bc part96) (Route.bc part98))
private theorem part100 : Route 3 7 9 3 13 9 4 :=
  (Route.split 3 7 4 5 2 1 4 9 4 5 4 (Route.bc part95) (Route.bc part99))
private theorem part101 : Route 3 5 7 2 7 6 4 :=
  (Route.split 3 5 3 4 1 1 2 5 3 3 4 (Route.bc part88) (Route.bc part98))
private theorem part102 : Route 3 7 9 4 12 7 4 :=
  (Route.split 3 7 4 5 2 2 5 7 3 4 4 (Route.bc part65) (Route.bc part101))
private theorem part103 : Route 6 7 9 7 9 16 8 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 3 4 9 7 4 4 9 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part102)))))
private theorem part104 : Route 6 9 13 13 15 16 10 :=
  (Route.split 6 9 6 7 6 7 6 9 8 8 10 (Route.bc part92) (Route.bc part103))
private theorem part105 : Route 9 12 13 28 29 0 19 :=
  (Route.bc (Route.split 9 13 6 6 15 13 13 16 9 10 0 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part104))))
private theorem part106 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part16)) part82)
private theorem part107 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part14)) (Route.bc part15))
private theorem part108 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part107)) (Route.bc (Route.ab (Route.bc part107))))))
private theorem part109 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part4)) part108)
private theorem part110 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 3 1 1 1 7 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part106))))
private theorem part111 : Route 3 5 6 2 5 3 6 :=
  (Route.split 3 5 2 4 1 1 1 4 1 2 6 (Route.bc (Route.ab part106)) (Route.bc part110))
private theorem part112 : Route 3 5 6 1 6 6 5 :=
  (Route.split 3 5 3 3 1 0 2 4 3 3 5 (Route.bc part88) (Route.bc part96))
private theorem part113 : Route 5 6 6 3 9 4 11 :=
  (Route.bc (Route.split 5 6 3 3 2 1 3 6 6 5 4 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part112))))
private theorem part114 : Route 6 6 10 6 8 22 6 :=
  (Route.split 6 6 5 5 3 3 4 4 11 11 6 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part113)))
private theorem part115 : Route 3 3 4 2 2 2 2 :=
  (Route.split 3 3 2 2 1 1 1 1 1 1 2 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part82)))
private theorem part116 : Route 3 3 7 2 4 5 2 :=
  (Route.split 3 3 3 4 0 2 2 2 3 2 2 part87 part115)
private theorem part117 : Route 3 5 7 3 6 4 4 :=
  (Route.bc (Route.split 3 7 2 3 1 2 2 4 2 2 4 (Route.bc (Route.ab part94)) (Route.bc part116)))
private theorem part118 : Route 5 6 7 5 10 4 8 :=
  (Route.bc (Route.split 5 7 3 3 2 3 6 4 4 4 4 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part117))))
private theorem part119 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part21) part84)
private theorem part120 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part119))))
private theorem part121 : Route 3 5 7 1 5 7 6 :=
  (Route.split 3 5 3 4 0 1 3 2 3 4 6 (Route.bc part89) (Route.bc part120))
private theorem part122 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part37))))
private theorem part123 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part17) (Route.bc part17))
private theorem part124 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part93))))
private theorem part125 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part122 part124)
private theorem part126 : Route 3 5 7 2 4 5 6 :=
  (Route.bc (Route.split 3 7 2 3 1 1 2 2 2 4 5 (Route.bc (Route.ab part94)) (Route.bc part125)))
private theorem part127 : Route 5 6 7 3 12 3 12 :=
  (Route.bc (Route.split 5 7 3 3 1 2 7 5 6 6 3 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part126))))
private theorem part128 : Route 6 7 10 8 7 20 7 :=
  (Route.split 6 7 5 5 5 3 4 3 8 12 7 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part127)))
private theorem part129 : Route 6 10 13 14 15 13 14 :=
  (Route.split 6 10 6 7 6 8 8 7 6 7 14 (Route.bc part114) (Route.bc part128))
private theorem part130 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part37 part84)
private theorem part131 : Route 3 3 3 1 1 3 3 :=
  (Route.split 3 3 1 2 0 1 1 0 1 2 3 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part84)))
private theorem part132 : Route 3 3 6 1 3 6 3 :=
  (Route.split 3 3 3 3 0 1 2 1 3 3 3 part87 part131)
private theorem part133 : Route 3 5 6 2 4 5 5 :=
  (Route.bc (Route.split 3 6 2 3 1 1 1 3 2 3 5 (Route.bc (Route.ab part130)) (Route.bc part132)))
private theorem part134 : Route 3 6 10 3 10 10 4 :=
  (Route.split 3 6 5 5 2 1 4 6 5 5 4 (Route.bc part133) (Route.bc part112))
private theorem part135 : Route 3 3 3 1 2 2 3 :=
  (Route.split 3 3 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part82)))
private theorem part136 : Route 3 3 5 1 3 6 2 :=
  (Route.split 3 3 2 3 0 1 1 2 3 3 2 (Route.bc (Route.ab part37)) (Route.bc part135))
private theorem part137 : Route 3 5 7 2 5 6 5 :=
  (Route.split 3 5 3 4 1 1 3 2 2 4 5 (Route.bc part136) (Route.bc part120))
private theorem part138 : Route 3 7 10 4 12 9 4 :=
  (Route.split 3 7 5 5 2 2 7 5 4 5 4 (Route.bc part101) (Route.bc part137))
private theorem part139 : Route 3 10 13 7 22 8 6 :=
  (Route.split 3 10 6 7 3 4 10 12 4 4 6 (Route.bc part134) (Route.bc part138))
private theorem part140 : Route 3 5 13 3 13 12 3 :=
  (Route.split 3 5 6 7 1 2 6 7 6 6 3 part112 part101)
private theorem part141 : Route 3 5 6 2 2 6 5 :=
  (Route.split 3 5 2 4 1 1 0 2 2 4 5 (Route.bc (Route.ab part119)) (Route.bc part120))
private theorem part142 : Route 3 5 13 5 8 10 2 :=
  (Route.split 3 5 6 7 2 3 2 6 6 4 2 part141 part117)
private theorem part143 : Route 3 10 13 8 21 7 5 :=
  (Route.bc (Route.split 3 13 5 5 3 5 13 8 3 2 7 (Route.bc part140) (Route.bc part142)))
private theorem part144 : Route 6 10 13 15 14 15 11 :=
  (Route.ab (Route.bc (Route.split 10 13 3 3 7 8 8 7 6 5 14 (Route.bc (Route.ab part139)) (Route.bc (Route.ab part143)))))
private theorem part145 : Route 10 12 13 29 28 0 25 :=
  (Route.bc (Route.split 10 13 6 6 14 15 13 15 14 11 0 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part144))))
private theorem part146 : Route 12 13 19 57 0 44 0 :=
  (Route.split 12 13 9 10 28 29 0 0 19 25 0 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part145)))
private theorem part147 : Route 12 19 23 101 0 0 0 :=
  (Route.split 12 19 10 13 44 57 0 0 0 0 0 (Route.bc (Route.ab part54)) (Route.bc part146))
theorem route_12_19_23 : Route 12 19 23 101 0 0 0 := part147
private theorem part148 : Route 2 3 9 1 12 3 1 :=
  (Route.split 2 3 4 5 1 0 5 7 1 2 1 part35 part20)
private theorem part149 : Route 3 4 9 2 6 11 2 :=
  (Route.bc (Route.split 3 9 2 2 1 1 3 3 1 1 11 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part148))))
private theorem part150 : Route 3 6 9 3 9 10 3 :=
  (Route.bc (Route.split 3 9 2 4 1 2 3 6 1 2 10 (Route.bc (Route.ab part148)) (Route.bc part149)))
private theorem part151 : Route 6 6 9 6 6 20 6 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 3 10 10 3 3 6 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part150)))))
private theorem part152 : Route 3 5 6 2 4 6 4 :=
  (Route.split 3 5 3 3 1 1 2 2 3 3 4 (Route.bc part88) (Route.bc part88))
private theorem part153 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part37 part69)
private theorem part154 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part108)))
private theorem part155 : Route 3 3 6 0 2 4 6 :=
  (Route.split 3 3 3 3 0 0 1 1 2 2 6 part154 part154)
private theorem part156 : Route 3 5 6 1 5 3 8 :=
  (Route.bc (Route.split 3 6 2 3 1 0 3 2 2 6 3 (Route.bc (Route.ab part153)) (Route.bc part155)))
private theorem part157 : Route 5 6 6 3 9 3 12 :=
  (Route.bc (Route.split 5 6 3 3 2 1 6 3 4 8 3 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part156))))
private theorem part158 : Route 6 6 10 6 7 23 6 :=
  (Route.split 6 6 5 5 3 3 4 3 11 12 6 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part157)))
private theorem part159 : Route 6 6 19 12 13 43 0 :=
  (Route.split 6 6 9 10 6 6 6 7 20 23 0 part151 part158)
private theorem part160 : Route 6 12 19 24 26 31 0 :=
  (Route.bc (Route.split 6 19 6 6 12 12 13 13 0 0 31 (Route.bc part159) (Route.bc part159)))
private theorem part161 : Route 3 3 9 1 5 12 2 :=
  (Route.split 3 3 4 5 0 1 2 3 6 6 2 part38 part136)
private theorem part162 : Route 3 7 9 3 11 10 4 :=
  (Route.bc (Route.split 3 9 3 4 1 2 5 6 2 2 10 (Route.bc part161) (Route.bc part149)))
private theorem part163 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part21) (Route.bc part21))
private theorem part164 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part35)))
private theorem part165 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 1 0 1 2 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part29)))))
private theorem part166 : Route 2 3 5 1 6 2 1 :=
  (Route.split 2 3 2 3 0 1 3 3 1 1 1 (Route.bc (Route.ab part165)) part82)
private theorem part167 : Route 3 4 5 2 2 5 3 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 0 1 2 5 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part119))))
private theorem part168 : Route 3 4 9 3 3 10 2 :=
  (Route.split 3 4 4 5 1 2 1 2 5 5 2 (Route.bc part164) part167)
private theorem part169 : Route 3 8 9 5 9 8 4 :=
  (Route.bc (Route.split 3 9 4 4 3 2 3 6 2 2 8 (Route.bc part168) (Route.bc part149)))
private theorem part170 : Route 3 9 15 8 20 8 5 :=
  (Route.split 3 9 7 8 3 5 11 9 4 4 5 (Route.bc part162) (Route.bc part169))
private theorem part171 : Route 3 3 4 2 1 3 2 :=
  (Route.split 3 3 2 2 1 1 0 1 2 1 2 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part82)))
private theorem part172 : Route 3 4 5 2 5 5 1 :=
  (Route.split 3 4 2 3 0 2 2 3 3 2 1 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part171)))
private theorem part173 : Route 3 5 8 3 7 5 4 :=
  (Route.split 3 5 4 4 1 2 2 5 4 1 4 (Route.bc part120) (Route.bc part172))
private theorem part174 : Route 3 5 15 4 12 12 3 :=
  (Route.split 3 5 7 8 1 3 5 7 7 5 3 part121 part173)
private theorem part175 : Route 3 10 15 8 24 8 6 :=
  (Route.bc (Route.split 3 15 5 5 4 4 12 12 3 3 8 (Route.bc part174) (Route.bc part174)))
private theorem part176 : Route 3 15 19 16 44 11 0 :=
  (Route.split 3 15 9 10 8 8 20 24 5 6 0 (Route.bc part170) (Route.bc part175))
private theorem part177 : Route 3 3 9 0 6 12 3 :=
  (Route.split 3 3 4 5 0 0 3 3 5 7 3 part60 part89)
private theorem part178 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18)))))
private theorem part179 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part178)) (Route.bc (Route.ab part37)))
private theorem part180 : Route 2 3 3 3 0 0 0 :=
  (Route.split 2 3 1 2 1 2 0 0 0 0 0 (Route.bc (Route.ab part44)) (Route.bc part61))
private theorem part181 : Route 3 3 4 3 1 3 0 :=
  (Route.split 3 3 2 2 0 3 1 0 3 0 0 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part180)))
private theorem part182 : Route 3 3 6 3 2 6 0 :=
  (Route.split 3 3 2 4 0 3 1 1 3 3 0 (Route.bc (Route.ab part37)) part181)
private theorem part183 : Route 3 3 10 3 3 13 0 :=
  (Route.split 3 3 4 6 0 3 1 2 7 6 0 part179 part182)
private theorem part184 : Route 3 3 19 3 9 25 0 :=
  (Route.split 3 3 9 10 0 3 6 3 12 13 0 part177 part183)
private theorem part185 : Route 2 3 10 1 14 3 1 :=
  (Route.split 2 3 5 5 1 0 7 7 1 2 1 part106 part20)
private theorem part186 : Route 2 3 19 2 26 6 0 :=
  (Route.split 2 3 9 10 1 1 12 14 3 3 0 part148 part185)
private theorem part187 : Route 3 4 19 4 12 24 0 :=
  (Route.bc (Route.split 3 19 2 2 2 2 6 6 0 0 24 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part186))))
private theorem part188 : Route 3 7 19 7 21 21 0 :=
  (Route.bc (Route.split 3 19 3 4 3 4 9 12 0 0 21 (Route.bc part184) (Route.bc part187)))
private theorem part189 : Route 3 8 19 8 24 20 0 :=
  (Route.bc (Route.split 3 19 4 4 4 4 12 12 0 0 20 (Route.bc part187) (Route.bc part187)))
private theorem part190 : Route 3 15 19 15 45 13 0 :=
  (Route.bc (Route.split 3 19 7 8 7 8 21 24 0 0 13 (Route.bc part188) (Route.bc part189)))
private theorem part191 : Route 6 15 19 31 29 24 0 :=
  (Route.ab (Route.bc (Route.split 15 19 3 3 16 15 11 13 0 0 29 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part190)))))
private theorem part192 : Route 6 19 27 55 55 0 0 :=
  (Route.split 6 19 12 15 24 31 26 29 0 0 0 (Route.bc part160) (Route.bc part191))
private theorem part193 : Route 12 19 27 110 0 0 0 :=
  (Route.ab (Route.bc (Route.split 19 27 6 6 55 55 0 0 0 0 0 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part192)))))
theorem route_12_19_27 : Route 12 19 27 110 0 0 0 := part193
private theorem part194 : Route 4 5 5 2 4 6 6 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 3 3 3 3 4 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))))
private theorem part195 : Route 5 5 6 3 9 9 3 :=
  (Route.split 5 5 2 4 1 2 3 6 3 6 3 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part194)))
private theorem part196 : Route 5 5 12 6 18 18 0 :=
  (Route.split 5 5 6 6 3 3 9 9 9 9 0 part195 part195)
private theorem part197 : Route 3 5 5 0 5 5 7 :=
  (Route.split 3 5 2 3 0 0 2 3 2 3 7 (Route.bc (Route.ab part20)) (Route.bc part89))
private theorem part198 : Route 5 5 6 0 10 14 5 :=
  (Route.split 5 5 3 3 0 0 5 5 7 7 5 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part197)))
private theorem part199 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part14)) (Route.bc part44))
private theorem part200 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part15) part199)
private theorem part201 : Route 2 3 5 2 7 0 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 1 0 0 0 0 7 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part200)))))
private theorem part202 : Route 3 3 5 3 0 6 0 :=
  (Route.bc (Route.split 3 5 1 2 1 2 0 0 0 0 6 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part201))))
private theorem part203 : Route 3 5 5 5 0 0 4 :=
  (Route.split 3 5 2 3 2 3 0 0 0 0 4 (Route.bc (Route.ab part201)) (Route.bc part202))
private theorem part204 : Route 5 5 6 5 7 9 0 :=
  (Route.split 5 5 3 3 0 5 7 0 5 4 0 (Route.bc (Route.ab (Route.bc part197))) (Route.bc (Route.ab part203)))
private theorem part205 : Route 5 5 12 5 19 21 0 :=
  (Route.split 5 5 6 6 0 5 10 9 14 7 0 part198 (Route.ab part204))
private theorem part206 : Route 5 10 12 11 39 13 0 :=
  (Route.bc (Route.split 5 12 5 5 6 5 18 21 0 0 13 (Route.bc part196) (Route.bc (Route.ab part205))))
private theorem part207 : Route 5 5 12 6 17 19 0 :=
  (Route.split 5 5 6 6 3 3 8 9 10 9 0 part49 part195)
private theorem part208 : Route 5 10 12 12 38 11 0 :=
  (Route.bc (Route.split 5 12 5 5 6 6 19 19 0 0 11 (Route.bc (Route.ab part207)) (Route.bc (Route.ab part207))))
private theorem part209 : Route 10 10 12 23 24 27 0 :=
  (Route.bc (Route.split 10 12 5 5 11 12 13 11 0 0 27 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part208))))
private theorem part210 : Route 5 6 10 6 18 6 6 :=
  (Route.split 5 6 5 5 3 3 9 9 3 3 6 (Route.bc part195) (Route.bc part195))
private theorem part211 : Route 6 10 10 12 12 12 12 :=
  (Route.split 6 10 5 5 6 6 6 6 6 6 12 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part210)))
private theorem part212 : Route 3 5 10 3 9 9 3 :=
  (Route.split 3 5 4 6 1 2 5 4 3 6 3 (Route.bc part98) part152)
private theorem part213 : Route 3 10 10 6 18 6 6 :=
  (Route.split 3 10 5 5 3 3 9 9 3 3 6 (Route.bc part212) (Route.bc part212))
private theorem part214 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 4 2 2 2 3 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part46))))
private theorem part215 : Route 3 4 10 2 8 9 3 :=
  (Route.split 3 4 5 5 1 1 6 2 3 6 3 part214 part120)
private theorem part216 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part82)) part87)
private theorem part217 : Route 3 3 10 2 5 9 2 :=
  (Route.split 3 3 5 5 1 1 2 3 5 4 2 part88 part216)
private theorem part218 : Route 3 6 10 4 10 7 4 :=
  (Route.bc (Route.split 3 10 3 3 2 2 5 5 2 2 7 (Route.bc part217) (Route.bc part217)))
private theorem part219 : Route 3 10 10 6 18 5 7 :=
  (Route.bc (Route.split 3 10 4 6 2 4 8 10 3 4 5 (Route.bc part215) (Route.bc part218)))
private theorem part220 : Route 6 10 10 12 12 11 13 :=
  (Route.ab (Route.bc (Route.split 10 10 3 3 6 6 6 5 6 7 12 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part219)))))
private theorem part221 : Route 10 10 12 24 23 25 0 :=
  (Route.split 10 10 6 6 12 12 12 11 12 13 0 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part220)))
private theorem part222 : Route 10 12 20 47 52 0 0 :=
  (Route.split 10 12 10 10 23 24 27 25 0 0 0 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part221)))
private theorem part223 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part224 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part223)
private theorem part225 : Route 1 2 3 0 0 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 1 1 0 (Route.bc part224) (Route.bc part224)))
private theorem part226 : Route 1 3 4 0 3 3 0 :=
  (Route.split 1 3 2 2 0 0 0 3 2 1 0 (Route.bc part225) (Route.bc part36))
private theorem part227 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part55)))))
private theorem part228 : Route 3 4 5 2 9 2 1 :=
  (Route.split 3 4 2 3 1 1 3 6 1 1 1 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part227)))
private theorem part229 : Route 3 5 6 2 13 3 2 :=
  (Route.split 3 5 2 4 0 2 4 9 2 1 2 (Route.bc (Route.ab part42)) (Route.bc part228))
private theorem part230 : Route 3 5 6 2 8 6 2 :=
  (Route.split 3 5 3 3 1 1 4 4 3 3 2 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part216)))
private theorem part231 : Route 3 5 12 4 21 9 0 :=
  (Route.split 3 5 6 6 2 2 13 8 3 6 0 part229 part230)
private theorem part232 : Route 3 5 6 2 10 6 1 :=
  (Route.split 3 5 3 3 1 1 5 5 3 3 1 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part88)))
private theorem part233 : Route 3 5 12 3 22 12 0 :=
  (Route.split 3 5 6 6 2 1 10 12 6 6 0 part232 part90)
private theorem part234 : Route 5 6 12 7 21 18 0 :=
  (Route.bc (Route.split 5 12 3 3 4 3 9 12 0 0 18 (Route.bc (Route.ab part231)) (Route.bc (Route.ab part233))))
private theorem part235 : Route 6 10 12 14 36 14 0 :=
  (Route.bc (Route.split 6 12 5 5 7 7 18 18 0 0 14 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part234))))
private theorem part236 : Route 10 11 12 25 27 25 0 :=
  (Route.bc (Route.split 10 12 5 6 11 14 13 14 0 0 25 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part235))))
private theorem part237 : Route 3 3 5 1 4 5 2 :=
  (Route.split 3 3 2 3 0 1 2 2 2 3 2 (Route.bc (Route.ab part19)) (Route.bc part135))
private theorem part238 : Route 3 5 6 2 6 5 4 :=
  (Route.split 3 5 3 3 1 1 4 2 2 3 4 (Route.bc part237) (Route.bc part88))
private theorem part239 : Route 5 6 6 4 10 4 8 :=
  (Route.bc (Route.split 5 6 3 3 2 2 5 5 4 4 4 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part238))))
private theorem part240 : Route 5 6 11 7 19 7 5 :=
  (Route.split 5 6 5 6 3 4 9 10 3 4 5 (Route.bc part195) part239)
private theorem part241 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part22) part22)
private theorem part242 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part241)
private theorem part243 : Route 1 3 3 0 3 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 0 1 2 1 1 1 (Route.bc part242) (Route.bc part29)))
private theorem part244 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part29)) (Route.bc part34)))
private theorem part245 : Route 3 3 3 1 2 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 1 1 2 2 2 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part244))))
private theorem part246 : Route 3 3 5 1 3 7 2 :=
  (Route.split 3 3 2 3 0 1 1 2 3 4 2 (Route.bc (Route.ab part37)) (Route.bc part245))
private theorem part247 : Route 3 5 6 2 11 5 2 :=
  (Route.split 3 5 3 3 1 1 4 7 3 2 2 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part246)))
private theorem part248 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part22)) part1)
private theorem part249 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part248) (Route.bc part14)))
private theorem part250 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part14) (Route.bc part249))
private theorem part251 : Route 2 3 3 0 4 1 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 2 1 4 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part30)))))
private theorem part252 : Route 3 3 5 1 2 6 3 :=
  (Route.split 3 3 2 3 0 1 1 1 3 3 3 (Route.bc (Route.ab part251)) part131)
private theorem part253 : Route 3 5 6 2 11 6 1 :=
  (Route.split 3 5 3 3 1 1 6 5 3 3 1 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part88)))
private theorem part254 : Route 5 6 6 4 11 3 9 :=
  (Route.split 5 6 3 3 2 2 5 6 2 1 9 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part253)))
private theorem part255 : Route 5 6 11 7 19 6 6 :=
  (Route.split 5 6 5 6 3 4 8 11 3 3 6 (Route.bc part49) part254)
private theorem part256 : Route 6 10 11 14 13 12 11 :=
  (Route.bc (Route.split 6 11 5 5 7 7 7 6 5 6 12 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part255))))
private theorem part257 : Route 5 6 6 2 12 4 11 :=
  (Route.split 5 6 3 3 1 1 6 6 2 2 11 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part90)))
private theorem part258 : Route 2 6 6 2 12 2 2 :=
  (Route.split 2 6 3 3 1 1 6 6 1 1 2 (Route.bc part83) (Route.bc part83))
private theorem part259 : Route 3 6 6 3 11 2 4 :=
  (Route.split 3 6 2 4 1 2 3 8 1 1 4 (Route.bc (Route.ab part83)) (Route.bc part86))
private theorem part260 : Route 5 6 6 5 9 4 6 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 2 3 2 2 2 4 9 (Route.bc (Route.ab part258)) (Route.bc (Route.ab part259)))))
private theorem part261 : Route 6 6 10 7 8 17 7 :=
  (Route.split 6 6 5 5 2 5 4 4 11 6 7 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part260)))
private theorem part262 : Route 6 10 11 13 14 13 11 :=
  (Route.split 6 10 5 6 6 7 6 8 6 7 11 (Route.bc (Route.ab part210)) (Route.bc part261))
private theorem part263 : Route 10 11 12 27 25 22 0 :=
  (Route.split 10 11 6 6 14 13 12 13 11 11 0 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part262)))
private theorem part264 : Route 11 12 20 52 47 0 0 :=
  (Route.split 11 12 10 10 25 27 25 22 0 0 0 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part263)))
private theorem part265 : Route 12 20 21 99 0 0 0 :=
  (Route.split 12 20 10 11 47 52 0 0 0 0 0 (Route.bc (Route.ab part222)) (Route.bc (Route.ab part264)))
theorem route_12_20_21 : Route 12 20 21 99 0 0 0 := part265
private theorem part266 : Route 3 5 9 3 6 9 3 :=
  (Route.split 3 5 3 6 1 2 2 4 3 6 3 (Route.bc part88) part152)
private theorem part267 : Route 3 3 6 0 4 6 4 :=
  (Route.split 3 3 3 3 0 0 2 2 3 3 4 part87 part87)
private theorem part268 : Route 3 3 6 3 3 3 1 :=
  (Route.split 3 3 2 4 1 2 1 2 1 2 1 (Route.bc (Route.ab part82)) part115)
private theorem part269 : Route 3 6 6 3 7 3 5 :=
  (Route.bc (Route.split 3 6 3 3 3 0 3 4 1 4 3 (Route.bc part268) (Route.bc part267)))
private theorem part270 : Route 3 6 9 3 11 9 3 :=
  (Route.split 3 6 3 6 0 3 4 7 4 5 3 (Route.bc part267) (Route.bc part269))
private theorem part271 : Route 3 9 11 6 17 6 6 :=
  (Route.split 3 9 5 6 3 3 6 11 3 3 6 (Route.bc part266) (Route.bc part270))
private theorem part272 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part21) part37)
private theorem part273 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part272)) (Route.bc part88)))
private theorem part274 : Route 3 5 11 3 7 12 3 :=
  (Route.split 3 5 5 6 1 2 3 4 6 6 3 (Route.bc part273) part152)
private theorem part275 : Route 3 5 6 0 6 6 7 :=
  (Route.split 3 5 3 3 0 0 3 3 3 3 7 (Route.bc part89) (Route.bc part89))
private theorem part276 : Route 3 6 11 3 13 12 3 :=
  (Route.split 3 6 5 6 0 3 6 7 7 5 3 (Route.bc part275) (Route.bc part269))
private theorem part277 : Route 3 11 11 6 20 6 9 :=
  (Route.split 3 11 5 6 3 3 7 13 3 3 9 (Route.bc part274) (Route.bc part276))
private theorem part278 : Route 3 11 20 12 37 15 0 :=
  (Route.split 3 11 9 11 6 6 17 20 6 9 0 (Route.bc part271) (Route.bc part277))
private theorem part279 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 2 3 0 1 2 3 1 0 2 (Route.bc part165) part84)
private theorem part280 : Route 3 5 5 2 5 4 4 :=
  (Route.split 3 5 2 3 1 1 1 4 2 2 4 (Route.bc (Route.ab part279)) (Route.bc part237))
private theorem part281 : Route 3 5 10 3 8 10 3 :=
  (Route.split 3 5 5 5 1 2 3 5 6 4 3 (Route.bc part273) part280)
private theorem part282 : Route 3 10 11 6 18 7 7 :=
  (Route.split 3 10 5 6 3 3 8 10 3 4 7 (Route.bc part281) (Route.bc part134))
private theorem part283 : Route 3 6 10 4 10 9 3 :=
  (Route.split 3 6 5 5 2 2 4 6 5 4 3 (Route.bc part133) (Route.bc part238))
private theorem part284 : Route 3 10 11 7 18 6 6 :=
  (Route.split 3 10 5 6 3 4 8 10 3 3 6 (Route.bc part281) (Route.bc part283))
private theorem part285 : Route 3 11 20 13 36 13 0 :=
  (Route.split 3 11 10 10 6 7 18 18 7 6 0 (Route.bc part282) (Route.bc part284))
private theorem part286 : Route 6 11 20 25 24 28 0 :=
  (Route.ab (Route.bc (Route.split 11 20 3 3 12 13 15 13 0 0 24 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part285)))))
private theorem part287 : Route 6 11 20 24 25 30 0 :=
  (Route.ab (Route.bc (Route.split 11 20 3 3 12 12 15 15 0 0 25 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part278)))))
private theorem part288 : Route 11 12 20 49 58 0 0 :=
  (Route.bc (Route.split 11 20 6 6 25 24 28 30 0 0 0 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part287))))
private theorem part289 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 1 2 3 5 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part272))))
private theorem part290 : Route 3 5 7 2 4 8 4 :=
  (Route.split 3 5 3 4 1 1 2 2 3 5 4 (Route.bc part88) (Route.bc part289))
private theorem part291 : Route 5 6 7 4 13 2 10 :=
  (Route.bc (Route.split 5 7 3 3 2 2 5 8 6 4 2 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part290))))
private theorem part292 : Route 5 6 13 7 22 6 7 :=
  (Route.split 5 6 6 7 3 4 9 13 4 2 7 part113 part291)
private theorem part293 : Route 5 6 13 7 22 8 6 :=
  (Route.split 5 6 6 7 2 5 12 10 4 4 6 part257 part118)
private theorem part294 : Route 6 10 13 14 14 15 13 :=
  (Route.bc (Route.split 6 13 5 5 7 7 6 8 7 6 15 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part293))))
private theorem part295 : Route 10 12 13 28 30 0 26 :=
  (Route.bc (Route.split 10 13 6 6 14 14 15 15 13 13 0 (Route.bc (Route.ab part294)) (Route.bc (Route.ab part294))))
private theorem part296 : Route 3 5 6 2 5 5 5 :=
  (Route.split 3 5 3 3 1 1 2 3 3 2 5 (Route.bc part252) (Route.bc part136))
private theorem part297 : Route 3 6 10 3 11 10 4 :=
  (Route.split 3 6 5 5 1 2 6 5 5 5 4 (Route.bc part112) (Route.bc part296))
private theorem part298 : Route 6 6 10 7 7 19 7 :=
  (Route.ab (Route.bc (Route.split 6 10 3 3 3 4 10 9 4 3 7 (Route.bc (Route.ab part297)) (Route.bc (Route.ab part283)))))
private theorem part299 : Route 6 7 10 8 8 18 8 :=
  (Route.ab (Route.bc (Route.split 7 10 3 3 4 4 9 9 4 4 8 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part138)))))
private theorem part300 : Route 6 10 13 15 15 15 11 :=
  (Route.split 6 10 6 7 7 8 7 8 7 8 11 (Route.bc part298) (Route.bc part299))
private theorem part301 : Route 3 5 7 2 8 4 5 :=
  (Route.split 3 5 3 4 0 2 3 5 3 1 5 (Route.bc part89) (Route.bc part172))
private theorem part302 : Route 3 5 13 4 12 9 3 :=
  (Route.split 3 5 6 7 2 2 4 8 5 4 3 part133 part301)
private theorem part303 : Route 5 6 13 7 21 9 6 :=
  (Route.bc (Route.split 5 13 3 3 4 3 9 12 3 3 9 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part140))))
private theorem part304 : Route 3 5 13 4 10 10 3 :=
  (Route.split 3 5 6 7 2 2 2 8 6 4 3 part141 part301)
private theorem part305 : Route 5 6 13 8 20 6 6 :=
  (Route.bc (Route.split 5 13 3 3 4 4 10 10 3 3 6 (Route.bc (Route.ab part304)) (Route.bc (Route.ab part304))))
private theorem part306 : Route 6 10 13 15 15 13 12 :=
  (Route.bc (Route.split 6 13 5 5 7 8 9 6 6 6 13 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part305))))
private theorem part307 : Route 10 12 13 30 28 0 23 :=
  (Route.bc (Route.split 10 13 6 6 15 15 15 13 11 12 0 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part306))))
private theorem part308 : Route 12 13 20 58 0 49 0 :=
  (Route.split 12 13 10 10 28 30 0 0 26 23 0 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part307)))
private theorem part309 : Route 12 20 24 107 0 0 0 :=
  (Route.split 12 20 11 13 49 58 0 0 0 0 0 (Route.bc (Route.ab part288)) (Route.bc part308))
theorem route_12_20_24 : Route 12 20 24 107 0 0 0 := part309
private theorem part310 : Route 3 4 9 2 3 11 3 :=
  (Route.split 3 4 4 5 1 1 1 2 5 6 3 (Route.bc part164) part120)
private theorem part311 : Route 3 8 9 4 9 9 5 :=
  (Route.bc (Route.split 3 9 4 4 2 2 6 3 2 3 9 (Route.bc part149) (Route.bc part310)))
private theorem part312 : Route 3 9 14 7 18 8 6 :=
  (Route.split 3 9 6 8 3 4 9 9 3 5 6 (Route.bc part150) (Route.bc part311))
private theorem part313 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part123)))))
private theorem part314 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part313))))
private theorem part315 : Route 3 4 7 1 2 6 6 :=
  (Route.split 3 4 3 4 0 1 1 1 3 3 6 (Route.bc part179) part314)
private theorem part316 : Route 3 7 9 2 11 11 5 :=
  (Route.split 3 7 4 5 1 1 2 9 6 5 5 (Route.bc part315) (Route.bc part99))
private theorem part317 : Route 3 9 15 6 20 10 7 :=
  (Route.split 3 9 7 8 2 4 11 9 5 5 7 (Route.bc part316) (Route.bc part311))
private theorem part318 : Route 3 9 29 13 38 18 0 :=
  (Route.split 3 9 14 15 7 6 18 20 8 10 0 part312 part317)
private theorem part319 : Route 3 4 6 0 4 6 6 :=
  (Route.split 3 4 3 3 0 0 2 2 3 3 6 (Route.bc part38) (Route.bc part38))
private theorem part320 : Route 3 4 5 2 2 6 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 1 1 1 1 6 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part106))))
private theorem part321 : Route 3 5 6 3 3 3 5 :=
  (Route.split 3 5 2 4 1 2 1 2 1 2 5 (Route.bc (Route.ab part106)) (Route.bc part320))
private theorem part322 : Route 3 6 9 3 7 11 3 :=
  (Route.split 3 6 4 5 0 3 4 3 6 5 3 (Route.bc part319) (Route.bc part321))
private theorem part323 : Route 3 7 9 4 8 10 3 :=
  (Route.split 3 7 4 5 2 2 4 4 4 6 3 (Route.bc part95) (Route.bc part126))
private theorem part324 : Route 3 9 13 7 15 6 7 :=
  (Route.split 3 9 6 7 3 4 7 8 3 3 7 (Route.bc part322) (Route.bc part323))
private theorem part325 : Route 3 4 8 1 5 7 5 :=
  (Route.split 3 4 3 5 0 1 2 3 3 4 5 (Route.bc part38) part39)
private theorem part326 : Route 2 3 8 1 6 3 2 :=
  (Route.split 2 3 4 4 1 0 3 3 1 2 2 part93 part71)
private theorem part327 : Route 3 4 8 2 6 5 4 :=
  (Route.bc (Route.split 3 8 2 2 1 1 3 3 2 2 5 (Route.bc (Route.ab part326)) (Route.bc (Route.ab part326))))
private theorem part328 : Route 3 4 16 3 11 12 3 :=
  (Route.split 3 4 8 8 1 2 5 6 7 5 3 part325 part327)
private theorem part329 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part37)) (Route.bc part122))
private theorem part330 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part106)) (Route.bc part329))
private theorem part331 : Route 3 5 9 2 7 6 6 :=
  (Route.split 3 5 4 5 1 1 4 3 2 4 6 (Route.bc part110) part330)
private theorem part332 : Route 3 5 16 4 11 11 4 :=
  (Route.split 3 5 7 9 2 2 4 7 5 6 4 part126 part331)
private theorem part333 : Route 3 9 16 7 22 8 7 :=
  (Route.bc (Route.split 3 16 4 5 3 4 11 11 3 4 8 (Route.bc part328) (Route.bc part332)))
private theorem part334 : Route 3 9 29 14 37 14 0 :=
  (Route.split 3 9 13 16 7 7 15 22 6 8 0 part324 part333)
private theorem part335 : Route 6 9 29 27 24 32 0 :=
  (Route.ab (Route.bc (Route.split 9 29 3 3 13 14 18 14 0 0 24 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part334)))))
private theorem part336 : Route 2 5 6 1 14 3 1 :=
  (Route.split 2 5 3 3 0 1 7 7 2 1 1 (Route.bc part20) (Route.bc part106))
private theorem part337 : Route 4 5 6 2 13 6 2 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 3 3 1 1 13 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part336)))))
private theorem part338 : Route 5 6 8 4 12 4 11 :=
  (Route.split 5 6 4 4 2 2 6 6 2 2 11 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part337)))
private theorem part339 : Route 5 6 14 7 21 7 8 :=
  (Route.split 5 6 6 8 3 4 9 12 3 4 8 part157 part338)
private theorem part340 : Route 3 3 6 3 2 4 1 :=
  (Route.split 3 3 2 4 1 2 1 1 1 3 1 (Route.bc (Route.ab part82)) part171)
private theorem part341 : Route 3 3 6 0 5 5 4 :=
  (Route.split 3 3 3 3 0 0 3 2 2 3 4 (Route.ab part87) part87)
private theorem part342 : Route 3 6 6 3 9 2 5 :=
  (Route.bc (Route.split 3 6 3 3 3 0 4 5 1 4 2 (Route.bc (Route.ab part340)) (Route.bc part341)))
private theorem part343 : Route 2 3 6 0 9 4 1 :=
  (Route.split 2 3 3 3 0 0 3 6 3 1 1 (Route.bc part37) part108)
private theorem part344 : Route 3 4 6 0 8 9 2 :=
  (Route.bc (Route.split 3 6 2 2 0 0 4 4 1 1 9 (Route.bc (Route.ab part343)) (Route.bc (Route.ab part343))))
private theorem part345 : Route 3 6 6 0 12 3 9 :=
  (Route.split 3 6 2 4 0 0 4 8 1 2 9 (Route.bc (Route.ab part343)) (Route.bc part344))
private theorem part346 : Route 6 6 6 3 5 9 14 :=
  (Route.bc (Route.split 6 6 3 3 3 0 2 3 5 9 9 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part345))))
private theorem part347 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part107)))))
private theorem part348 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part347)) (Route.bc (Route.ab part108)))
private theorem part349 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 3 7 6 3 1 (Route.bc (Route.ab part348)) (Route.bc (Route.ab part179)))
private theorem part350 : Route 3 4 6 3 3 6 1 :=
  (Route.split 3 4 3 3 1 2 1 2 4 2 1 (Route.bc part124) (Route.bc part115))
private theorem part351 : Route 3 6 8 3 13 2 6 :=
  (Route.split 3 6 4 4 0 3 10 3 1 1 6 (Route.bc part349) (Route.bc part350))
private theorem part352 : Route 3 4 4 1 5 2 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 2 3 3 1 2 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part55))))
private theorem part353 : Route 3 4 6 1 7 7 2 :=
  (Route.split 3 4 2 4 0 1 2 5 3 4 2 (Route.bc (Route.ab part71)) (Route.bc part352))
private theorem part354 : Route 3 6 8 2 14 4 6 :=
  (Route.split 3 6 4 4 1 1 7 7 2 2 6 (Route.bc part353) (Route.bc part353))
private theorem part355 : Route 6 6 8 5 6 11 12 :=
  (Route.bc (Route.split 6 8 3 3 3 2 2 4 6 6 11 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part354))))
private theorem part356 : Route 6 6 14 8 11 20 9 :=
  (Route.split 6 6 6 8 3 5 5 6 9 11 9 part346 part355)
private theorem part357 : Route 6 11 14 15 18 13 17 :=
  (Route.bc (Route.split 6 14 5 6 7 8 7 11 8 9 13 (Route.bc (Route.ab part339)) (Route.bc part356)))
private theorem part358 : Route 3 6 7 3 6 4 6 :=
  (Route.bc (Route.split 3 7 2 4 1 2 2 4 2 4 4 (Route.bc (Route.ab part94)) (Route.bc part95)))
private theorem part359 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part84))))
private theorem part360 : Route 3 3 6 1 2 7 3 :=
  (Route.split 3 3 3 3 1 0 0 2 4 3 3 (Route.bc part359) part87)
private theorem part361 : Route 3 4 6 1 5 7 3 :=
  (Route.split 3 4 3 3 1 0 1 4 4 3 3 (Route.bc part124) (Route.bc part97))
private theorem part362 : Route 3 6 7 2 7 6 6 :=
  (Route.split 3 6 3 4 1 1 2 5 3 3 6 (Route.bc part360) (Route.bc part361))
private theorem part363 : Route 6 6 7 5 4 10 12 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 3 2 4 6 6 6 4 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part362)))))
private theorem part364 : Route 6 7 11 8 7 24 7 :=
  (Route.split 6 7 5 6 3 5 3 4 12 12 7 (Route.bc (Route.ab part127)) (Route.bc part363))
private theorem part365 : Route 6 8 11 9 10 23 7 :=
  (Route.split 6 8 5 6 4 5 4 6 11 12 7 (Route.bc (Route.ab part338)) (Route.bc part355))
private theorem part366 : Route 6 11 15 17 17 14 15 :=
  (Route.split 6 11 7 8 8 9 7 10 7 7 15 (Route.bc part364) (Route.bc part365))
private theorem part367 : Route 6 11 29 32 35 27 0 :=
  (Route.split 6 11 14 15 15 17 18 17 13 14 0 part357 part366)
private theorem part368 : Route 6 20 29 59 59 0 0 :=
  (Route.bc (Route.split 6 29 9 11 27 32 24 35 0 0 0 (Route.bc part335) (Route.bc part367)))
private theorem part369 : Route 12 20 29 118 0 0 0 :=
  (Route.ab (Route.bc (Route.split 20 29 6 6 59 59 0 0 0 0 0 (Route.bc (Route.ab part368)) (Route.bc (Route.ab part368)))))
theorem route_12_20_29 : Route 12 20 29 118 0 0 0 := part369
private theorem part370 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part36) (Route.bc part18))
private theorem part371 : Route 2 3 5 2 4 2 0 :=
  (Route.split 2 3 2 3 1 1 1 3 1 1 0 (Route.bc part34) part82)
private theorem part372 : Route 3 3 5 2 4 5 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 2 3 2 0 0 4 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part371)))))
private theorem part373 : Route 3 5 6 3 7 3 3 :=
  (Route.split 3 5 3 3 1 2 2 5 3 0 3 (Route.bc part88) (Route.bc (Route.ab part372)))
private theorem part374 : Route 3 6 10 3 13 10 3 :=
  (Route.split 3 6 5 5 3 0 7 6 3 7 3 (Route.bc part373) (Route.bc part275))
private theorem part375 : Route 3 6 10 4 6 9 4 :=
  (Route.split 3 6 5 5 2 2 4 2 4 5 4 (Route.bc part152) (Route.bc part141))
private theorem part376 : Route 3 10 12 7 19 7 6 :=
  (Route.split 3 10 6 6 3 4 13 6 3 4 6 (Route.bc part374) (Route.bc part375))
private theorem part377 : Route 6 10 12 14 12 14 12 :=
  (Route.ab (Route.bc (Route.split 10 12 3 3 7 7 7 7 6 6 12 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part376)))))
private theorem part378 : Route 3 5 6 3 5 3 4 :=
  (Route.split 3 5 2 4 1 2 0 5 2 1 4 (Route.bc (Route.ab part119)) (Route.bc part172))
private theorem part379 : Route 3 6 10 3 11 11 3 :=
  (Route.split 3 6 5 5 3 0 5 6 4 7 3 (Route.bc part378) (Route.bc part275))
private theorem part380 : Route 3 6 10 2 12 10 5 :=
  (Route.split 3 6 5 5 1 1 6 6 5 5 5 (Route.bc part112) (Route.bc part112))
private theorem part381 : Route 6 6 10 5 9 21 8 :=
  (Route.ab (Route.bc (Route.split 6 10 3 3 3 2 11 10 3 5 9 (Route.bc (Route.ab part379)) (Route.bc (Route.ab part380)))))
private theorem part382 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part3) (Route.bc (Route.ab part9)))
private theorem part383 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part3) (Route.ab part382))
private theorem part384 : Route 2 4 6 1 8 4 1 :=
  (Route.split 2 4 3 3 1 0 3 5 2 2 1 (Route.bc part93) (Route.bc part63))
private theorem part385 : Route 2 6 6 2 12 1 3 :=
  (Route.split 2 6 2 4 1 1 4 8 0 1 3 (Route.bc part383) (Route.bc part384))
private theorem part386 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part4) part55)
private theorem part387 : Route 3 4 6 2 8 2 3 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 5 2 1 2 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part386))))
private theorem part388 : Route 3 6 6 3 11 1 5 :=
  (Route.bc (Route.split 3 6 2 4 1 2 3 8 2 3 1 (Route.bc (Route.ab part153)) (Route.bc part387)))
private theorem part389 : Route 5 6 6 5 9 2 8 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 2 3 1 1 3 5 9 (Route.bc (Route.ab part385)) (Route.bc (Route.ab part388)))))
private theorem part390 : Route 6 6 10 7 6 19 7 :=
  (Route.split 6 6 5 5 2 5 4 2 11 8 7 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part389)))
private theorem part391 : Route 6 10 12 12 15 15 14 :=
  (Route.split 6 10 6 6 5 7 9 6 8 7 14 (Route.bc part381) (Route.bc part390))
private theorem part392 : Route 6 10 24 26 27 29 0 :=
  (Route.split 6 10 12 12 14 12 12 15 14 15 0 part377 part391)
private theorem part393 : Route 3 6 6 3 13 1 4 :=
  (Route.bc (Route.split 3 6 2 4 1 2 5 8 1 3 1 (Route.bc (Route.ab part386)) (Route.bc part387)))
private theorem part394 : Route 3 6 11 4 25 3 3 :=
  (Route.split 3 6 5 6 1 3 12 13 2 1 3 (Route.bc part90) part393)
private theorem part395 : Route 6 6 11 8 6 21 6 :=
  (Route.bc (Route.split 6 11 3 3 4 4 3 3 3 3 21 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part394))))
private theorem part396 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 0 1 3 2 2 part70 part4)
private theorem part397 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part4 part45)
private theorem part398 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part3) (Route.ab (Route.bc part3)))
private theorem part399 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part3) part398)
private theorem part400 : Route 2 4 6 1 5 4 2 :=
  (Route.bc (Route.split 2 6 2 2 1 0 1 4 1 1 4 (Route.bc part397) (Route.bc part399)))
private theorem part401 : Route 2 6 6 1 6 4 4 :=
  (Route.split 2 6 2 4 0 1 1 5 2 2 4 (Route.bc part396) (Route.bc part400))
private theorem part402 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part403 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part402)
private theorem part404 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part403) (Route.bc part403)))
private theorem part405 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part403) (Route.bc part404))
private theorem part406 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part405)) (Route.bc (Route.ab (Route.bc part405))))))
private theorem part407 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part406 part37)
private theorem part408 : Route 2 6 6 1 6 3 5 :=
  (Route.bc (Route.split 2 6 3 3 1 0 3 3 2 3 3 (Route.bc part153) (Route.bc part407)))
private theorem part409 : Route 4 6 6 2 5 7 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 3 4 5 4 5 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part401)))))
private theorem part410 : Route 6 6 6 3 4 11 13 :=
  (Route.ab (Route.bc (Route.split 6 6 2 4 1 2 4 7 4 9 4 (Route.bc (Route.ab part401)) (Route.bc (Route.ab part409)))))
private theorem part411 : Route 6 6 11 5 8 24 9 :=
  (Route.split 6 6 5 6 2 3 4 4 11 13 9 (Route.bc (Route.ab part257)) (Route.bc part410))
private theorem part412 : Route 6 11 12 13 14 15 16 :=
  (Route.split 6 11 6 6 8 5 6 8 6 9 16 (Route.bc part395) (Route.bc part411))
private theorem part413 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part244))))
private theorem part414 : Route 3 3 5 1 2 7 2 :=
  (Route.split 3 3 2 3 0 1 1 1 3 4 2 (Route.bc (Route.ab part37)) (Route.bc part413))
private theorem part415 : Route 3 5 6 1 14 5 2 :=
  (Route.split 3 5 3 3 1 0 7 7 2 3 2 (Route.bc (Route.ab part414)) (Route.bc (Route.ab part89)))
private theorem part416 : Route 3 3 6 0 6 8 2 :=
  (Route.split 3 3 3 3 0 0 3 3 4 4 2 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part87)))
private theorem part417 : Route 3 6 6 3 11 3 3 :=
  (Route.split 3 6 3 3 0 3 8 3 2 1 3 (Route.bc (Route.ab part416)) (Route.bc part268))
private theorem part418 : Route 3 6 11 4 25 5 2 :=
  (Route.split 3 6 5 6 1 3 14 11 2 3 2 (Route.bc part415) part417)
private theorem part419 : Route 6 6 11 8 8 21 5 :=
  (Route.bc (Route.split 6 11 3 3 4 4 3 5 3 2 21 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part418))))
private theorem part420 : Route 6 11 12 16 14 11 13 :=
  (Route.split 6 11 6 6 8 8 8 6 5 6 13 (Route.bc part419) (Route.bc part395))
private theorem part421 : Route 6 11 24 29 28 26 0 :=
  (Route.split 6 11 12 12 13 16 14 14 15 11 0 part412 part420)
private theorem part422 : Route 6 21 24 55 55 0 0 :=
  (Route.bc (Route.split 6 24 10 11 26 29 27 28 0 0 0 (Route.bc part392) (Route.bc part421)))
private theorem part423 : Route 12 21 24 110 0 0 0 :=
  (Route.ab (Route.bc (Route.split 21 24 6 6 55 55 0 0 0 0 0 (Route.bc (Route.ab part422)) (Route.bc (Route.ab part422)))))
theorem route_12_21_24 : Route 12 21 24 110 0 0 0 := part423
private theorem part424 : Route 3 3 6 0 4 8 3 :=
  (Route.split 3 3 3 3 0 0 2 2 4 4 3 (Route.bc part87) (Route.bc part87))
private theorem part425 : Route 3 6 7 1 9 6 7 :=
  (Route.split 3 6 3 4 0 1 4 5 3 3 7 (Route.bc part424) (Route.bc part361))
private theorem part426 : Route 3 7 11 3 13 13 4 :=
  (Route.split 3 7 5 6 2 1 4 9 6 7 4 (Route.bc part126) (Route.bc part425))
private theorem part427 : Route 3 7 11 4 12 11 4 :=
  (Route.split 3 7 5 6 2 2 5 7 5 6 4 (Route.bc part137) (Route.bc part362))
private theorem part428 : Route 6 7 11 7 9 24 8 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 3 4 13 11 4 4 9 (Route.bc (Route.ab part426)) (Route.bc (Route.ab part427)))))
private theorem part429 : Route 6 7 21 15 16 44 0 :=
  (Route.split 6 7 10 11 8 7 7 9 20 24 0 part128 part428)
private theorem part430 : Route 3 7 10 3 12 10 5 :=
  (Route.split 3 7 5 5 2 1 7 5 4 6 5 (Route.bc part101) (Route.bc part121))
private theorem part431 : Route 2 3 7 2 6 1 1 :=
  (Route.split 2 3 3 4 1 1 3 3 0 1 1 part84 part93)
private theorem part432 : Route 3 4 7 1 3 7 5 :=
  (Route.split 3 4 3 4 0 1 2 1 3 4 5 (Route.bc part38) part164)
private theorem part433 : Route 3 6 7 3 4 5 6 :=
  (Route.bc (Route.split 3 7 2 4 2 1 1 3 1 5 5 (Route.bc (Route.ab part431)) (Route.bc part432)))
private theorem part434 : Route 3 7 11 5 11 10 3 :=
  (Route.split 3 7 5 6 2 3 7 4 4 6 3 (Route.bc part101) (Route.bc part433))
private theorem part435 : Route 3 7 21 8 23 20 0 :=
  (Route.split 3 7 10 11 3 5 12 11 10 10 0 part430 part434)
private theorem part436 : Route 6 7 21 16 15 40 0 :=
  (Route.ab (Route.bc (Route.split 7 21 3 3 8 8 20 20 0 0 15 (Route.bc (Route.ab part435)) (Route.bc (Route.ab part435)))))
private theorem part437 : Route 7 12 21 31 84 0 0 :=
  (Route.bc (Route.split 7 21 6 6 15 16 44 40 0 0 0 (Route.bc (Route.ab part429)) (Route.bc (Route.ab part436))))
private theorem part438 : Route 5 5 6 2 9 13 2 :=
  (Route.split 5 5 3 3 1 1 4 5 7 6 2 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part273)))
private theorem part439 : Route 5 6 9 4 15 4 11 :=
  (Route.split 5 6 4 5 2 2 6 9 2 2 11 (Route.bc (Route.ab part337)) (Route.bc part438))
private theorem part440 : Route 5 6 10 4 18 4 11 :=
  (Route.split 5 6 5 5 2 2 9 9 2 2 11 (Route.bc part438) (Route.bc part438))
private theorem part441 : Route 5 6 19 8 33 8 7 :=
  (Route.split 5 6 9 10 4 4 15 18 4 4 7 part439 part440)
private theorem part442 : Route 6 10 19 16 16 25 14 :=
  (Route.bc (Route.split 6 19 5 5 8 8 8 8 7 7 25 (Route.bc (Route.ab part441)) (Route.bc (Route.ab part441))))
private theorem part443 : Route 5 6 9 5 15 4 9 :=
  (Route.bc (Route.split 5 9 3 3 3 2 9 6 3 6 4 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part331))))
private theorem part444 : Route 3 3 4 0 3 4 4 :=
  (Route.split 3 3 1 3 0 0 1 2 1 3 4 (Route.bc (Route.ab part30)) part87)
private theorem part445 : Route 3 4 5 0 3 8 4 :=
  (Route.split 3 4 2 3 0 0 0 3 4 4 4 (Route.bc (Route.ab part313)) (Route.bc part444))
private theorem part446 : Route 4 5 6 1 14 8 2 :=
  (Route.split 4 5 3 3 1 0 6 8 4 4 2 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part445)))
private theorem part447 : Route 5 6 9 3 17 4 12 :=
  (Route.split 5 6 4 5 1 2 8 9 2 2 12 (Route.bc (Route.ab part446)) (Route.bc part438))
private theorem part448 : Route 6 9 10 8 8 21 12 :=
  (Route.split 6 9 5 5 5 3 4 4 9 12 12 (Route.bc (Route.ab part443)) (Route.bc (Route.ab part447)))
private theorem part449 : Route 3 5 10 2 6 10 5 :=
  (Route.split 3 5 5 5 1 1 3 3 5 5 5 part273 part273)
private theorem part450 : Route 3 10 10 4 12 8 10 :=
  (Route.bc (Route.split 3 10 5 5 2 2 6 6 5 5 8 (Route.bc part449) (Route.bc part449)))
private theorem part451 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part272))))
private theorem part452 : Route 3 4 10 1 5 10 5 :=
  (Route.split 3 4 5 5 1 0 3 2 4 6 5 part39 part451)
private theorem part453 : Route 3 5 6 0 3 9 6 :=
  (Route.split 3 5 2 4 0 0 1 2 3 6 6 (Route.bc (Route.ab part272)) (Route.bc part451))
private theorem part454 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part199)) part124)
private theorem part455 : Route 3 5 6 3 4 6 2 :=
  (Route.split 3 5 3 3 1 2 3 1 3 3 2 (Route.bc part216) (Route.bc part454))
private theorem part456 : Route 3 6 10 3 7 8 6 :=
  (Route.split 3 6 5 5 0 3 3 4 6 2 6 (Route.bc part453) (Route.bc part455))
private theorem part457 : Route 3 10 10 4 12 7 11 :=
  (Route.bc (Route.split 3 10 4 6 1 3 5 7 5 6 7 (Route.bc part452) (Route.bc part456)))
private theorem part458 : Route 6 10 10 8 8 15 21 :=
  (Route.ab (Route.bc (Route.split 10 10 3 3 4 4 8 7 10 11 8 (Route.bc (Route.ab part450)) (Route.bc (Route.ab part457)))))
private theorem part459 : Route 6 10 19 16 16 27 13 :=
  (Route.split 6 10 9 10 8 8 8 8 12 15 13 (Route.bc part448) part458)
private theorem part460 : Route 10 12 19 32 52 0 27 :=
  (Route.bc (Route.split 10 19 6 6 16 16 25 27 14 13 0 (Route.bc (Route.ab part442)) (Route.bc (Route.ab part459))))
private theorem part461 : Route 3 4 5 2 3 4 3 :=
  (Route.split 3 4 2 3 0 2 2 1 2 2 3 (Route.bc (Route.ab part63)) (Route.bc part171))
private theorem part462 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part34) part19)
private theorem part463 : Route 3 5 5 2 6 3 4 :=
  (Route.bc (Route.split 3 5 2 3 1 1 3 3 1 3 3 (Route.bc (Route.ab part462)) (Route.bc part216)))
private theorem part464 : Route 3 5 9 4 9 6 2 :=
  (Route.split 3 5 4 5 2 2 3 6 3 3 2 (Route.bc part461) part463)
private theorem part465 : Route 3 6 9 3 9 7 5 :=
  (Route.split 3 6 4 5 1 2 5 4 3 4 5 (Route.bc part361) (Route.bc part152))
private theorem part466 : Route 3 9 11 7 18 7 3 :=
  (Route.split 3 9 5 6 4 3 9 9 2 5 3 (Route.bc part464) (Route.bc part465))
private theorem part467 : Route 3 5 10 2 11 9 4 :=
  (Route.split 3 5 4 6 1 1 5 6 3 6 4 (Route.bc part98) part112)
private theorem part468 : Route 3 10 11 6 21 8 5 :=
  (Route.split 3 10 5 6 2 4 11 10 4 4 5 (Route.bc part467) (Route.bc part218))
private theorem part469 : Route 3 11 19 13 39 8 1 :=
  (Route.split 3 11 9 10 7 6 18 21 3 5 1 (Route.bc part466) (Route.bc part468))
private theorem part470 : Route 6 11 19 26 26 16 2 :=
  (Route.ab (Route.bc (Route.split 11 19 3 3 13 13 8 8 1 1 26 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part469)))))
private theorem part471 : Route 11 12 19 52 32 0 4 :=
  (Route.bc (Route.split 11 19 6 6 26 26 16 16 2 2 0 (Route.bc (Route.ab part470)) (Route.bc (Route.ab part470))))
private theorem part472 : Route 12 19 21 84 0 31 0 :=
  (Route.split 12 19 10 11 32 52 0 0 27 4 0 (Route.bc (Route.ab part460)) (Route.bc (Route.ab part471)))
private theorem part473 : Route 12 21 26 115 0 0 0 :=
  (Route.split 12 21 7 19 31 84 0 0 0 0 0 (Route.bc (Route.ab part437)) (Route.bc part472))
theorem route_12_21_26 : Route 12 21 26 115 0 0 0 := part473
private theorem part474 : Route 3 5 7 2 6 8 3 :=
  (Route.split 3 5 3 4 1 1 3 3 3 5 3 (Route.bc part216) (Route.bc part39))
private theorem part475 : Route 3 5 7 2 6 4 6 :=
  (Route.split 3 5 3 4 1 1 2 4 2 2 6 (Route.bc part414) (Route.bc part110))
private theorem part476 : Route 5 6 7 4 12 4 9 :=
  (Route.bc (Route.split 5 7 3 3 2 2 8 4 3 6 4 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part475))))
private theorem part477 : Route 6 6 7 4 5 12 12 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 2 2 6 6 6 6 5 (Route.bc (Route.ab part362)) (Route.bc (Route.ab part362)))))
private theorem part478 : Route 6 7 11 8 9 21 8 :=
  (Route.split 6 7 5 6 4 4 4 5 9 12 8 (Route.bc (Route.ab part476)) (Route.bc part477))
private theorem part479 : Route 6 11 13 16 15 14 13 :=
  (Route.split 6 11 6 7 8 8 6 9 6 8 13 (Route.bc part395) (Route.bc part478))
private theorem part480 : Route 6 11 25 29 29 29 0 :=
  (Route.split 6 11 12 13 13 16 14 15 15 14 0 part412 part479)
private theorem part481 : Route 11 12 25 58 58 0 0 :=
  (Route.bc (Route.split 11 25 6 6 29 29 29 29 0 0 0 (Route.bc (Route.ab part480)) (Route.bc (Route.ab part480))))
private theorem part482 : Route 12 22 25 116 0 0 0 :=
  (Route.bc (Route.split 12 25 11 11 58 58 0 0 0 0 0 (Route.bc (Route.ab part481)) (Route.bc (Route.ab part481))))
theorem route_12_22_25 : Route 12 22 25 116 0 0 0 := part482
private theorem part483 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part63)) (Route.bc part164))
private theorem part484 : Route 3 6 11 3 10 10 5 :=
  (Route.split 3 6 4 7 1 2 3 7 4 6 5 (Route.bc part483) part362)
private theorem part485 : Route 3 11 12 6 20 10 7 :=
  (Route.split 3 11 6 6 3 3 10 10 5 5 7 (Route.bc part484) (Route.bc part484))
private theorem part486 : Route 3 5 12 4 8 12 2 :=
  (Route.split 3 5 6 6 2 2 4 4 6 6 2 part152 part152)
private theorem part487 : Route 3 5 6 1 4 6 6 :=
  (Route.split 3 5 2 4 0 1 2 2 2 4 6 (Route.bc (Route.ab part20)) (Route.bc part120))
private theorem part488 : Route 3 6 7 2 5 8 5 :=
  (Route.split 3 6 2 5 1 1 1 4 2 6 5 (Route.bc (Route.ab part130)) (Route.bc part487))
private theorem part489 : Route 3 6 12 3 11 13 4 :=
  (Route.split 3 6 5 7 1 2 6 5 5 8 4 (Route.bc part112) part488)
private theorem part490 : Route 3 11 12 7 19 9 6 :=
  (Route.bc (Route.split 3 12 5 6 4 3 8 11 2 4 9 (Route.bc part486) (Route.bc part489)))
private theorem part491 : Route 6 11 12 13 13 19 13 :=
  (Route.ab (Route.bc (Route.split 11 12 3 3 6 7 10 9 7 6 13 (Route.bc (Route.ab part485)) (Route.bc (Route.ab part490)))))
private theorem part492 : Route 3 5 12 3 10 12 3 :=
  (Route.split 3 5 6 6 1 2 6 4 6 6 3 part112 part152)
private theorem part493 : Route 3 6 7 2 5 7 6 :=
  (Route.split 3 6 3 4 1 1 2 3 3 4 6 (Route.bc part360) (Route.bc part483))
private theorem part494 : Route 3 6 12 4 9 11 4 :=
  (Route.split 3 6 5 7 2 2 4 5 4 7 4 (Route.bc part152) part493)
private theorem part495 : Route 3 11 12 7 19 8 7 :=
  (Route.bc (Route.split 3 12 5 6 3 4 10 9 3 4 8 (Route.bc part492) (Route.bc part494)))
private theorem part496 : Route 6 11 12 13 13 18 14 :=
  (Route.ab (Route.bc (Route.split 11 12 3 3 7 6 8 10 7 7 13 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part485)))))
private theorem part497 : Route 11 12 12 26 37 0 27 :=
  (Route.bc (Route.split 11 12 6 6 13 13 19 18 13 14 0 (Route.bc (Route.ab part491)) (Route.bc (Route.ab part496))))
private theorem part498 : Route 3 6 11 3 12 9 5 :=
  (Route.split 3 6 4 7 1 2 5 7 3 6 5 (Route.bc part361) part362)
private theorem part499 : Route 3 4 6 1 4 8 3 :=
  (Route.split 3 4 3 3 1 0 1 3 4 4 3 (Route.bc part124) (Route.bc part444))
private theorem part500 : Route 3 6 11 4 8 8 5 :=
  (Route.split 3 6 4 7 1 3 4 4 3 5 5 (Route.bc part499) part433)
private theorem part501 : Route 3 11 12 7 20 10 5 :=
  (Route.split 3 11 6 6 3 4 12 8 5 5 5 (Route.bc part498) (Route.bc part500))
private theorem part502 : Route 6 11 12 14 13 20 10 :=
  (Route.ab (Route.bc (Route.split 11 12 3 3 7 7 10 10 5 5 13 (Route.bc (Route.ab part501)) (Route.bc (Route.ab part501)))))
private theorem part503 : Route 11 12 12 27 35 0 26 :=
  (Route.bc (Route.split 11 12 6 6 13 14 15 20 16 10 0 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part502))))
private theorem part504 : Route 11 12 24 53 72 0 0 :=
  (Route.split 11 12 12 12 26 27 37 35 0 0 0 part497 part503)
private theorem part505 : Route 4 6 6 2 14 2 8 :=
  (Route.bc (Route.split 4 6 3 3 1 1 7 7 4 4 2 (Route.bc (Route.ab part483)) (Route.bc (Route.ab part483))))
private theorem part506 : Route 6 6 7 5 3 12 11 :=
  (Route.split 6 6 3 4 3 2 1 2 4 8 11 (Route.bc (Route.ab part393)) (Route.bc (Route.ab part505)))
private theorem part507 : Route 3 3 8 1 4 8 3 :=
  (Route.split 3 3 3 5 0 1 2 2 3 5 3 part87 part88)
private theorem part508 : Route 3 6 8 2 16 3 6 :=
  (Route.bc (Route.split 3 8 3 3 1 1 8 8 3 3 3 (Route.bc (Route.ab part507)) (Route.bc (Route.ab part507))))
private theorem part509 : Route 6 6 8 4 6 14 12 :=
  (Route.bc (Route.split 6 8 3 3 2 2 3 3 6 6 14 (Route.bc (Route.ab part508)) (Route.bc (Route.ab part508))))
private theorem part510 : Route 6 6 15 9 9 26 7 :=
  (Route.split 6 6 7 8 5 4 3 6 12 14 7 part506 part509)
private theorem part511 : Route 3 3 6 1 6 7 1 :=
  (Route.split 3 3 3 3 0 1 3 3 4 3 1 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part131)))
private theorem part512 : Route 3 4 6 1 9 7 1 :=
  (Route.split 3 4 3 3 1 0 3 6 4 3 1 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part38)))
private theorem part513 : Route 3 6 7 2 15 2 6 :=
  (Route.split 3 6 3 4 1 1 6 9 1 1 6 (Route.bc part511) (Route.bc part512))
private theorem part514 : Route 3 6 15 4 31 5 4 :=
  (Route.split 3 6 7 8 2 2 15 16 2 3 4 part513 part508)
private theorem part515 : Route 6 6 15 8 10 27 8 :=
  (Route.bc (Route.split 6 15 3 3 4 4 5 5 4 4 27 (Route.bc (Route.ab part514)) (Route.bc (Route.ab part514))))
private theorem part516 : Route 6 12 15 17 19 18 15 :=
  (Route.bc (Route.split 6 15 6 6 9 8 9 10 7 8 18 (Route.bc part510) (Route.bc part515)))
private theorem part517 : Route 6 12 15 18 18 17 14 :=
  (Route.bc (Route.split 6 15 6 6 9 9 9 9 7 7 17 (Route.bc part510) (Route.bc part510)))
private theorem part518 : Route 6 15 24 35 37 29 0 :=
  (Route.split 6 15 12 12 17 18 19 18 15 14 0 (Route.bc part516) (Route.bc part517))
private theorem part519 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part36) (Route.bc part36))
private theorem part520 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part519)) (Route.bc (Route.ab part35))))
private theorem part521 : Route 3 3 7 1 4 11 1 :=
  (Route.split 3 3 3 4 0 1 1 3 6 5 1 (Route.bc part154) part520)
private theorem part522 : Route 3 3 7 1 4 4 4 :=
  (Route.split 3 3 3 4 0 1 1 3 3 1 4 part122 (Route.ab part124))
private theorem part523 : Route 3 6 7 2 15 3 5 :=
  (Route.bc (Route.split 3 7 3 3 1 1 11 4 1 4 3 (Route.bc (Route.ab part521)) (Route.bc part522)))
private theorem part524 : Route 6 6 7 4 6 13 10 :=
  (Route.bc (Route.split 6 7 3 3 2 2 3 3 5 5 13 (Route.bc (Route.ab part523)) (Route.bc (Route.ab part523))))
private theorem part525 : Route 6 7 12 9 9 21 8 :=
  (Route.split 6 7 6 6 4 5 6 3 10 11 8 (Route.bc part524) (Route.bc part506))
private theorem part526 : Route 6 6 8 5 6 15 9 :=
  (Route.split 6 6 3 5 3 2 2 4 4 11 9 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part257)))
private theorem part527 : Route 6 6 8 4 4 16 12 :=
  (Route.split 6 6 4 4 2 2 2 2 8 8 12 (Route.bc (Route.ab part505)) (Route.bc (Route.ab part505)))
private theorem part528 : Route 6 8 12 9 10 21 11 :=
  (Route.split 6 8 6 6 5 4 6 4 9 12 11 (Route.bc part526) (Route.bc part527))
private theorem part529 : Route 6 12 15 18 19 19 12 :=
  (Route.split 6 12 7 8 9 9 9 10 8 11 12 (Route.bc part525) (Route.bc part528))
private theorem part530 : Route 3 5 8 2 5 9 4 :=
  (Route.split 3 5 3 5 1 1 2 3 3 6 4 (Route.bc part88) (Route.bc part273))
private theorem part531 : Route 3 5 15 4 12 15 2 :=
  (Route.split 3 5 7 8 2 2 7 5 6 9 2 part101 part530)
private theorem part532 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part84)) part88)
private theorem part533 : Route 3 4 7 1 4 8 4 :=
  (Route.split 3 4 3 4 0 1 3 1 3 5 4 (Route.bc part60) (Route.bc part164))
private theorem part534 : Route 3 7 7 3 6 6 6 :=
  (Route.split 3 7 3 4 2 1 2 4 2 4 6 (Route.bc part532) (Route.bc part533))
private theorem part535 : Route 3 7 8 2 8 8 7 :=
  (Route.split 3 7 4 4 1 1 4 4 4 4 7 (Route.bc part533) (Route.bc part533))
private theorem part536 : Route 3 7 15 5 14 14 4 :=
  (Route.split 3 7 7 8 3 2 6 8 6 8 4 part534 part535)
private theorem part537 : Route 3 12 15 9 26 10 6 :=
  (Route.bc (Route.split 3 15 5 7 4 5 12 14 2 4 10 (Route.bc part531) (Route.bc part536)))
private theorem part538 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part37 part163)
private theorem part539 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab part538)) (Route.bc part532)))
private theorem part540 : Route 3 7 12 5 9 11 4 :=
  (Route.split 3 7 5 7 2 3 3 6 5 6 4 (Route.bc part539) part534)
private theorem part541 : Route 3 6 8 2 8 7 6 :=
  (Route.bc (Route.split 3 8 3 3 1 1 4 4 3 3 7 (Route.bc part507) (Route.bc part507)))
private theorem part542 : Route 3 3 8 2 4 7 2 :=
  (Route.split 3 3 3 5 1 1 1 3 3 4 2 part131 part216)
private theorem part543 : Route 3 6 8 3 8 6 5 :=
  (Route.bc (Route.split 3 8 3 3 2 1 4 4 2 3 6 (Route.bc part542) (Route.bc part507)))
private theorem part544 : Route 3 8 12 5 16 11 4 :=
  (Route.split 3 8 6 6 2 3 8 8 6 5 4 (Route.bc part541) (Route.bc part543))
private theorem part545 : Route 3 12 15 10 25 8 6 :=
  (Route.split 3 12 7 8 5 5 9 16 4 4 6 (Route.bc part540) (Route.bc part544))
private theorem part546 : Route 6 12 15 19 16 18 12 :=
  (Route.ab (Route.bc (Route.split 12 15 3 3 9 10 10 8 6 6 16 (Route.bc (Route.ab part537)) (Route.bc (Route.ab part545)))))
private theorem part547 : Route 6 15 24 37 35 24 0 :=
  (Route.split 6 15 12 12 18 19 19 16 12 12 0 (Route.bc part529) (Route.bc part546))
private theorem part548 : Route 12 15 24 72 0 53 0 :=
  (Route.ab (Route.bc (Route.split 15 24 6 6 35 37 29 24 0 0 0 (Route.bc (Route.ab part518)) (Route.bc (Route.ab part547)))))
private theorem part549 : Route 12 24 26 125 0 0 0 :=
  (Route.split 12 24 11 15 53 72 0 0 0 0 0 (Route.bc (Route.ab part504)) (Route.bc part548))
theorem route_12_24_26 : Route 12 24 26 125 0 0 0 := part549
private theorem part550 : Route 3 3 3 0 3 3 3 :=
  (Route.split 3 3 1 2 0 0 2 1 0 3 3 (Route.bc (Route.ab (Route.bc part18))) (Route.bc (Route.ab part37)))
private theorem part551 : Route 3 3 6 0 5 7 3 :=
  (Route.split 3 3 3 3 0 0 2 3 4 3 3 (Route.bc part87) part550)
private theorem part552 : Route 3 6 6 1 8 6 6 :=
  (Route.split 3 6 3 3 0 1 5 3 3 3 6 (Route.bc part551) (Route.bc part132))
private theorem part553 : Route 2 3 7 1 8 3 1 :=
  (Route.split 2 3 3 4 0 1 3 5 2 1 1 part19 part35)
private theorem part554 : Route 3 6 7 2 7 7 5 :=
  (Route.bc (Route.split 3 7 2 4 1 1 3 4 1 4 7 (Route.bc (Route.ab part553)) (Route.bc part533)))
private theorem part555 : Route 3 6 13 3 15 13 4 :=
  (Route.split 3 6 6 7 1 2 8 7 6 7 4 part552 part554)
private theorem part556 : Route 3 6 8 2 6 8 6 :=
  (Route.split 3 6 4 4 1 1 3 3 4 4 6 (Route.bc part483) (Route.bc part483))
private theorem part557 : Route 3 6 13 4 10 12 4 :=
  (Route.split 3 6 5 8 2 2 4 6 4 8 4 (Route.bc part152) part556)
private theorem part558 : Route 3 12 13 7 25 9 8 :=
  (Route.bc (Route.split 3 13 6 6 3 4 15 10 4 4 9 (Route.bc part555) (Route.bc part557)))
private theorem part559 : Route 3 7 13 5 13 11 4 :=
  (Route.split 3 7 6 7 2 3 7 6 5 6 4 (Route.bc part554) part534)
private theorem part560 : Route 3 13 13 9 23 7 8 :=
  (Route.bc (Route.split 3 13 6 7 4 5 10 13 4 4 7 (Route.bc part557) (Route.bc part559)))
private theorem part561 : Route 3 13 25 16 48 16 0 :=
  (Route.split 3 13 12 13 7 9 25 23 8 8 0 (Route.bc part558) (Route.bc part560))
private theorem part562 : Route 6 13 25 32 32 32 0 :=
  (Route.ab (Route.bc (Route.split 13 25 3 3 16 16 16 16 0 0 32 (Route.bc (Route.ab part561)) (Route.bc (Route.ab part561)))))
private theorem part563 : Route 12 13 25 64 0 64 0 :=
  (Route.ab (Route.bc (Route.split 13 25 6 6 32 32 32 32 0 0 0 (Route.bc (Route.ab part562)) (Route.bc (Route.ab part562)))))
private theorem part564 : Route 12 25 26 128 0 0 0 :=
  (Route.split 12 25 13 13 64 64 0 0 0 0 0 (Route.bc part563) (Route.bc part563))
theorem route_12_25_26 : Route 12 25 26 128 0 0 0 := part564
private theorem part565 : Route 3 3 13 2 6 13 2 :=
  (Route.split 3 3 5 8 1 1 2 4 5 8 2 part88 part507)
private theorem part566 : Route 3 6 13 4 12 11 4 :=
  (Route.bc (Route.split 3 13 3 3 2 2 6 6 2 2 11 (Route.bc part565) (Route.bc part565)))
private theorem part567 : Route 3 6 16 4 14 15 4 :=
  (Route.split 3 6 8 8 2 2 6 8 8 7 4 part556 part541)
private theorem part568 : Route 3 6 29 8 26 26 0 :=
  (Route.split 3 6 13 16 4 4 12 14 11 15 0 part566 part567)
private theorem part569 : Route 3 12 29 16 52 18 0 :=
  (Route.bc (Route.split 3 29 6 6 8 8 26 26 0 0 18 (Route.bc part568) (Route.bc part568)))
private theorem part570 : Route 2 3 8 1 9 1 2 :=
  (Route.split 2 3 4 4 0 1 6 3 0 1 2 part163 part93)
private theorem part571 : Route 3 5 8 2 4 8 5 :=
  (Route.split 3 5 4 4 1 1 2 2 4 4 5 (Route.bc part120) (Route.bc part120))
private theorem part572 : Route 3 7 8 3 5 7 7 :=
  (Route.bc (Route.split 3 8 2 5 1 2 1 4 2 5 7 (Route.bc (Route.ab part570)) (Route.bc part571)))
private theorem part573 : Route 3 7 14 5 10 12 5 :=
  (Route.split 3 7 6 8 2 3 5 5 5 7 5 (Route.bc part488) part572)
private theorem part574 : Route 3 4 4 0 4 4 5 :=
  (Route.split 3 4 2 2 0 0 2 2 2 2 5 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63)))
private theorem part575 : Route 3 4 7 1 5 9 3 :=
  (Route.split 3 4 3 4 1 0 1 4 4 5 3 (Route.bc part124) (Route.bc part574))
private theorem part576 : Route 3 7 9 3 9 7 7 :=
  (Route.split 3 7 4 5 1 2 5 4 3 4 7 (Route.bc part575) (Route.bc part290))
private theorem part577 : Route 3 7 15 5 14 12 5 :=
  (Route.split 3 7 6 9 2 3 5 9 5 7 5 (Route.bc part488) part576)
private theorem part578 : Route 3 7 29 10 24 24 0 :=
  (Route.split 3 7 14 15 5 5 10 14 12 12 0 part573 part577)
private theorem part579 : Route 3 13 29 18 50 16 0 :=
  (Route.bc (Route.split 3 29 6 7 8 10 26 24 0 0 16 (Route.bc part568) (Route.bc part578)))
private theorem part580 : Route 3 25 29 34 102 0 0 :=
  (Route.bc (Route.split 3 29 12 13 16 18 52 50 0 0 0 (Route.bc part569) (Route.bc part579)))
private theorem part581 : Route 6 25 29 68 68 0 0 :=
  (Route.ab (Route.bc (Route.split 25 29 3 3 34 34 0 0 0 0 68 (Route.bc (Route.ab part580)) (Route.bc (Route.ab part580)))))
private theorem part582 : Route 12 25 29 136 0 0 0 :=
  (Route.ab (Route.bc (Route.split 25 29 6 6 68 68 0 0 0 0 0 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part581)))))
theorem route_12_25_29 : Route 12 25 29 136 0 0 0 := part582
private theorem part583 : Route 3 7 11 4 9 12 4 :=
  (Route.split 3 7 5 6 1 3 5 4 6 6 4 (Route.bc part121) (Route.bc part433))
private theorem part584 : Route 3 4 5 0 4 7 4 :=
  (Route.bc (Route.split 3 5 2 2 0 0 2 2 2 2 7 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20))))
private theorem part585 : Route 3 5 8 1 6 8 6 :=
  (Route.split 3 5 4 4 0 1 4 2 4 4 6 (Route.bc part584) (Route.bc part120))
private theorem part586 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part19 part347)
private theorem part587 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part21) part163)
private theorem part588 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 0 2 3 9 (Route.bc (Route.ab part586)) (Route.bc (Route.ab part587))))
private theorem part589 : Route 3 6 8 3 5 6 6 :=
  (Route.split 3 6 4 4 0 3 2 3 5 1 6 (Route.bc part588) (Route.bc part350))
private theorem part590 : Route 3 8 11 4 11 12 5 :=
  (Route.split 3 8 5 6 1 3 6 5 6 6 5 (Route.bc part585) (Route.bc part589))
private theorem part591 : Route 3 11 15 8 20 9 8 :=
  (Route.split 3 11 7 8 4 4 9 11 4 5 8 (Route.bc part583) (Route.bc part590))
private theorem part592 : Route 3 5 15 3 9 15 4 :=
  (Route.split 3 5 7 8 1 2 5 4 7 8 4 part121 part571)
private theorem part593 : Route 3 6 7 1 7 7 7 :=
  (Route.split 3 6 3 4 0 1 4 3 3 4 7 (Route.bc part424) (Route.bc part483))
private theorem part594 : Route 3 6 15 3 13 15 5 :=
  (Route.split 3 6 7 8 1 2 7 6 7 8 5 part593 part556)
private theorem part595 : Route 3 11 15 6 22 12 9 :=
  (Route.bc (Route.split 3 15 5 6 3 3 9 13 4 5 12 (Route.bc part592) (Route.bc part594)))
private theorem part596 : Route 6 11 15 14 14 21 17 :=
  (Route.ab (Route.bc (Route.split 11 15 3 3 8 6 9 12 8 9 14 (Route.bc (Route.ab part591)) (Route.bc (Route.ab part595)))))
private theorem part597 : Route 11 12 15 28 42 0 34 :=
  (Route.bc (Route.split 11 15 6 6 14 14 21 21 17 17 0 (Route.bc (Route.ab part596)) (Route.bc (Route.ab part596))))
private theorem part598 : Route 6 8 11 8 7 24 10 :=
  (Route.ab (Route.bc (Route.split 8 11 3 3 4 4 12 12 5 5 7 (Route.bc (Route.ab part590)) (Route.bc (Route.ab part590)))))
private theorem part599 : Route 6 11 16 17 17 17 15 :=
  (Route.split 6 11 8 8 9 8 10 7 7 10 15 (Route.bc part365) (Route.bc part598))
private theorem part600 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part23)
private theorem part601 : Route 1 2 3 1 3 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 1 0 0 0 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part600))))
private theorem part602 : Route 1 3 3 1 5 0 0 :=
  (Route.split 1 3 1 2 0 1 2 3 0 0 0 (Route.bc (Route.ab part14)) (Route.bc part601))
private theorem part603 : Route 2 3 3 1 5 0 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 0 1 5 (Route.bc (Route.ab part602)) (Route.bc (Route.ab part107)))))
private theorem part604 : Route 3 3 4 1 1 2 5 :=
  (Route.split 3 3 2 2 0 1 1 0 1 1 5 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part603)))
private theorem part605 : Route 3 4 5 1 3 8 2 :=
  (Route.split 3 4 2 3 0 1 2 1 3 5 2 (Route.bc (Route.ab part71)) (Route.bc part604))
private theorem part606 : Route 4 5 6 2 12 7 2 :=
  (Route.split 4 5 3 3 1 1 8 4 2 5 2 (Route.bc (Route.ab part605)) (Route.bc (Route.ab part39)))
private theorem part607 : Route 2 6 6 1 15 2 3 :=
  (Route.split 2 6 3 3 1 0 6 9 1 1 3 (Route.bc part83) (Route.bc part343))
private theorem part608 : Route 2 6 6 1 15 1 4 :=
  (Route.bc (Route.split 2 6 3 3 1 0 6 9 2 2 1 (Route.bc part130) (Route.bc part586)))
private theorem part609 : Route 4 6 6 2 14 3 7 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 2 1 3 4 14 (Route.bc (Route.ab part607)) (Route.bc (Route.ab part608)))))
private theorem part610 : Route 4 6 11 4 26 5 5 :=
  (Route.split 4 6 5 6 2 2 12 14 2 3 5 (Route.bc part606) part609)
private theorem part611 : Route 3 4 11 2 5 13 3 :=
  (Route.split 3 4 5 6 1 1 2 3 6 7 3 part120 part483)
private theorem part612 : Route 4 6 11 4 26 3 6 :=
  (Route.bc (Route.split 4 11 3 3 2 2 13 13 3 3 3 (Route.bc (Route.ab part611)) (Route.bc (Route.ab part611))))
private theorem part613 : Route 6 8 11 8 8 22 11 :=
  (Route.bc (Route.split 6 11 4 4 4 4 5 3 5 6 22 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part612))))
private theorem part614 : Route 5 6 8 4 14 5 9 :=
  (Route.split 5 6 3 5 1 3 6 8 2 3 9 (Route.bc (Route.ab part90)) (Route.bc part49))
private theorem part615 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part70) (Route.bc part45))
private theorem part616 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 4 4 0 1 3 0 2 3 2 part71 part615)
private theorem part617 : Route 3 4 8 2 10 2 4 :=
  (Route.bc (Route.split 3 8 2 2 1 1 5 5 2 2 2 (Route.bc (Route.ab part616)) (Route.bc (Route.ab part616))))
private theorem part618 : Route 3 6 8 3 15 1 6 :=
  (Route.bc (Route.split 3 8 2 4 1 2 5 10 2 4 1 (Route.bc (Route.ab part616)) (Route.bc part617)))
private theorem part619 : Route 6 6 8 5 4 13 12 :=
  (Route.bc (Route.split 6 8 3 3 2 3 3 1 6 6 13 (Route.bc (Route.ab part508)) (Route.bc (Route.ab part618))))
private theorem part620 : Route 6 8 11 9 9 21 9 :=
  (Route.split 6 8 5 6 4 5 5 4 9 12 9 (Route.bc (Route.ab part614)) (Route.bc part619))
private theorem part621 : Route 6 11 16 17 17 20 13 :=
  (Route.split 6 11 8 8 8 9 8 9 11 9 13 (Route.bc part613) (Route.bc part620))
private theorem part622 : Route 11 12 16 34 37 0 28 :=
  (Route.bc (Route.split 11 16 6 6 17 17 17 20 15 13 0 (Route.bc (Route.ab part599)) (Route.bc (Route.ab part621))))
private theorem part623 : Route 11 12 31 62 79 0 0 :=
  (Route.split 11 12 15 16 28 34 42 37 0 0 0 part597 part622)
private theorem part624 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part88) (Route.bc part451))
private theorem part625 : Route 3 7 9 2 9 8 8 :=
  (Route.split 3 7 4 5 1 1 5 4 3 5 8 (Route.bc part575) (Route.bc part624))
private theorem part626 : Route 3 7 15 4 14 13 6 :=
  (Route.split 3 7 6 9 2 2 5 9 5 8 6 (Route.bc part488) part625)
private theorem part627 : Route 3 14 15 9 28 8 11 :=
  (Route.bc (Route.split 3 15 7 7 5 4 14 14 5 6 8 (Route.bc part577) (Route.bc part626)))
private theorem part628 : Route 3 7 8 3 8 8 5 :=
  (Route.split 3 7 4 4 1 2 3 5 5 3 5 (Route.bc part432) (Route.bc part65))
private theorem part629 : Route 3 7 14 4 15 15 4 :=
  (Route.split 3 7 6 8 1 3 7 8 7 8 4 (Route.bc part593) part628)
private theorem part630 : Route 3 8 14 5 13 14 5 :=
  (Route.split 3 8 7 7 2 3 8 5 7 7 5 (Route.bc part535) (Route.bc part572))
private theorem part631 : Route 3 14 15 9 28 9 10 :=
  (Route.split 3 14 7 8 4 5 15 13 4 5 10 (Route.bc part629) (Route.bc part630))
private theorem part632 : Route 6 14 15 18 19 17 21 :=
  (Route.ab (Route.bc (Route.split 14 15 3 3 9 9 8 9 11 10 19 (Route.bc (Route.ab part627)) (Route.bc (Route.ab part631)))))
private theorem part633 : Route 3 7 8 2 6 10 6 :=
  (Route.split 3 7 4 4 1 1 3 3 5 5 6 (Route.bc part432) (Route.bc part432))
private theorem part634 : Route 3 7 14 5 10 16 3 :=
  (Route.split 3 7 6 8 3 2 4 6 6 10 3 (Route.bc part433) part633)
private theorem part635 : Route 3 7 8 2 10 6 8 :=
  (Route.split 3 7 4 4 1 1 5 5 3 3 8 (Route.bc part575) (Route.bc part575))
private theorem part636 : Route 3 3 8 2 2 6 3 :=
  (Route.split 3 3 4 4 1 1 1 1 3 3 3 part124 part124)
private theorem part637 : Route 3 7 8 3 7 5 8 :=
  (Route.bc (Route.split 3 8 3 4 2 1 2 5 3 5 5 (Route.bc part636) (Route.bc part325)))
private theorem part638 : Route 3 8 14 5 17 16 3 :=
  (Route.split 3 8 7 7 2 3 10 7 8 8 3 (Route.bc part635) (Route.bc part637))
private theorem part639 : Route 3 14 15 10 27 6 11 :=
  (Route.split 3 14 7 8 5 5 10 17 3 3 11 (Route.bc part634) (Route.bc part638))
private theorem part640 : Route 6 14 15 19 18 15 21 :=
  (Route.ab (Route.bc (Route.split 14 15 3 3 10 9 6 9 11 10 18 (Route.bc (Route.ab part639)) (Route.bc (Route.ab part631)))))
private theorem part641 : Route 12 14 15 37 0 32 42 :=
  (Route.ab (Route.bc (Route.split 14 15 6 6 18 19 17 15 21 21 0 (Route.bc (Route.ab part632)) (Route.bc (Route.ab part640)))))
private theorem part642 : Route 6 7 8 5 5 13 15 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 2 3 8 5 7 8 5 (Route.bc (Route.ab part535)) (Route.bc (Route.ab part637)))))
private theorem part643 : Route 7 8 12 10 26 30 0 :=
  (Route.split 7 8 6 6 5 5 13 13 15 15 0 (Route.bc (Route.ab part642)) (Route.bc (Route.ab part642)))
private theorem part644 : Route 4 6 8 2 14 4 10 :=
  (Route.bc (Route.split 4 8 3 3 1 1 7 7 5 5 4 (Route.bc (Route.ab part325)) (Route.bc (Route.ab part325))))
private theorem part645 : Route 6 7 8 5 6 11 16 :=
  (Route.bc (Route.split 6 8 3 4 3 2 2 4 6 10 11 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part644))))
private theorem part646 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part165) (Route.bc part21))
private theorem part647 : Route 2 3 7 1 8 1 2 :=
  (Route.split 2 3 3 4 1 0 3 5 0 1 2 part84 part646)
private theorem part648 : Route 3 4 7 2 4 7 3 :=
  (Route.bc (Route.split 3 7 2 2 1 1 3 1 1 2 7 (Route.bc (Route.ab part553)) (Route.bc (Route.ab part647))))
private theorem part649 : Route 3 7 8 3 8 7 6 :=
  (Route.split 3 7 4 4 1 2 4 4 4 3 6 (Route.bc part533) (Route.bc part648))
private theorem part650 : Route 6 7 8 6 5 14 12 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 3 3 7 7 6 6 5 (Route.bc (Route.ab part649)) (Route.bc (Route.ab part649)))))
private theorem part651 : Route 7 8 12 11 25 28 0 :=
  (Route.split 7 8 6 6 5 6 11 14 16 12 0 (Route.bc (Route.ab part645)) (Route.bc (Route.ab part650)))
private theorem part652 : Route 8 12 14 21 58 0 15 :=
  (Route.split 8 12 7 7 10 11 30 28 0 0 15 (Route.bc (Route.ab part643)) (Route.bc (Route.ab part651)))
private theorem part653 : Route 12 14 16 42 0 30 37 :=
  (Route.split 12 14 8 8 21 21 0 0 15 15 37 (Route.bc (Route.ab part652)) (Route.bc (Route.ab part652)))
private theorem part654 : Route 12 14 31 79 0 62 0 :=
  (Route.split 12 14 15 16 37 42 0 0 32 30 0 part641 part653)
private theorem part655 : Route 12 25 31 141 0 0 0 :=
  (Route.bc (Route.split 12 31 11 14 62 79 0 0 0 0 0 (Route.bc (Route.ab part623)) (Route.bc part654)))
theorem route_12_25_31 : Route 12 25 31 141 0 0 0 := part655
private theorem part656 : Route 1 3 4 0 5 0 2 :=
  (Route.split 1 3 2 2 0 0 3 2 0 0 2 (Route.bc part249) (Route.bc part17))
private theorem part657 : Route 3 3 4 0 2 5 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 0 2 2 2 5 (Route.bc (Route.ab part656)) (Route.bc (Route.ab part63))))
private theorem part658 : Route 3 3 7 1 3 8 3 :=
  (Route.split 3 3 3 4 1 0 1 2 3 5 3 part131 part657)
private theorem part659 : Route 3 7 7 2 7 7 7 :=
  (Route.split 3 7 3 4 1 1 3 4 3 4 7 (Route.bc part658) (Route.bc part533))
private theorem part660 : Route 3 7 13 4 14 12 5 :=
  (Route.split 3 7 6 7 2 2 7 7 5 7 5 (Route.bc part554) part659)
private theorem part661 : Route 3 13 13 8 24 8 9 :=
  (Route.bc (Route.split 3 13 6 7 4 4 10 14 4 5 8 (Route.bc part557) (Route.bc part660)))
private theorem part662 : Route 6 13 13 16 16 17 17 :=
  (Route.ab (Route.bc (Route.split 13 13 3 3 8 8 8 9 9 8 16 (Route.bc (Route.ab part661)) (Route.bc (Route.ab (Route.bc part661))))))
private theorem part663 : Route 3 5 7 1 6 8 5 :=
  (Route.split 3 5 3 4 0 1 4 2 3 5 5 (Route.bc part96) (Route.bc part289))
private theorem part664 : Route 3 7 13 3 14 13 6 :=
  (Route.split 3 7 5 8 1 2 6 8 5 8 6 (Route.bc part663) part535)
private theorem part665 : Route 3 13 14 8 27 10 8 :=
  (Route.split 3 13 7 7 5 3 13 14 4 6 8 (Route.bc part559) (Route.bc part664))
private theorem part666 : Route 3 4 6 2 4 5 3 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 3 2 1 5 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part83))))
private theorem part667 : Route 3 6 7 2 9 6 5 :=
  (Route.split 3 6 3 4 0 2 5 4 3 3 5 (Route.bc part551) (Route.bc part666))
private theorem part668 : Route 3 6 14 4 16 13 3 :=
  (Route.split 3 6 7 7 2 2 7 9 7 6 3 part554 part667)
private theorem part669 : Route 3 13 14 9 26 8 8 :=
  (Route.bc (Route.split 3 14 6 7 4 5 16 10 3 5 8 (Route.bc part668) (Route.bc part573)))
private theorem part670 : Route 6 13 14 17 18 18 16 :=
  (Route.ab (Route.bc (Route.split 13 14 3 3 8 9 10 8 8 8 18 (Route.bc (Route.ab part665)) (Route.bc (Route.ab part669)))))
private theorem part671 : Route 6 13 27 33 34 35 0 :=
  (Route.split 6 13 13 14 16 17 16 18 17 18 0 part662 part670)
private theorem part672 : Route 3 13 27 17 50 16 0 :=
  (Route.split 3 13 13 14 8 9 24 26 8 8 0 part661 part669)
private theorem part673 : Route 6 13 27 34 33 32 0 :=
  (Route.ab (Route.bc (Route.split 13 27 3 3 17 17 16 16 0 0 33 (Route.bc (Route.ab part672)) (Route.bc (Route.ab part672)))))
private theorem part674 : Route 12 13 27 67 0 67 0 :=
  (Route.ab (Route.bc (Route.split 13 27 6 6 33 34 35 32 0 0 0 (Route.bc (Route.ab part671)) (Route.bc (Route.ab part673)))))
private theorem part675 : Route 12 26 27 134 0 0 0 :=
  (Route.bc (Route.split 12 27 13 13 67 67 0 0 0 0 0 (Route.bc part674) (Route.bc part674)))
theorem route_12_26_27 : Route 12 26 27 134 0 0 0 := part675
private theorem part676 : Route 3 7 13 4 13 14 4 :=
  (Route.split 3 7 5 8 1 3 5 8 6 8 4 (Route.bc part121) part628)
private theorem part677 : Route 3 8 13 5 11 13 5 :=
  (Route.split 3 8 6 7 2 3 6 5 6 7 5 (Route.bc part556) (Route.bc part572))
private theorem part678 : Route 3 13 15 9 24 9 9 :=
  (Route.split 3 13 7 8 4 5 13 11 4 5 9 (Route.bc part676) (Route.bc part677))
private theorem part679 : Route 6 13 15 18 15 18 18 :=
  (Route.ab (Route.bc (Route.split 13 15 3 3 9 9 9 9 9 9 15 (Route.bc (Route.ab part678)) (Route.bc (Route.ab part678)))))
private theorem part680 : Route 3 6 15 4 13 14 4 :=
  (Route.split 3 6 7 8 2 2 7 6 6 8 4 part362 part556)
private theorem part681 : Route 6 6 15 8 9 28 8 :=
  (Route.ab (Route.bc (Route.split 6 15 3 3 4 4 14 14 4 4 9 (Route.bc (Route.ab part680)) (Route.bc (Route.ab part680)))))
private theorem part682 : Route 6 7 15 10 9 26 9 :=
  (Route.ab (Route.bc (Route.split 7 15 3 3 5 5 14 12 4 5 9 (Route.bc (Route.ab part536)) (Route.bc (Route.ab part577)))))
private theorem part683 : Route 6 13 15 18 18 18 17 :=
  (Route.bc (Route.split 6 15 6 7 8 10 9 9 8 9 18 (Route.bc part681) (Route.bc part682)))
private theorem part684 : Route 6 15 26 36 33 35 0 :=
  (Route.split 6 15 13 13 18 18 15 18 18 17 0 (Route.bc part679) (Route.bc part683))
private theorem part685 : Route 6 15 26 35 38 36 0 :=
  (Route.split 6 15 12 14 17 18 19 19 15 21 0 (Route.bc part516) (Route.bc part632))
private theorem part686 : Route 6 26 30 71 71 0 0 :=
  (Route.split 6 26 15 15 36 35 33 38 0 0 0 (Route.bc part684) (Route.bc part685))
private theorem part687 : Route 12 26 30 142 0 0 0 :=
  (Route.ab (Route.bc (Route.split 26 30 6 6 71 71 0 0 0 0 0 (Route.bc (Route.ab part686)) (Route.bc (Route.ab part686)))))
theorem route_12_26_30 : Route 12 26 30 142 0 0 0 := part687
private theorem part688 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part3) part382)
private theorem part689 : Route 2 2 6 0 6 6 0 :=
  (Route.split 2 2 3 3 0 0 3 3 3 3 0 part21 part21)
private theorem part690 : Route 2 4 6 1 9 5 0 :=
  (Route.bc (Route.split 2 6 2 2 1 0 3 6 0 0 5 (Route.bc part688) (Route.bc part689)))
private theorem part691 : Route 2 4 6 0 10 4 2 :=
  (Route.split 2 4 3 3 0 0 5 5 2 2 2 (Route.bc part63) (Route.bc part63))
private theorem part692 : Route 4 4 6 1 9 9 2 :=
  (Route.bc (Route.split 4 6 2 2 1 0 5 4 0 2 9 (Route.bc (Route.ab part690)) (Route.bc (Route.ab part691))))
private theorem part693 : Route 4 6 8 2 18 4 8 :=
  (Route.split 4 6 4 4 1 1 9 9 2 2 8 (Route.bc part692) (Route.bc part692))
private theorem part694 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part74 part3)
private theorem part695 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc part67) (Route.bc part694)))
private theorem part696 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part694) (Route.bc part694)))
private theorem part697 : Route 2 4 8 1 4 5 3 :=
  (Route.split 2 4 4 4 1 0 2 2 2 3 3 part695 part696)
private theorem part698 : Route 2 4 8 1 4 7 2 :=
  (Route.split 2 4 4 4 1 0 2 2 3 4 2 (Route.bc part695) (Route.bc part696))
private theorem part699 : Route 4 4 8 2 3 12 5 :=
  (Route.ab (Route.bc (Route.split 4 8 2 2 1 1 5 7 3 2 3 (Route.bc (Route.ab part697)) (Route.bc (Route.ab part698)))))
private theorem part700 : Route 4 6 8 3 17 2 8 :=
  (Route.bc (Route.split 4 8 2 4 1 2 5 12 3 5 2 (Route.bc (Route.ab part697)) (Route.bc (Route.ab part699))))
private theorem part701 : Route 6 8 8 5 6 15 16 :=
  (Route.bc (Route.split 6 8 4 4 2 3 4 2 8 8 15 (Route.bc (Route.ab part693)) (Route.bc (Route.ab part700))))
private theorem part702 : Route 6 8 14 9 10 28 11 :=
  (Route.split 6 8 6 8 4 5 4 6 12 16 11 (Route.bc part527) (Route.bc part701))
private theorem part703 : Route 4 4 6 2 7 11 0 :=
  (Route.split 4 4 3 3 1 1 3 4 6 5 0 (Route.bc (Route.ab part314)) (Route.bc (Route.ab part164)))
private theorem part704 : Route 4 4 6 2 7 8 2 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 4 4 1 1 7 (Route.bc (Route.ab part384)) (Route.bc (Route.ab part384)))))
private theorem part705 : Route 4 6 8 4 19 2 5 :=
  (Route.split 4 6 4 4 2 2 11 8 0 2 5 (Route.bc (Route.ab part703)) (Route.bc (Route.ab part704)))
private theorem part706 : Route 4 6 14 6 33 5 3 :=
  (Route.split 4 6 6 8 2 4 14 19 3 2 3 part609 part705)
private theorem part707 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))
private theorem part708 : Route 2 3 8 0 13 2 2 :=
  (Route.split 2 3 4 4 0 0 8 5 0 2 2 part707 part63)
private theorem part709 : Route 2 6 8 1 22 1 4 :=
  (Route.bc (Route.split 2 8 3 3 1 0 9 13 2 2 1 (Route.bc part570) (Route.bc part708)))
private theorem part710 : Route 2 6 14 2 37 2 3 :=
  (Route.split 2 6 6 8 1 1 15 22 1 1 3 part608 part709)
private theorem part711 : Route 4 6 14 4 35 4 6 :=
  (Route.ab (Route.bc (Route.split 6 14 2 2 2 2 2 2 3 3 35 (Route.bc (Route.ab part710)) (Route.bc (Route.ab part710)))))
private theorem part712 : Route 6 8 14 10 9 29 9 :=
  (Route.bc (Route.split 6 14 4 4 6 4 5 4 3 6 29 (Route.bc (Route.ab part706)) (Route.bc (Route.ab part711))))
private theorem part713 : Route 8 12 14 19 57 0 20 :=
  (Route.bc (Route.split 8 14 6 6 9 10 28 29 11 9 0 (Route.bc (Route.ab part702)) (Route.bc (Route.ab part712))))
private theorem part714 : Route 3 8 14 4 16 14 6 :=
  (Route.split 3 8 7 7 2 2 8 8 7 7 6 (Route.bc part535) (Route.bc part535))
private theorem part715 : Route 3 4 8 2 2 10 3 :=
  (Route.split 3 4 4 4 1 1 1 1 5 5 3 (Route.bc part164) (Route.bc part164))
private theorem part716 : Route 3 4 8 1 5 11 3 :=
  (Route.split 3 4 4 4 1 0 1 4 6 5 3 (Route.bc part314) (Route.bc part574))
private theorem part717 : Route 3 8 8 3 7 6 9 :=
  (Route.split 3 8 4 4 2 1 2 5 3 3 9 (Route.bc part715) (Route.bc part716))
private theorem part718 : Route 3 8 14 5 15 15 4 :=
  (Route.split 3 8 6 8 2 3 8 7 6 9 4 (Route.bc part541) (Route.bc part717))
private theorem part719 : Route 6 8 14 9 11 29 10 :=
  (Route.ab (Route.bc (Route.split 8 14 3 3 4 5 14 15 6 4 11 (Route.bc (Route.ab part714)) (Route.bc (Route.ab part718)))))
private theorem part720 : Route 3 6 8 2 18 2 6 :=
  (Route.split 3 6 4 4 1 1 9 9 1 1 6 (Route.bc part512) (Route.bc part512))
private theorem part721 : Route 6 7 8 5 4 15 14 :=
  (Route.bc (Route.split 6 8 3 4 2 3 2 2 6 8 15 (Route.bc (Route.ab part720)) (Route.bc (Route.ab part700))))
private theorem part722 : Route 6 8 14 11 9 26 9 :=
  (Route.split 6 8 7 7 5 6 4 5 14 12 9 (Route.bc part721) (Route.bc part650))
private theorem part723 : Route 8 12 14 20 55 0 19 :=
  (Route.bc (Route.split 8 14 6 6 9 11 29 26 10 9 0 (Route.bc (Route.ab part719)) (Route.bc (Route.ab part722))))
private theorem part724 : Route 8 12 28 39 112 0 0 :=
  (Route.split 8 12 14 14 19 20 57 55 0 0 0 part713 part723)
private theorem part725 : Route 5 6 6 4 12 2 8 :=
  (Route.split 5 6 3 3 2 2 6 6 1 1 8 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part232)))
private theorem part726 : Route 6 6 6 3 3 12 13 :=
  (Route.split 6 6 2 4 1 2 1 2 4 8 13 (Route.bc (Route.ab part608)) (Route.bc (Route.ab part505)))
private theorem part727 : Route 6 6 11 7 5 20 9 :=
  (Route.split 6 6 5 6 4 3 2 3 8 12 9 (Route.bc (Route.ab part725)) part726)
private theorem part728 : Route 3 3 11 1 7 10 3 :=
  (Route.split 3 3 5 6 1 0 3 4 4 6 3 part216 part267)
private theorem part729 : Route 3 4 11 2 3 9 5 :=
  (Route.split 3 4 4 7 1 1 1 2 3 6 5 part314 part315)
private theorem part730 : Route 3 7 11 3 10 8 8 :=
  (Route.bc (Route.split 3 11 3 4 1 2 7 3 3 5 8 (Route.bc part728) (Route.bc part729)))
private theorem part731 : Route 6 7 11 7 6 20 12 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 4 3 12 8 4 8 6 (Route.bc (Route.ab part583)) (Route.bc (Route.ab part730)))))
private theorem part732 : Route 6 11 13 14 11 21 13 :=
  (Route.split 6 11 6 7 7 7 5 6 9 12 13 (Route.bc part727) (Route.bc part731))
private theorem part733 : Route 6 6 12 6 6 24 10 :=
  (Route.split 6 6 6 6 3 3 3 3 12 12 10 part726 part726)
private theorem part734 : Route 3 6 12 3 27 3 5 :=
  (Route.split 3 6 4 8 1 2 9 18 1 2 5 (Route.bc part512) part720)
private theorem part735 : Route 4 6 6 1 13 3 10 :=
  (Route.bc (Route.split 4 6 3 3 0 1 6 7 6 4 3 (Route.bc (Route.ab part319)) (Route.bc (Route.ab part483))))
private theorem part736 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 3 6 2 1 0 (Route.bc part18) (Route.bc part107))
private theorem part737 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part736)) (Route.bc (Route.ab part736)))))
private theorem part738 : Route 2 6 6 1 15 0 5 :=
  (Route.split 2 6 3 3 0 1 9 6 0 0 5 (Route.bc part737) (Route.bc part85))
private theorem part739 : Route 4 6 6 2 14 1 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 0 1 5 4 14 (Route.bc (Route.ab part738)) (Route.bc (Route.ab part608)))))
private theorem part740 : Route 4 6 12 3 27 4 8 :=
  (Route.split 4 6 6 6 1 2 13 14 3 1 8 part735 part739)
private theorem part741 : Route 6 7 12 6 7 24 13 :=
  (Route.bc (Route.split 6 12 3 4 3 3 3 4 5 8 24 (Route.bc (Route.ab part734)) (Route.bc (Route.ab part740))))
private theorem part742 : Route 6 12 13 12 13 23 18 :=
  (Route.split 6 12 6 7 6 6 6 7 10 13 18 (Route.bc part733) (Route.bc part741))
private theorem part743 : Route 6 13 23 26 24 31 9 :=
  (Route.split 6 13 11 12 14 12 11 13 13 18 9 (Route.bc part732) (Route.bc part742))
private theorem part744 : Route 3 5 13 3 8 15 3 :=
  (Route.split 3 5 5 8 1 2 3 5 6 9 3 (Route.bc part273) part530)
private theorem part745 : Route 5 6 13 6 30 5 6 :=
  (Route.bc (Route.split 5 13 3 3 3 3 15 15 3 3 5 (Route.bc (Route.ab part744)) (Route.bc (Route.ab part744))))
private theorem part746 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 2 5 6 3 1 (Route.bc (Route.ab part154)) (Route.bc (Route.ab (Route.bc part122))))
private theorem part747 : Route 3 6 6 0 14 2 9 :=
  (Route.split 3 6 3 3 0 0 7 7 1 1 9 (Route.bc part746) (Route.bc part746))
private theorem part748 : Route 6 6 6 3 3 11 14 :=
  (Route.bc (Route.split 6 6 3 3 0 3 2 1 9 5 11 (Route.bc (Route.ab part747)) (Route.bc (Route.ab part388))))
private theorem part749 : Route 3 6 7 2 17 2 5 :=
  (Route.split 3 6 3 4 0 2 9 8 1 1 5 (Route.bc (Route.ab part746)) (Route.bc part86))
private theorem part750 : Route 6 6 7 4 4 15 10 :=
  (Route.bc (Route.split 6 7 3 3 2 2 2 2 5 5 15 (Route.bc (Route.ab part749)) (Route.bc (Route.ab part749))))
private theorem part751 : Route 6 6 13 7 7 29 7 :=
  (Route.split 6 6 6 7 3 4 3 4 14 15 7 (Route.bc part748) part750)
private theorem part752 : Route 6 11 13 13 12 23 13 :=
  (Route.bc (Route.split 6 13 5 6 6 7 5 7 6 7 23 (Route.bc (Route.ab part745)) (Route.bc part751)))
private theorem part753 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part249)) (Route.bc part21))
private theorem part754 : Route 2 3 6 0 8 1 3 :=
  (Route.split 2 3 3 3 0 0 5 3 0 1 3 part753 part37)
private theorem part755 : Route 3 6 6 1 4 7 7 :=
  (Route.split 3 6 2 4 0 1 1 3 3 4 7 (Route.bc (Route.ab part754)) (Route.bc part483))
private theorem part756 : Route 3 6 7 1 5 8 7 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 4 3 4 8 (Route.bc (Route.ab part538)) (Route.bc part533)))
private theorem part757 : Route 3 6 13 2 9 15 6 :=
  (Route.split 3 6 6 7 1 1 4 5 7 8 6 part755 part756)
private theorem part758 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part163 part163)
private theorem part759 : Route 3 6 8 1 5 11 6 :=
  (Route.bc (Route.split 3 8 2 4 0 1 0 5 3 3 11 (Route.bc (Route.ab part758)) (Route.bc part716)))
private theorem part760 : Route 3 6 13 2 9 17 5 :=
  (Route.split 3 6 5 8 1 1 4 5 6 11 5 (Route.bc part487) part759)
private theorem part761 : Route 6 6 13 4 7 32 11 :=
  (Route.ab (Route.bc (Route.split 6 13 3 3 2 2 15 17 6 5 7 (Route.bc (Route.ab part757)) (Route.bc (Route.ab part760)))))
private theorem part762 : Route 6 12 13 11 14 25 18 :=
  (Route.bc (Route.split 6 13 6 6 7 4 7 7 7 11 25 (Route.bc part751) (Route.bc part761)))
private theorem part763 : Route 6 13 23 24 26 31 12 :=
  (Route.split 6 13 11 12 13 11 12 14 13 18 12 (Route.bc part752) (Route.bc part762))
private theorem part764 : Route 12 13 23 50 0 62 21 :=
  (Route.ab (Route.bc (Route.split 13 23 6 6 26 24 31 31 9 12 0 (Route.bc (Route.ab part743)) (Route.bc (Route.ab part763)))))
private theorem part765 : Route 3 7 11 3 9 10 7 :=
  (Route.split 3 7 5 6 1 2 4 5 5 5 7 (Route.bc part624) (Route.bc part488))
private theorem part766 : Route 3 6 8 3 11 7 3 :=
  (Route.split 3 6 3 5 0 3 4 7 4 3 3 (Route.bc part267) (Route.bc part373))
private theorem part767 : Route 3 8 11 5 15 8 5 :=
  (Route.split 3 8 5 6 2 3 4 11 5 3 5 (Route.bc part571) (Route.bc part766))
private theorem part768 : Route 3 11 15 8 24 12 5 :=
  (Route.split 3 11 7 8 3 5 9 15 7 5 5 (Route.bc part765) (Route.bc part767))
private theorem part769 : Route 6 11 15 16 16 24 10 :=
  (Route.ab (Route.bc (Route.split 11 15 3 3 8 8 12 12 5 5 16 (Route.bc (Route.ab part768)) (Route.bc (Route.ab part768)))))
private theorem part770 : Route 2 6 12 3 27 2 2 :=
  (Route.split 2 6 6 6 2 1 12 15 1 1 2 part385 part608)
private theorem part771 : Route 4 6 12 6 24 4 4 :=
  (Route.ab (Route.bc (Route.split 6 12 2 2 3 3 2 2 2 2 24 (Route.bc (Route.ab part770)) (Route.bc (Route.ab part770)))))
private theorem part772 : Route 6 8 12 9 8 21 12 :=
  (Route.bc (Route.split 6 12 4 4 6 3 4 4 4 8 21 (Route.bc (Route.ab part771)) (Route.bc (Route.ab part740))))
private theorem part773 : Route 6 12 15 15 15 25 15 :=
  (Route.split 6 12 7 8 6 9 7 8 13 12 15 (Route.bc part741) (Route.bc part772))
private theorem part774 : Route 6 15 23 31 31 25 9 :=
  (Route.split 6 15 11 12 16 15 16 15 10 15 9 (Route.bc part769) (Route.bc part773))
private theorem part775 : Route 12 15 23 62 0 50 18 :=
  (Route.ab (Route.bc (Route.split 15 23 6 6 31 31 25 25 9 9 0 (Route.bc (Route.ab part774)) (Route.bc (Route.ab part774)))))
private theorem part776 : Route 12 23 28 112 0 39 0 :=
  (Route.split 12 23 13 15 50 62 0 0 21 18 0 (Route.bc part764) (Route.bc part775))
private theorem part777 : Route 12 28 31 151 0 0 0 :=
  (Route.split 12 28 8 23 39 112 0 0 0 0 0 (Route.bc (Route.ab part724)) (Route.bc part776))
theorem route_12_28_31 : Route 12 28 31 151 0 0 0 := part777
private theorem part778 : Route 6 6 8 4 5 15 12 :=
  (Route.split 6 6 4 4 2 2 3 2 7 8 12 (Route.bc (Route.ab part609)) (Route.bc (Route.ab part505)))
private theorem part779 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part163)) part164)
private theorem part780 : Route 3 6 8 2 4 9 6 :=
  (Route.split 3 6 4 4 1 1 1 3 5 4 6 (Route.bc part779) (Route.bc part483))
private theorem part781 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part122) (Route.bc part122))
private theorem part782 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part347 part82)
private theorem part783 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part782)) (Route.bc part781)))
private theorem part784 : Route 3 6 8 1 5 7 9 :=
  (Route.split 3 6 3 5 0 1 2 3 3 4 9 (Route.bc part781) (Route.bc part783))
private theorem part785 : Route 6 6 8 3 3 16 15 :=
  (Route.ab (Route.bc (Route.split 6 8 3 3 2 1 9 7 6 9 3 (Route.bc (Route.ab part780)) (Route.bc (Route.ab part784)))))
private theorem part786 : Route 6 8 12 7 8 27 12 :=
  (Route.split 6 8 6 6 4 3 5 3 12 15 12 (Route.bc part778) (Route.bc part785))
private theorem part787 : Route 6 8 12 10 8 24 8 :=
  (Route.split 6 8 6 6 5 5 4 4 12 12 8 (Route.bc part619) (Route.bc part619))
private theorem part788 : Route 6 12 16 17 16 20 17 :=
  (Route.split 6 12 8 8 7 10 8 8 12 8 17 (Route.bc part786) (Route.bc part787))
private theorem part789 : Route 3 6 8 2 7 9 5 :=
  (Route.split 3 6 3 5 1 1 3 4 3 6 5 (Route.bc part132) (Route.bc part487))
private theorem part790 : Route 3 6 16 4 14 18 3 :=
  (Route.split 3 6 8 8 2 2 7 7 9 9 3 part789 part789)
private theorem part791 : Route 6 6 16 8 10 33 7 :=
  (Route.ab (Route.bc (Route.split 6 16 3 3 4 4 18 15 3 4 10 (Route.bc (Route.ab part790)) (Route.bc (Route.ab part567)))))
private theorem part792 : Route 6 6 8 4 3 17 12 :=
  (Route.split 6 6 4 4 2 2 2 1 8 9 12 (Route.bc (Route.ab part505)) (Route.bc (Route.ab part739)))
private theorem part793 : Route 6 6 16 8 7 33 8 :=
  (Route.split 6 6 8 8 4 4 4 3 16 17 8 part527 part792)
private theorem part794 : Route 6 12 16 16 17 25 15 :=
  (Route.bc (Route.split 6 16 6 6 8 8 10 7 7 8 25 (Route.bc part791) (Route.bc part793)))
private theorem part795 : Route 12 12 16 33 0 45 32 :=
  (Route.ab (Route.bc (Route.split 12 16 6 6 17 16 20 25 17 15 0 (Route.bc (Route.ab part788)) (Route.bc (Route.ab part794)))))
private theorem part796 : Route 3 4 6 1 2 8 4 :=
  (Route.split 3 4 2 4 0 1 1 1 3 5 4 (Route.bc (Route.ab part646)) (Route.bc part164))
private theorem part797 : Route 3 6 8 2 6 7 7 :=
  (Route.split 3 6 4 4 1 1 4 2 3 4 7 (Route.bc part499) (Route.bc part796))
private theorem part798 : Route 3 6 8 2 4 8 7 :=
  (Route.split 3 6 4 4 1 1 2 2 4 4 7 (Route.bc part796) (Route.bc part796))
private theorem part799 : Route 3 6 16 4 10 15 5 :=
  (Route.split 3 6 8 8 2 2 6 4 7 8 5 part797 part798)
private theorem part800 : Route 3 12 16 8 24 11 9 :=
  (Route.bc (Route.split 3 16 6 6 4 4 14 10 4 5 11 (Route.bc part567) (Route.bc part799)))
private theorem part801 : Route 3 8 12 4 12 12 6 :=
  (Route.split 3 8 6 6 2 2 6 6 6 6 6 (Route.bc part556) (Route.bc part556))
private theorem part802 : Route 3 12 16 8 24 12 8 :=
  (Route.split 3 12 8 8 4 4 12 12 6 6 8 (Route.bc part801) (Route.bc part801))
private theorem part803 : Route 6 12 16 16 16 23 17 :=
  (Route.ab (Route.bc (Route.split 12 16 3 3 8 8 11 12 9 8 16 (Route.bc (Route.ab part800)) (Route.bc (Route.ab part802)))))
private theorem part804 : Route 6 12 16 16 16 24 16 :=
  (Route.ab (Route.bc (Route.split 12 16 3 3 8 8 12 12 8 8 16 (Route.bc (Route.ab part802)) (Route.bc (Route.ab part802)))))
private theorem part805 : Route 12 12 16 32 0 47 33 :=
  (Route.ab (Route.bc (Route.split 12 16 6 6 16 16 23 24 17 16 0 (Route.bc (Route.ab part803)) (Route.bc (Route.ab part804)))))
private theorem part806 : Route 12 12 32 65 0 92 0 :=
  (Route.split 12 12 16 16 33 32 0 0 45 47 0 part795 part805)
private theorem part807 : Route 3 4 17 3 8 20 2 :=
  (Route.split 3 4 6 11 1 2 3 5 7 13 2 part483 part611)
private theorem part808 : Route 4 6 17 6 40 5 4 :=
  (Route.bc (Route.split 4 17 3 3 3 3 20 20 2 2 5 (Route.bc (Route.ab part807)) (Route.bc (Route.ab part807))))
private theorem part809 : Route 6 8 17 12 10 34 8 :=
  (Route.bc (Route.split 6 17 4 4 6 6 5 5 4 4 34 (Route.bc (Route.ab part808)) (Route.bc (Route.ab part808))))
private theorem part810 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part694)) (Route.bc (Route.ab part694))))
private theorem part811 : Route 2 4 6 0 9 6 1 :=
  (Route.split 2 4 2 4 0 0 3 6 2 4 1 (Route.bc (Route.ab part694)) (Route.bc part810))
private theorem part812 : Route 4 4 6 1 8 10 2 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 0 4 6 1 1 8 (Route.bc (Route.ab part384)) (Route.bc (Route.ab part811)))))
private theorem part813 : Route 4 6 8 3 18 4 6 :=
  (Route.split 4 6 4 4 2 1 8 10 2 2 6 (Route.bc (Route.ab part704)) (Route.bc (Route.ab part812)))
private theorem part814 : Route 4 6 9 3 22 4 6 :=
  (Route.split 4 6 4 5 1 2 10 12 2 2 6 (Route.bc (Route.ab part812)) (Route.bc part606))
private theorem part815 : Route 4 6 17 6 40 8 3 :=
  (Route.split 4 6 8 9 3 3 18 22 4 4 3 part813 part814)
private theorem part816 : Route 6 8 17 12 13 34 7 :=
  (Route.bc (Route.split 6 17 4 4 6 6 5 8 4 3 34 (Route.bc (Route.ab part808)) (Route.bc (Route.ab part815))))
private theorem part817 : Route 6 16 17 24 23 22 15 :=
  (Route.bc (Route.split 6 17 8 8 12 12 10 13 8 7 22 (Route.bc part809) (Route.bc part816)))
private theorem part818 : Route 2 2 3 1 2 2 0 :=
  (Route.bc (Route.split 2 3 1 1 0 1 2 0 0 0 2 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part44))))
private theorem part819 : Route 2 3 4 1 4 1 2 :=
  (Route.split 2 3 2 2 0 1 2 2 1 0 2 (Route.bc part165) (Route.bc part818))
private theorem part820 : Route 3 4 4 1 3 4 4 :=
  (Route.split 3 4 2 2 0 1 2 1 2 2 4 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part819)))
private theorem part821 : Route 4 4 6 1 8 9 3 :=
  (Route.split 4 4 3 3 1 0 4 4 4 5 3 (Route.bc (Route.ab part820)) (Route.bc (Route.ab part574)))
private theorem part822 : Route 4 6 8 2 19 5 7 :=
  (Route.split 4 6 4 4 1 1 10 9 2 3 7 (Route.bc (Route.ab part812)) (Route.bc (Route.ab part821)))
private theorem part823 : Route 4 6 17 5 41 9 4 :=
  (Route.split 4 6 8 9 2 3 19 22 5 4 4 part822 part814)
private theorem part824 : Route 6 8 17 11 14 35 8 :=
  (Route.bc (Route.split 6 17 4 4 6 5 5 9 4 4 35 (Route.bc (Route.ab part808)) (Route.bc (Route.ab part823))))
private theorem part825 : Route 6 16 17 23 24 23 16 :=
  (Route.bc (Route.split 6 17 8 8 11 12 14 10 8 8 23 (Route.bc part824) (Route.bc part809)))
private theorem part826 : Route 12 16 17 47 0 45 31 :=
  (Route.ab (Route.bc (Route.split 16 17 6 6 24 23 22 23 15 16 0 (Route.bc (Route.ab part817)) (Route.bc (Route.ab part825)))))
private theorem part827 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part21 part16)
private theorem part828 : Route 2 4 6 0 11 5 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 4 7 1 0 5 (Route.bc part399) (Route.bc (Route.ab part827))))
private theorem part829 : Route 2 6 8 1 19 2 4 :=
  (Route.split 2 6 4 4 0 1 11 8 1 1 4 (Route.bc part828) (Route.bc part384))
private theorem part830 : Route 2 4 6 1 6 5 1 :=
  (Route.split 2 4 3 3 0 1 3 3 3 2 1 (Route.bc part71) (Route.bc part93))
private theorem part831 : Route 2 6 8 2 15 1 4 :=
  (Route.split 2 6 4 4 1 1 6 9 1 0 4 (Route.bc part830) (Route.bc part690))
private theorem part832 : Route 2 8 12 3 34 8 0 :=
  (Route.split 2 8 6 6 1 2 19 15 4 4 0 (Route.bc part829) (Route.bc part831))
private theorem part833 : Route 2 4 12 1 20 10 0 :=
  (Route.split 2 4 6 6 0 1 11 9 5 5 0 part828 part690)
private theorem part834 : Route 2 8 12 2 40 9 0 :=
  (Route.bc (Route.split 2 12 4 4 1 1 20 20 0 0 9 (Route.bc part833) (Route.bc part833)))
private theorem part835 : Route 2 12 16 5 74 0 6 :=
  (Route.split 2 12 8 8 3 2 34 40 0 0 6 (Route.bc part832) (Route.bc part834))
private theorem part836 : Route 4 12 16 10 69 0 12 :=
  (Route.ab (Route.bc (Route.split 12 16 2 2 5 5 0 0 6 6 69 (Route.bc (Route.ab part835)) (Route.bc (Route.ab part835)))))
private theorem part837 : Route 8 12 16 20 59 0 24 :=
  (Route.ab (Route.bc (Route.split 12 16 4 4 10 10 0 0 12 12 59 (Route.bc (Route.ab part836)) (Route.bc (Route.ab part836)))))
private theorem part838 : Route 3 4 8 1 5 9 4 :=
  (Route.split 3 4 4 4 1 0 1 4 5 4 4 (Route.bc part164) part574)
private theorem part839 : Route 3 8 9 3 9 9 7 :=
  (Route.split 3 8 4 5 1 2 5 4 4 5 7 (Route.bc part838) (Route.bc part571))
private theorem part840 : Route 6 8 9 6 6 18 14 :=
  (Route.ab (Route.bc (Route.split 8 9 3 3 3 3 9 9 7 7 6 (Route.bc (Route.ab part839)) (Route.bc (Route.ab part839)))))
private theorem part841 : Route 8 9 12 12 36 28 0 :=
  (Route.split 8 9 6 6 6 6 18 18 14 14 0 (Route.bc (Route.ab part840)) (Route.bc (Route.ab part840)))
private theorem part842 : Route 4 6 9 3 21 3 7 :=
  (Route.split 4 6 3 6 1 2 7 14 1 2 7 (Route.bc (Route.ab part512)) part505)
private theorem part843 : Route 4 9 12 6 42 14 0 :=
  (Route.split 4 9 6 6 3 3 21 21 7 7 0 (Route.bc part842) (Route.bc part842))
private theorem part844 : Route 4 5 6 2 12 8 1 :=
  (Route.split 4 5 3 3 1 1 6 6 4 4 1 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part120)))
private theorem part845 : Route 4 6 9 4 19 3 6 :=
  (Route.split 4 6 4 5 2 2 7 12 2 1 6 (Route.bc part704) (Route.bc part844))
private theorem part846 : Route 4 9 12 7 41 12 0 :=
  (Route.split 4 9 6 6 4 3 19 22 6 6 0 (Route.bc part845) (Route.bc part814))
private theorem part847 : Route 8 9 12 13 35 26 0 :=
  (Route.ab (Route.bc (Route.split 9 12 4 4 6 7 14 12 0 0 35 (Route.bc (Route.ab part843)) (Route.bc (Route.ab part846)))))
private theorem part848 : Route 9 12 16 25 54 0 23 :=
  (Route.split 9 12 8 8 12 13 28 26 0 0 23 (Route.bc (Route.ab part841)) (Route.bc (Route.ab part847)))
private theorem part849 : Route 12 16 17 45 0 47 34 :=
  (Route.split 12 16 8 9 20 25 0 0 24 23 34 (Route.bc (Route.ab part837)) (Route.bc (Route.ab part848)))
private theorem part850 : Route 12 17 32 92 0 65 0 :=
  (Route.split 12 17 16 16 47 45 0 0 31 34 0 (Route.bc part826) (Route.bc part849))
private theorem part851 : Route 12 29 32 157 0 0 0 :=
  (Route.bc (Route.split 12 32 12 17 65 92 0 0 0 0 0 (Route.bc part806) (Route.bc part850)))
theorem route_12_29_32 : Route 12 29 32 157 0 0 0 := part851
private theorem part852 : Route 3 8 15 5 15 15 5 :=
  (Route.split 3 8 6 9 2 3 6 9 6 9 5 (Route.bc part556) part839)
private theorem part853 : Route 3 15 16 10 30 10 10 :=
  (Route.split 3 15 8 8 5 5 15 15 5 5 10 (Route.bc part852) (Route.bc part852))
private theorem part854 : Route 6 15 16 20 20 20 20 :=
  (Route.ab (Route.bc (Route.split 15 16 3 3 10 10 10 10 10 10 20 (Route.bc (Route.ab part853)) (Route.bc (Route.ab part853)))))
private theorem part855 : Route 6 8 15 10 10 30 10 :=
  (Route.ab (Route.bc (Route.split 8 15 3 3 5 5 15 15 5 5 10 (Route.bc (Route.ab part852)) (Route.bc (Route.ab part852)))))
private theorem part856 : Route 4 6 7 1 18 3 9 :=
  (Route.split 4 6 3 4 0 1 9 9 1 2 9 (Route.bc (Route.ab part349)) (Route.bc part692))
private theorem part857 : Route 5 6 7 3 16 2 10 :=
  (Route.bc (Route.split 5 7 3 3 1 2 9 7 5 5 2 (Route.bc (Route.ab part624)) (Route.bc (Route.ab part539))))
private theorem part858 : Route 6 7 9 4 5 19 15 :=
  (Route.split 6 7 4 5 1 3 3 2 9 10 15 (Route.bc (Route.ab part856)) (Route.bc (Route.ab part857)))
private theorem part859 : Route 3 4 4 0 3 5 5 :=
  (Route.split 3 4 2 2 0 0 1 2 3 2 5 (Route.bc (Route.ab part646)) (Route.bc (Route.ab part63)))
private theorem part860 : Route 3 4 8 1 4 10 4 :=
  (Route.split 3 4 4 4 1 0 1 3 5 5 4 (Route.bc part164) part859)
private theorem part861 : Route 3 8 9 3 9 8 8 :=
  (Route.split 3 8 4 5 1 2 4 5 4 4 8 (Route.bc part860) (Route.bc part530))
private theorem part862 : Route 6 8 9 6 6 17 15 :=
  (Route.ab (Route.bc (Route.split 8 9 3 3 3 3 9 8 7 8 6 (Route.bc (Route.ab part839)) (Route.bc (Route.ab part861)))))
private theorem part863 : Route 6 9 15 10 11 30 13 :=
  (Route.split 6 9 7 8 4 6 5 6 15 15 13 (Route.bc part858) (Route.bc part862))
private theorem part864 : Route 6 15 17 20 21 23 20 :=
  (Route.split 6 15 8 9 10 10 10 11 10 13 20 (Route.bc part855) (Route.bc part863))
private theorem part865 : Route 6 15 33 40 41 43 0 :=
  (Route.split 6 15 16 17 20 20 20 21 20 23 0 part854 part864)
private theorem part866 : Route 6 8 16 11 10 32 9 :=
  (Route.split 6 8 7 9 5 6 4 6 14 18 9 (Route.bc part721) part840)
private theorem part867 : Route 2 3 8 0 9 2 3 :=
  (Route.split 2 3 3 5 0 0 3 6 1 1 3 part37 part272)
private theorem part868 : Route 2 3 8 1 8 2 2 :=
  (Route.split 2 3 4 4 1 0 3 5 1 1 2 part93 part646)
private theorem part869 : Route 3 4 8 1 4 8 5 :=
  (Route.bc (Route.split 3 8 2 2 0 1 2 2 3 2 8 (Route.bc (Route.ab part867)) (Route.bc (Route.ab part868))))
private theorem part870 : Route 4 6 8 2 18 3 9 :=
  (Route.bc (Route.split 4 8 3 3 1 1 8 10 5 4 3 (Route.bc (Route.ab part869)) (Route.bc (Route.ab part860))))
private theorem part871 : Route 6 8 8 5 5 15 17 :=
  (Route.bc (Route.split 6 8 4 4 2 3 3 2 9 8 15 (Route.bc (Route.ab part870)) (Route.bc (Route.ab part700))))
private theorem part872 : Route 6 8 16 10 11 33 10 :=
  (Route.split 6 8 8 8 5 5 6 5 16 17 10 (Route.bc part701) (Route.bc part871))
private theorem part873 : Route 6 16 16 21 21 19 22 :=
  (Route.split 6 16 8 8 11 10 10 11 9 10 22 (Route.bc part866) (Route.bc part872))
private theorem part874 : Route 4 6 8 3 19 2 7 :=
  (Route.split 4 6 3 5 1 2 7 12 1 1 7 (Route.bc (Route.ab part512)) (Route.bc part844))
private theorem part875 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part71)) (Route.bc part348))
private theorem part876 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part313)) (Route.bc part124))
private theorem part877 : Route 3 5 8 1 4 6 8 :=
  (Route.split 3 5 4 4 0 1 3 1 3 3 8 (Route.bc part875) (Route.bc part876))
private theorem part878 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part347)) part154)
private theorem part879 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part46)) (Route.bc part878)))
private theorem part880 : Route 3 5 8 1 4 14 3 :=
  (Route.split 3 5 3 5 0 1 1 3 6 8 3 (Route.bc part878) (Route.bc part879))
private theorem part881 : Route 5 6 8 2 20 3 11 :=
  (Route.bc (Route.split 5 8 3 3 1 1 6 14 8 3 3 (Route.bc (Route.ab part877)) (Route.bc (Route.ab part880))))
private theorem part882 : Route 6 8 9 5 5 18 17 :=
  (Route.split 6 8 4 5 3 2 2 3 7 11 17 (Route.bc (Route.ab part874)) (Route.bc (Route.ab part881)))
private theorem part883 : Route 6 9 16 11 11 32 12 :=
  (Route.split 6 9 8 8 5 6 5 6 17 15 12 (Route.bc part882) (Route.bc part862))
private theorem part884 : Route 6 16 17 22 21 21 21 :=
  (Route.split 6 16 8 9 11 11 10 11 9 12 21 (Route.bc part866) (Route.bc part883))
private theorem part885 : Route 6 16 33 43 42 40 0 :=
  (Route.split 6 16 16 17 21 22 21 21 19 21 0 part873 part884)
private theorem part886 : Route 6 31 33 83 83 0 0 :=
  (Route.bc (Route.split 6 33 15 16 40 43 41 42 0 0 0 (Route.bc part865) (Route.bc part885)))
private theorem part887 : Route 12 31 33 166 0 0 0 :=
  (Route.ab (Route.bc (Route.split 31 33 6 6 83 83 0 0 0 0 0 (Route.bc (Route.ab part886)) (Route.bc (Route.ab part886)))))
theorem route_12_31_33 : Route 12 31 33 166 0 0 0 := part887
private theorem part888 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part15) (Route.bc part29))
private theorem part889 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part888)) (Route.bc (Route.ab part163))))
private theorem part890 : Route 3 3 7 0 3 9 4 :=
  (Route.split 3 3 3 4 0 0 2 1 3 6 4 part87 part889)
private theorem part891 : Route 3 6 7 1 15 2 8 :=
  (Route.bc (Route.split 3 7 3 3 0 1 9 6 4 4 2 (Route.bc (Route.ab part890)) (Route.bc (Route.ab part125))))
private theorem part892 : Route 4 6 7 2 14 2 10 :=
  (Route.bc (Route.split 4 7 3 3 1 1 7 7 5 5 2 (Route.bc (Route.ab part432)) (Route.bc (Route.ab part432))))
private theorem part893 : Route 6 7 7 3 4 13 18 :=
  (Route.bc (Route.split 6 7 3 4 1 2 2 2 8 10 13 (Route.bc (Route.ab part891)) (Route.bc (Route.ab part892))))
private theorem part894 : Route 6 7 8 4 4 20 12 :=
  (Route.split 6 7 4 4 2 2 2 2 10 10 12 (Route.bc (Route.ab part892)) (Route.bc (Route.ab part892)))
private theorem part895 : Route 6 7 15 7 8 38 9 :=
  (Route.split 6 7 7 8 3 4 4 4 18 20 9 (Route.bc part893) part894)
private theorem part896 : Route 3 7 7 2 4 7 8 :=
  (Route.bc (Route.split 3 7 2 5 0 2 1 3 3 5 7 (Route.bc (Route.ab part538)) (Route.bc part539)))
private theorem part897 : Route 3 7 7 2 4 5 10 :=
  (Route.bc (Route.split 3 7 3 4 1 1 2 2 4 6 5 (Route.bc part125) (Route.bc part315)))
private theorem part898 : Route 6 7 7 4 2 13 17 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 2 2 8 5 7 10 2 (Route.bc (Route.ab (Route.bc part896))) (Route.bc (Route.ab part897)))))
private theorem part899 : Route 3 6 8 1 21 3 6 :=
  (Route.split 3 6 3 5 0 1 9 12 1 2 6 (Route.bc (Route.ab part746)) (Route.bc part90))
private theorem part900 : Route 6 7 8 4 5 18 13 :=
  (Route.bc (Route.split 6 8 3 4 1 3 3 2 6 7 18 (Route.bc (Route.ab part899)) (Route.bc (Route.ab part874))))
private theorem part901 : Route 6 7 15 8 7 35 9 :=
  (Route.split 6 7 7 8 4 4 2 5 17 18 9 (Route.bc part898) part900)
private theorem part902 : Route 7 12 15 15 73 0 18 :=
  (Route.bc (Route.split 7 15 6 6 7 8 38 35 9 9 0 (Route.bc (Route.ab part895)) (Route.bc (Route.ab part901))))
private theorem part903 : Route 3 4 7 1 2 8 5 :=
  (Route.bc (Route.split 3 7 2 2 0 1 1 1 3 2 8 (Route.bc (Route.ab part538)) (Route.bc (Route.ab part647))))
private theorem part904 : Route 3 7 8 2 6 9 7 :=
  (Route.split 3 7 4 4 1 1 4 2 4 5 7 (Route.bc part533) (Route.bc part903))
private theorem part905 : Route 6 7 8 4 4 19 13 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 2 2 9 10 7 6 4 (Route.bc (Route.ab part904)) (Route.bc (Route.ab part633)))))
private theorem part906 : Route 7 8 12 8 39 25 0 :=
  (Route.split 7 8 6 6 4 4 20 19 12 13 0 (Route.bc (Route.ab part894)) (Route.bc (Route.ab part905)))
private theorem part907 : Route 4 6 7 2 16 3 8 :=
  (Route.bc (Route.split 4 7 3 3 1 1 8 8 4 4 3 (Route.bc (Route.ab part533)) (Route.bc (Route.ab part533))))
private theorem part908 : Route 3 4 7 2 3 4 5 :=
  (Route.split 3 4 3 4 1 1 2 1 1 3 5 (Route.bc part227) part314)
private theorem part909 : Route 4 6 7 3 12 2 9 :=
  (Route.bc (Route.split 4 7 3 3 2 1 4 8 5 4 2 (Route.bc (Route.ab part908)) (Route.bc (Route.ab part533))))
private theorem part910 : Route 4 7 12 5 28 17 0 :=
  (Route.split 4 7 6 6 2 3 16 12 8 9 0 (Route.bc part907) (Route.bc part909))
private theorem part911 : Route 7 8 12 10 34 23 0 :=
  (Route.bc (Route.split 7 12 4 4 5 5 17 17 0 0 23 (Route.bc (Route.ab part910)) (Route.bc (Route.ab part910))))
private theorem part912 : Route 7 12 16 18 73 0 15 :=
  (Route.split 7 12 8 8 8 10 39 34 0 0 15 (Route.bc part906) (Route.bc part911))
private theorem part913 : Route 7 12 31 33 146 0 0 :=
  (Route.split 7 12 15 16 15 18 73 73 0 0 0 part902 part912)
private theorem part914 : Route 12 14 31 66 0 113 0 :=
  (Route.bc (Route.split 12 31 7 7 33 33 0 0 0 0 113 (Route.bc (Route.ab part913)) (Route.bc (Route.ab part913))))
private theorem part915 : Route 3 4 6 2 6 2 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 3 2 2 2 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part153))))
private theorem part916 : Route 3 6 6 3 9 1 6 :=
  (Route.bc (Route.split 3 6 2 4 1 2 3 6 2 4 1 (Route.bc (Route.ab part153)) (Route.bc part915)))
private theorem part917 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part347)))
private theorem part918 : Route 3 3 6 0 9 9 0 :=
  (Route.split 3 3 3 3 0 0 3 6 6 3 0 (Route.bc (Route.ab part917)) (Route.bc (Route.ab (Route.bc part917))))
private theorem part919 : Route 3 6 6 0 16 1 9 :=
  (Route.split 3 6 3 3 0 0 9 7 0 1 9 (Route.bc part918) (Route.bc part746))
private theorem part920 : Route 3 6 12 3 25 2 6 :=
  (Route.split 3 6 6 6 3 0 9 16 1 1 6 part916 part919)
private theorem part921 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part14 (Route.ab part14))
private theorem part922 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part921) (Route.bc part921)))
private theorem part923 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc part922) (Route.bc part922)))
private theorem part924 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 7 0 0 4 (Route.bc part383) (Route.bc (Route.ab part827))))
private theorem part925 : Route 3 4 6 1 11 7 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 3 4 0 0 11 (Route.bc (Route.ab part923)) (Route.bc (Route.ab part924)))))
private theorem part926 : Route 3 4 6 0 12 6 2 :=
  (Route.split 3 4 3 3 0 0 6 6 3 3 2 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part38)))
private theorem part927 : Route 4 6 6 1 13 2 11 :=
  (Route.split 4 6 3 3 1 0 7 6 0 2 11 (Route.bc (Route.ab part925)) (Route.bc (Route.ab part926)))
private theorem part928 : Route 4 6 12 2 26 4 10 :=
  (Route.split 4 6 6 6 1 1 13 13 2 2 10 part927 part927)
private theorem part929 : Route 6 7 12 5 6 23 16 :=
  (Route.bc (Route.split 6 12 3 4 3 2 2 4 6 10 23 (Route.bc (Route.ab part920)) (Route.bc (Route.ab part928))))
private theorem part930 : Route 6 6 7 4 3 16 10 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 2 2 8 8 5 5 3 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part488)))))
private theorem part931 : Route 6 7 12 8 6 20 12 :=
  (Route.split 6 7 6 6 4 4 3 3 10 10 12 (Route.bc part930) (Route.bc part930))
private theorem part932 : Route 6 12 14 13 12 28 15 :=
  (Route.split 6 12 7 7 5 8 6 6 16 12 15 (Route.bc part929) (Route.bc part931))
private theorem part933 : Route 3 6 14 4 10 16 3 :=
  (Route.split 3 6 7 7 2 2 5 5 8 8 3 part488 part488)
private theorem part934 : Route 3 12 14 8 20 12 6 :=
  (Route.bc (Route.split 3 14 6 6 4 4 10 10 3 3 12 (Route.bc part933) (Route.bc part933)))
private theorem part935 : Route 2 3 6 0 6 2 3 :=
  (Route.split 2 3 3 3 0 0 3 3 1 1 3 part37 part37)
private theorem part936 : Route 2 3 12 1 12 3 2 :=
  (Route.split 2 3 6 6 0 1 6 6 2 1 2 part935 part130)
private theorem part937 : Route 3 4 12 2 6 11 4 :=
  (Route.bc (Route.split 3 12 2 2 1 1 3 3 2 2 11 (Route.bc (Route.ab part936)) (Route.bc (Route.ab part936))))
private theorem part938 : Route 3 6 12 3 9 10 6 :=
  (Route.bc (Route.split 3 12 2 4 1 2 3 6 2 4 10 (Route.bc (Route.ab part936)) (Route.bc part937)))
private theorem part939 : Route 3 8 12 4 12 9 8 :=
  (Route.bc (Route.split 3 12 4 4 2 2 6 6 4 4 9 (Route.bc part937) (Route.bc part937)))
private theorem part940 : Route 3 12 14 7 21 14 6 :=
  (Route.split 3 12 6 8 3 4 9 12 6 8 6 (Route.bc part938) (Route.bc part939))
private theorem part941 : Route 6 12 14 15 13 26 12 :=
  (Route.ab (Route.bc (Route.split 12 14 3 3 8 7 12 14 6 6 13 (Route.bc (Route.ab part934)) (Route.bc (Route.ab part940)))))
private theorem part942 : Route 6 14 24 28 25 27 13 :=
  (Route.split 6 14 12 12 13 15 12 13 15 12 13 (Route.bc part932) (Route.bc part941))
private theorem part943 : Route 6 6 14 6 6 33 9 :=
  (Route.bc (Route.split 6 14 2 4 2 4 2 4 3 6 33 (Route.bc (Route.ab part710)) (Route.bc (Route.ab part711))))
private theorem part944 : Route 6 12 14 12 12 27 18 :=
  (Route.bc (Route.split 6 14 6 6 6 6 6 6 9 9 27 (Route.bc part943) (Route.bc part943)))
private theorem part945 : Route 6 6 6 3 4 10 14 :=
  (Route.ab (Route.bc (Route.split 6 6 2 4 1 2 3 7 5 9 4 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part409)))))
private theorem part946 : Route 2 6 6 1 12 2 4 :=
  (Route.split 2 6 2 4 0 1 4 8 1 1 4 (Route.bc part399) (Route.bc part384))
private theorem part947 : Route 2 6 6 1 12 1 5 :=
  (Route.bc (Route.split 2 6 3 3 0 1 6 6 3 2 1 (Route.bc part935) (Route.bc part130)))
private theorem part948 : Route 4 6 6 2 11 3 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 2 1 4 5 11 (Route.bc (Route.ab part946)) (Route.bc (Route.ab part947)))))
private theorem part949 : Route 6 6 8 4 6 18 9 :=
  (Route.split 6 6 4 4 2 2 3 3 9 9 9 (Route.bc (Route.ab part948)) (Route.bc (Route.ab part948)))
private theorem part950 : Route 6 6 14 7 10 32 6 :=
  (Route.split 6 6 6 8 3 4 4 6 14 18 6 (Route.bc part945) part949)
private theorem part951 : Route 6 12 14 13 16 26 15 :=
  (Route.bc (Route.split 6 14 6 6 7 6 10 6 6 9 26 (Route.bc part950) (Route.bc part943)))
private theorem part952 : Route 6 14 24 25 28 33 14 :=
  (Route.split 6 14 12 12 12 13 12 16 18 15 14 (Route.bc part944) (Route.bc part951))
private theorem part953 : Route 12 14 24 53 0 60 27 :=
  (Route.ab (Route.bc (Route.split 14 24 6 6 28 25 27 33 13 14 0 (Route.bc (Route.ab part942)) (Route.bc (Route.ab part952)))))
private theorem part954 : Route 3 4 6 2 2 5 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 1 2 2 5 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part130))))
private theorem part955 : Route 3 6 9 3 6 10 4 :=
  (Route.split 3 6 4 5 2 1 2 4 4 6 4 (Route.bc part954) (Route.bc part487))
private theorem part956 : Route 3 6 17 4 11 21 3 :=
  (Route.split 3 6 8 9 1 3 5 6 11 10 3 part759 part955)
private theorem part957 : Route 3 12 17 8 22 17 6 :=
  (Route.bc (Route.split 3 17 6 6 4 4 11 11 3 3 17 (Route.bc part956) (Route.bc part956)))
private theorem part958 : Route 3 17 24 16 44 12 9 :=
  (Route.split 3 17 12 12 8 8 22 22 6 6 9 (Route.bc part957) (Route.bc part957))
private theorem part959 : Route 6 17 24 32 28 24 18 :=
  (Route.ab (Route.bc (Route.split 17 24 3 3 16 16 12 12 9 9 28 (Route.bc (Route.ab part958)) (Route.bc (Route.ab part958)))))
private theorem part960 : Route 3 8 11 4 9 10 7 :=
  (Route.split 3 8 5 6 2 2 5 4 4 6 7 (Route.bc part530) (Route.bc part780))
private theorem part961 : Route 3 4 11 1 3 13 5 :=
  (Route.split 3 4 5 6 0 1 2 1 6 7 5 part451 part779)
private theorem part962 : Route 3 5 11 2 9 12 4 :=
  (Route.split 3 5 5 6 1 1 3 6 6 6 4 (Route.bc part273) part112)
private theorem part963 : Route 3 9 11 3 12 11 9 :=
  (Route.bc (Route.split 3 11 4 5 1 2 3 9 5 4 11 (Route.bc part961) (Route.bc part962)))
private theorem part964 : Route 3 11 17 7 21 16 7 :=
  (Route.split 3 11 8 9 4 3 9 12 7 9 7 (Route.bc part960) (Route.bc part963))
private theorem part965 : Route 3 8 11 3 11 9 9 :=
  (Route.split 3 8 4 7 1 2 5 6 3 6 9 (Route.bc part716) (Route.bc part633))
private theorem part966 : Route 3 4 9 1 5 13 3 :=
  (Route.split 3 4 4 5 1 0 1 4 6 7 3 (Route.bc part314) part584)
private theorem part967 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part21) part753)
private theorem part968 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part967))))
private theorem part969 : Route 3 5 7 1 3 7 7 :=
  (Route.split 3 5 3 4 0 1 2 1 3 4 7 (Route.bc part329) (Route.bc part968))
private theorem part970 : Route 3 7 9 2 6 12 6 :=
  (Route.split 3 7 4 5 1 1 3 3 5 7 6 (Route.bc part432) (Route.bc part969))
private theorem part971 : Route 3 9 11 3 11 9 11 :=
  (Route.split 3 9 4 7 1 2 5 6 3 6 11 (Route.bc part966) (Route.bc part970))
private theorem part972 : Route 3 11 17 6 22 20 6 :=
  (Route.split 3 11 8 9 3 3 11 11 9 11 6 (Route.bc part965) (Route.bc part971))
private theorem part973 : Route 6 11 17 13 15 36 13 :=
  (Route.ab (Route.bc (Route.split 11 17 3 3 7 6 16 20 7 6 15 (Route.bc (Route.ab part964)) (Route.bc (Route.ab part972)))))
private theorem part974 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part396) (Route.bc part396)))
private theorem part975 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 1 1 1 2 4 (Route.bc part397) (Route.bc part396)))
private theorem part976 : Route 2 6 8 1 4 7 4 :=
  (Route.split 2 6 4 4 0 1 2 2 4 3 4 (Route.bc part974) (Route.bc part975))
private theorem part977 : Route 4 6 8 2 3 14 8 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 1 1 7 7 4 4 3 (Route.bc (Route.ab part976)) (Route.bc (Route.ab part976)))))
private theorem part978 : Route 6 6 8 3 2 21 12 :=
  (Route.ab (Route.bc (Route.split 6 8 2 4 1 2 7 14 4 8 2 (Route.bc (Route.ab part976)) (Route.bc (Route.ab part977)))))
private theorem part979 : Route 6 8 13 7 6 24 17 :=
  (Route.split 6 8 6 7 3 4 2 4 12 12 17 (Route.bc part978) (Route.bc part894))
private theorem part980 : Route 3 7 9 2 8 11 6 :=
  (Route.split 3 7 4 5 1 1 3 5 5 6 6 (Route.bc part432) (Route.bc part121))
private theorem part981 : Route 3 9 13 5 14 10 8 :=
  (Route.split 3 9 6 7 3 2 6 8 4 6 8 (Route.bc part955) (Route.bc part980))
private theorem part982 : Route 2 3 13 1 15 2 2 :=
  (Route.split 2 3 6 7 1 0 6 9 1 1 2 part130 part538)
private theorem part983 : Route 3 4 13 2 4 14 4 :=
  (Route.bc (Route.split 3 13 2 2 1 1 2 2 2 2 14 (Route.bc (Route.ab part982)) (Route.bc (Route.ab part982))))
private theorem part984 : Route 3 5 7 0 6 9 6 :=
  (Route.split 3 5 3 4 0 0 4 2 3 6 6 (Route.bc part96) (Route.bc part451))
private theorem part985 : Route 3 5 13 1 12 15 5 :=
  (Route.split 3 5 6 7 1 0 6 6 6 9 5 part112 part984)
private theorem part986 : Route 3 9 13 3 16 13 9 :=
  (Route.bc (Route.split 3 13 4 5 2 1 4 12 4 5 13 (Route.bc part983) (Route.bc part985)))
private theorem part987 : Route 6 9 13 8 11 23 17 :=
  (Route.ab (Route.bc (Route.split 9 13 3 3 5 3 10 13 8 9 11 (Route.bc (Route.ab part981)) (Route.bc (Route.ab part986)))))
private theorem part988 : Route 6 13 17 15 17 34 16 :=
  (Route.split 6 13 8 9 7 8 6 11 17 17 16 (Route.bc part979) (Route.bc part987))
private theorem part989 : Route 6 17 24 28 32 29 21 :=
  (Route.split 6 17 11 13 13 15 15 17 13 16 21 (Route.bc part973) (Route.bc part988))
private theorem part990 : Route 12 17 24 60 0 53 39 :=
  (Route.ab (Route.bc (Route.split 17 24 6 6 32 28 24 29 18 21 0 (Route.bc (Route.ab part959)) (Route.bc (Route.ab part989)))))
private theorem part991 : Route 12 24 31 113 0 66 0 :=
  (Route.split 12 24 14 17 53 60 0 0 27 39 0 (Route.bc part953) (Route.bc part990))
private theorem part992 : Route 12 31 38 179 0 0 0 :=
  (Route.split 12 31 14 24 66 113 0 0 0 0 0 (Route.bc part914) (Route.bc part991))
theorem route_12_31_38 : Route 12 31 38 179 0 0 0 := part992
private theorem part993 : Route 6 8 8 6 4 15 15 :=
  (Route.ab (Route.bc (Route.split 8 8 3 3 3 3 6 9 9 6 4 (Route.bc (Route.ab part717)) (Route.bc (Route.ab (Route.bc part717))))))
private theorem part994 : Route 6 8 16 11 10 30 10 :=
  (Route.split 6 8 8 8 5 6 6 4 15 15 10 part701 part993)
private theorem part995 : Route 8 12 16 21 63 0 20 :=
  (Route.bc (Route.split 8 16 6 6 11 10 30 33 10 10 0 (Route.bc (Route.ab part994)) (Route.bc (Route.ab part872))))
private theorem part996 : Route 4 6 8 2 21 2 8 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 1 1 1 1 4 4 21 (Route.bc (Route.ab part709)) (Route.bc (Route.ab part709)))))
private theorem part997 : Route 6 8 8 4 4 16 19 :=
  (Route.split 6 8 4 4 2 2 2 2 8 8 19 (Route.bc (Route.ab part996)) (Route.bc (Route.ab part996)))
private theorem part998 : Route 2 4 6 0 12 6 0 :=
  (Route.split 2 4 3 3 0 0 6 6 3 3 0 (Route.bc part163) (Route.bc part163))
private theorem part999 : Route 4 4 6 1 10 11 0 :=
  (Route.bc (Route.split 4 6 2 2 0 1 6 4 0 0 11 (Route.bc (Route.ab part998)) (Route.bc (Route.ab part924))))
private theorem part1000 : Route 4 6 8 2 19 2 9 :=
  (Route.split 4 6 4 4 1 1 8 11 2 0 9 (Route.bc part812) (Route.bc (Route.ab part999)))
private theorem part1001 : Route 6 8 8 4 4 17 18 :=
  (Route.bc (Route.split 6 8 4 4 2 2 2 2 9 9 17 (Route.bc (Route.ab part1000)) (Route.bc (Route.ab part1000))))
private theorem part1002 : Route 8 8 12 8 33 37 0 :=
  (Route.split 8 8 6 6 4 4 16 17 19 18 0 (Route.bc (Route.ab part997)) (Route.bc (Route.ab part1001)))
private theorem part1003 : Route 2 6 8 2 19 1 3 :=
  (Route.split 2 6 4 4 1 1 11 8 0 1 3 (Route.bc part924) (Route.bc part384))
private theorem part1004 : Route 2 8 12 3 38 7 0 :=
  (Route.split 2 8 6 6 1 2 19 19 4 3 0 (Route.bc part829) (Route.bc part1003))
private theorem part1005 : Route 4 8 12 6 35 14 0 :=
  (Route.ab (Route.bc (Route.split 8 12 2 2 3 3 7 7 0 0 35 (Route.bc (Route.ab part1004)) (Route.bc (Route.ab part1004)))))
private theorem part1006 : Route 8 8 12 12 28 29 0 :=
  (Route.bc (Route.split 8 12 4 4 6 6 14 14 0 0 29 (Route.bc (Route.ab part1005)) (Route.bc (Route.ab part1005))))
private theorem part1007 : Route 8 12 16 20 65 0 21 :=
  (Route.split 8 12 8 8 8 12 37 28 0 0 21 (Route.bc (Route.ab part1002)) (Route.bc part1006))
private theorem part1008 : Route 8 12 32 41 128 0 0 :=
  (Route.split 8 12 16 16 21 20 63 65 0 0 0 part995 part1007)
private theorem part1009 : Route 3 6 15 3 9 17 5 :=
  (Route.split 3 6 7 8 1 2 5 4 8 9 5 part756 part780)
private theorem part1010 : Route 3 7 15 4 12 16 5 :=
  (Route.split 3 7 7 8 2 2 4 8 8 8 5 (Route.bc part896) part535)
private theorem part1011 : Route 3 13 15 7 21 13 10 :=
  (Route.bc (Route.split 3 15 6 7 3 4 9 12 5 5 13 (Route.bc part1009) (Route.bc part1010)))
private theorem part1012 : Route 6 13 15 14 14 26 20 :=
  (Route.ab (Route.bc (Route.split 13 15 3 3 7 7 13 13 10 10 14 (Route.bc (Route.ab part1011)) (Route.bc (Route.ab part1011)))))
private theorem part1013 : Route 6 15 25 29 29 35 11 :=
  (Route.split 6 15 12 13 15 14 15 14 15 20 11 (Route.bc part773) (Route.bc part1012))
private theorem part1014 : Route 12 15 25 58 0 70 22 :=
  (Route.ab (Route.bc (Route.split 15 25 6 6 29 29 35 35 11 11 0 (Route.bc (Route.ab part1013)) (Route.bc (Route.ab part1013)))))
private theorem part1015 : Route 3 6 9 3 5 9 5 :=
  (Route.split 3 6 4 5 1 2 3 2 4 5 5 (Route.bc part483) (Route.bc part141))
private theorem part1016 : Route 3 6 17 5 9 18 3 :=
  (Route.split 3 6 8 9 2 3 4 5 9 9 3 part780 part1015)
private theorem part1017 : Route 3 6 10 2 10 11 5 :=
  (Route.split 3 6 5 5 1 1 4 6 6 5 5 (Route.bc part487) (Route.bc part112))
private theorem part1018 : Route 3 6 17 4 15 19 3 :=
  (Route.split 3 6 7 10 2 2 5 10 8 11 3 part488 part1017)
private theorem part1019 : Route 3 12 17 9 24 14 6 :=
  (Route.bc (Route.split 3 17 6 6 5 4 9 15 3 3 14 (Route.bc part1016) (Route.bc part1018)))
private theorem part1020 : Route 6 12 17 18 15 28 12 :=
  (Route.ab (Route.bc (Route.split 12 17 3 3 9 9 14 14 6 6 15 (Route.bc (Route.ab part1019)) (Route.bc (Route.ab part1019)))))
private theorem part1021 : Route 5 6 8 4 18 3 8 :=
  (Route.bc (Route.split 5 8 3 3 2 2 9 9 4 4 3 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part530))))
private theorem part1022 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part402 part14)
private theorem part1023 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part1022) (Route.bc part1022)))
private theorem part1024 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part1022) (Route.bc part1023)))
private theorem part1025 : Route 1 5 5 0 5 0 4 :=
  (Route.split 1 5 2 3 0 0 2 3 0 0 4 (Route.bc part1023) (Route.bc part1024))
private theorem part1026 : Route 2 5 5 0 5 4 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 4 4 0 5 (Route.bc (Route.ab part1025)) (Route.bc (Route.ab (Route.bc part1025))))))
private theorem part1027 : Route 2 5 9 1 7 7 3 :=
  (Route.split 2 5 4 5 1 0 2 5 3 4 3 (Route.bc part76) part1026)
private theorem part1028 : Route 4 5 9 2 6 14 6 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 7 7 3 3 6 (Route.bc (Route.ab part1027)) (Route.bc (Route.ab part1027)))))
private theorem part1029 : Route 5 6 9 3 21 5 9 :=
  (Route.bc (Route.split 5 9 2 4 1 2 7 14 3 6 5 (Route.bc (Route.ab part1027)) (Route.bc (Route.ab part1028))))
private theorem part1030 : Route 5 6 17 7 39 8 5 :=
  (Route.split 5 6 8 9 4 3 18 21 3 5 5 part1021 part1029)
private theorem part1031 : Route 6 13 17 19 18 27 13 :=
  (Route.bc (Route.split 6 17 5 8 7 12 8 10 5 8 27 (Route.bc (Route.ab part1030)) (Route.bc part809)))
private theorem part1032 : Route 6 17 25 37 33 25 9 :=
  (Route.split 6 17 12 13 18 19 15 18 12 13 9 (Route.bc part1020) (Route.bc part1031))
private theorem part1033 : Route 5 6 8 3 17 4 10 :=
  (Route.bc (Route.split 5 8 3 3 2 1 9 8 4 6 4 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part585))))
private theorem part1034 : Route 6 8 10 6 8 20 14 :=
  (Route.split 6 8 5 5 3 3 4 4 10 10 14 (Route.bc (Route.ab part1033)) (Route.bc (Route.ab part1033)))
private theorem part1035 : Route 4 6 10 3 23 4 7 :=
  (Route.split 4 6 4 6 1 2 9 14 2 2 7 (Route.bc part692) part505)
private theorem part1036 : Route 5 5 6 2 11 11 2 :=
  (Route.split 5 5 3 3 1 1 5 6 6 5 2 (Route.bc (Route.ab part273)) (Route.bc (Route.ab (Route.bc part273))))
private theorem part1037 : Route 5 6 10 4 22 4 9 :=
  (Route.split 5 6 5 5 2 2 11 11 2 2 9 (Route.bc part1036) (Route.bc part1036))
private theorem part1038 : Route 6 9 10 7 8 19 16 :=
  (Route.bc (Route.split 6 10 4 5 3 4 4 4 7 9 19 (Route.bc (Route.ab part1035)) (Route.bc (Route.ab part1037))))
private theorem part1039 : Route 6 10 17 13 16 30 13 :=
  (Route.split 6 10 8 9 6 7 8 8 14 16 13 (Route.bc part1034) (Route.bc part1038))
private theorem part1040 : Route 6 17 25 33 37 33 10 :=
  (Route.split 6 17 10 15 13 20 16 21 13 20 10 (Route.bc part1039) (Route.bc part864))
private theorem part1041 : Route 12 17 25 70 0 58 19 :=
  (Route.ab (Route.bc (Route.split 17 25 6 6 37 33 25 33 9 10 0 (Route.bc (Route.ab part1032)) (Route.bc (Route.ab part1040)))))
private theorem part1042 : Route 12 25 32 128 0 41 0 :=
  (Route.split 12 25 15 17 58 70 0 0 22 19 0 (Route.bc part1014) (Route.bc part1041))
private theorem part1043 : Route 12 32 33 169 0 0 0 :=
  (Route.split 12 32 8 25 41 128 0 0 0 0 0 (Route.bc (Route.ab part1008)) (Route.bc part1042))
theorem route_12_32_33 : Route 12 32 33 169 0 0 0 := part1043
private theorem part1044 : Route 4 4 5 1 8 8 1 :=
  (Route.split 4 4 2 3 0 1 3 5 4 4 1 (Route.bc (Route.ab part696)) (Route.bc (Route.ab (Route.bc part164))))
private theorem part1045 : Route 4 5 8 2 16 2 7 :=
  (Route.split 4 5 4 4 1 1 8 8 1 1 7 (Route.bc part1044) (Route.bc part1044))
private theorem part1046 : Route 2 4 5 0 8 5 1 :=
  (Route.split 2 4 2 3 0 0 3 5 2 3 1 (Route.bc (Route.ab part694)) (Route.bc part646))
private theorem part1047 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part3) (Route.bc part3))
private theorem part1048 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 4 3 1 2 1 (Route.bc (Route.ab part1047)) (Route.bc part93))
private theorem part1049 : Route 4 4 5 1 7 8 2 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 1 5 3 1 1 7 (Route.bc (Route.ab part1046)) (Route.bc (Route.ab part1048)))))
private theorem part1050 : Route 4 5 8 2 15 3 7 :=
  (Route.split 4 5 4 4 1 1 8 7 1 2 7 (Route.bc part1044) (Route.bc part1049))
private theorem part1051 : Route 4 5 16 4 31 5 5 :=
  (Route.split 4 5 8 8 2 2 16 15 2 3 5 part1045 part1050)
private theorem part1052 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part3 part3)
private theorem part1053 : Route 2 4 5 0 7 4 2 :=
  (Route.split 2 4 2 3 0 0 2 5 2 2 2 (Route.bc part1052) (Route.bc part63))
private theorem part1054 : Route 2 5 8 1 14 3 3 :=
  (Route.split 2 5 4 4 1 0 7 7 1 2 3 (Route.bc part1048) (Route.bc part1053))
private theorem part1055 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part14)
private theorem part1056 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part1055)) (Route.bc (Route.ab part1055))))
private theorem part1057 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part1056)) (Route.bc (Route.ab part1056))))
private theorem part1058 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part1057)) (Route.bc (Route.ab part1057))))
private theorem part1059 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 0 1 12 7 0 1 3 (Route.bc part1058) (Route.bc part1048))
private theorem part1060 : Route 2 5 16 2 33 4 2 :=
  (Route.split 2 5 8 8 1 1 14 19 3 1 2 part1054 part1059)
private theorem part1061 : Route 4 5 16 4 31 8 4 :=
  (Route.ab (Route.bc (Route.split 5 16 2 2 2 2 4 4 2 2 31 (Route.bc (Route.ab part1060)) (Route.bc (Route.ab part1060)))))
private theorem part1062 : Route 5 8 16 8 13 27 9 :=
  (Route.bc (Route.split 5 16 4 4 4 4 5 8 5 4 27 (Route.bc (Route.ab part1051)) (Route.bc (Route.ab part1061))))
private theorem part1063 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 0 1 0 1 3 2 1 part70 part67)
private theorem part1064 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part70 part694)
private theorem part1065 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 1 1 1 2 5 (Route.bc part1063) (Route.bc part1064)))
private theorem part1066 : Route 2 7 9 2 8 6 4 :=
  (Route.split 2 7 4 5 1 1 2 6 3 3 4 (Route.bc part1065) (Route.bc part77))
private theorem part1067 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part74 part74)
private theorem part1068 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part1067 part75)
private theorem part1069 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 0 1 0 1 4 3 1 part1067 part10)
private theorem part1070 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 1 1 2 1 7 (Route.bc part1068) (Route.bc part1069)))
private theorem part1071 : Route 2 9 9 2 9 6 6 :=
  (Route.split 2 9 4 5 1 1 2 7 3 3 6 (Route.bc part1070) (Route.bc part1027))
private theorem part1072 : Route 2 9 16 4 17 10 4 :=
  (Route.split 2 9 7 9 2 2 8 9 4 6 4 (Route.bc part1066) part1071)
private theorem part1073 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part163)))
private theorem part1074 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part1073 part164)
private theorem part1075 : Route 3 8 9 3 6 9 8 :=
  (Route.split 3 8 4 5 1 2 1 5 5 4 8 (Route.bc part1074) (Route.bc part530))
private theorem part1076 : Route 3 9 16 6 15 15 6 :=
  (Route.split 3 9 8 8 3 3 9 6 7 8 6 (Route.bc part839) (Route.bc part1075))
private theorem part1077 : Route 5 9 16 10 11 25 10 :=
  (Route.ab (Route.bc (Route.split 9 16 2 3 4 6 10 15 4 6 11 (Route.bc (Route.ab part1072)) (Route.bc (Route.ab part1076)))))
private theorem part1078 : Route 5 16 17 18 24 19 17 :=
  (Route.split 5 16 8 9 8 10 13 11 9 10 17 (Route.bc part1062) (Route.bc part1077))
private theorem part1079 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 0 1 2 0 1 1 2 (Route.bc part165) (Route.bc part45))
private theorem part1080 : Route 2 4 5 1 3 4 2 :=
  (Route.split 2 4 2 3 0 1 1 2 2 2 2 (Route.bc part694) (Route.bc part1079))
private theorem part1081 : Route 4 5 5 2 8 2 7 :=
  (Route.bc (Route.split 4 5 2 3 1 1 4 4 2 5 2 (Route.bc (Route.ab part1080)) (Route.bc (Route.ab part39))))
private theorem part1082 : Route 4 5 9 3 16 3 6 :=
  (Route.split 4 5 4 5 1 2 8 8 1 2 6 (Route.bc part1044) part1081)
private theorem part1083 : Route 4 5 17 5 32 5 4 :=
  (Route.split 4 5 8 9 2 3 16 16 2 3 4 part1045 part1082)
private theorem part1084 : Route 2 5 5 1 10 1 3 :=
  (Route.bc (Route.split 2 5 2 3 1 0 3 7 1 2 1 (Route.bc (Route.ab part10)) (Route.bc part20)))
private theorem part1085 : Route 2 3 5 0 7 1 3 :=
  (Route.split 2 3 2 3 0 0 3 4 0 1 3 (Route.bc part21) part251)
private theorem part1086 : Route 2 5 5 0 11 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 7 2 3 1 (Route.bc (Route.ab part75)) (Route.bc part1085)))
private theorem part1087 : Route 4 5 5 1 10 2 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 0 1 1 3 5 10 (Route.bc (Route.ab part1084)) (Route.bc (Route.ab part1086)))))
private theorem part1088 : Route 4 5 9 2 18 3 7 :=
  (Route.split 4 5 4 5 1 1 8 10 1 2 7 (Route.bc part1044) part1087)
private theorem part1089 : Route 4 5 17 4 33 6 5 :=
  (Route.split 4 5 8 9 2 2 15 18 3 3 5 part1050 part1088)
private theorem part1090 : Route 5 8 17 9 11 28 9 :=
  (Route.bc (Route.split 5 17 4 4 5 4 5 6 4 5 28 (Route.bc (Route.ab part1083)) (Route.bc (Route.ab part1089))))
private theorem part1091 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part75) (Route.bc part75)))
private theorem part1092 : Route 2 5 8 1 4 7 3 :=
  (Route.split 2 5 4 4 0 1 2 2 4 3 3 (Route.bc part1091) (Route.bc part76))
private theorem part1093 : Route 2 5 17 2 11 14 2 :=
  (Route.split 2 5 8 9 1 1 4 7 7 7 2 part1092 part1027)
private theorem part1094 : Route 3 5 9 2 5 9 5 :=
  (Route.split 3 5 4 5 1 1 2 3 4 5 5 (Route.bc part120) part273)
private theorem part1095 : Route 3 5 17 4 9 17 3 :=
  (Route.split 3 5 8 9 2 2 4 5 8 9 3 part571 part1094)
private theorem part1096 : Route 5 5 17 6 7 31 5 :=
  (Route.ab (Route.bc (Route.split 5 17 2 3 2 4 14 17 2 3 7 (Route.bc (Route.ab part1093)) (Route.bc (Route.ab part1095)))))
private theorem part1097 : Route 5 9 17 10 13 27 10 :=
  (Route.bc (Route.split 5 17 4 5 4 6 6 7 5 5 27 (Route.bc (Route.ab part1089)) (Route.bc part1096)))
private theorem part1098 : Route 5 17 17 19 24 18 19 :=
  (Route.bc (Route.split 5 17 8 9 9 10 11 13 9 10 18 (Route.bc part1090) (Route.bc part1097)))
private theorem part1099 : Route 5 17 33 37 48 36 0 :=
  (Route.split 5 17 16 17 18 19 24 24 17 19 0 (Route.bc part1078) (Route.bc part1098))
private theorem part1100 : Route 4 5 5 2 9 1 7 :=
  (Route.bc (Route.split 4 5 2 3 1 1 3 6 3 4 1 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part120))))
private theorem part1101 : Route 4 5 9 3 17 2 6 :=
  (Route.split 4 5 4 5 1 2 8 9 1 1 6 (Route.bc part1044) part1100)
private theorem part1102 : Route 4 5 17 5 33 4 4 :=
  (Route.split 4 5 8 9 2 3 16 17 2 2 4 part1045 part1101)
private theorem part1103 : Route 2 5 9 1 17 3 3 :=
  (Route.split 2 5 4 5 0 1 7 10 2 1 3 (Route.bc part1053) part1084)
private theorem part1104 : Route 2 5 17 2 36 4 2 :=
  (Route.split 2 5 8 9 1 1 19 17 1 3 2 part1059 part1103)
private theorem part1105 : Route 4 5 17 4 34 8 4 :=
  (Route.ab (Route.bc (Route.split 5 17 2 2 2 2 4 4 2 2 34 (Route.bc (Route.ab part1104)) (Route.bc (Route.ab part1104)))))
private theorem part1106 : Route 5 8 17 9 12 29 8 :=
  (Route.bc (Route.split 5 17 4 4 5 4 4 8 4 4 29 (Route.bc (Route.ab part1102)) (Route.bc (Route.ab part1105))))
private theorem part1107 : Route 5 8 33 17 25 56 0 :=
  (Route.split 5 8 16 17 8 9 13 12 27 29 0 part1062 part1106)
private theorem part1108 : Route 2 5 9 2 17 2 2 :=
  (Route.split 2 5 4 5 1 1 7 10 1 1 2 (Route.bc part1048) part1084)
private theorem part1109 : Route 4 5 9 4 15 4 4 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 2 2 2 2 2 15 (Route.bc (Route.ab part1108)) (Route.bc (Route.ab part1108)))))
private theorem part1110 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part75)) (Route.bc part272)))
private theorem part1111 : Route 2 5 5 0 10 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 0 3 7 2 2 2 (Route.bc (Route.ab part5)) (Route.bc part20)))
private theorem part1112 : Route 4 5 5 0 10 3 9 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 1 2 5 4 10 (Route.bc (Route.ab part1110)) (Route.bc (Route.ab part1111)))))
private theorem part1113 : Route 4 5 9 1 18 4 8 :=
  (Route.split 4 5 4 5 1 0 8 10 1 3 8 (Route.bc part1044) part1112)
private theorem part1114 : Route 5 8 9 5 8 14 12 :=
  (Route.bc (Route.split 5 9 4 4 4 1 4 4 4 8 14 (Route.bc (Route.ab part1109)) (Route.bc (Route.ab part1113))))
private theorem part1115 : Route 5 8 9 4 7 15 14 :=
  (Route.bc (Route.split 5 9 4 4 1 3 4 3 8 6 15 (Route.bc (Route.ab part1113)) (Route.bc (Route.ab part1082))))
private theorem part1116 : Route 5 9 16 9 15 26 10 :=
  (Route.split 5 9 8 8 5 4 8 7 12 14 10 (Route.bc part1114) (Route.bc part1115))
private theorem part1117 : Route 3 4 9 1 3 10 5 :=
  (Route.split 3 4 4 5 1 0 1 2 4 6 5 part164 part451)
private theorem part1118 : Route 3 9 9 3 8 8 10 :=
  (Route.bc (Route.split 3 9 4 5 1 2 3 5 5 5 8 (Route.bc part1117) (Route.bc part1094)))
private theorem part1119 : Route 5 9 9 5 6 14 16 :=
  (Route.ab (Route.bc (Route.split 9 9 2 3 2 3 6 8 6 10 6 (Route.bc (Route.ab part1071)) (Route.bc (Route.ab part1118)))))
private theorem part1120 : Route 5 9 17 10 14 28 9 :=
  (Route.split 5 9 8 9 5 5 8 6 12 16 9 (Route.bc part1114) (Route.bc part1119))
private theorem part1121 : Route 5 9 33 19 29 54 0 :=
  (Route.split 5 9 16 17 9 10 15 14 26 28 0 part1116 part1120)
private theorem part1122 : Route 5 17 33 36 54 37 0 :=
  (Route.bc (Route.split 5 33 8 9 17 19 25 29 0 0 37 (Route.bc part1107) (Route.bc part1121)))
private theorem part1123 : Route 5 33 34 73 102 0 0 :=
  (Route.split 5 33 17 17 37 36 48 54 0 0 0 (Route.bc part1099) (Route.bc part1122))
private theorem part1124 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part1067)) (Route.bc (Route.ab part1067))))
private theorem part1125 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part402) (Route.bc part402))
private theorem part1126 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part1125)) part21)
private theorem part1127 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part398) (Route.bc (Route.ab part1126)))
private theorem part1128 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part1124)) (Route.bc (Route.ab part1127)))
private theorem part1129 : Route 4 4 8 0 2 14 8 :=
  (Route.split 4 4 4 4 0 0 1 1 7 7 8 part1128 part1128)
private theorem part1130 : Route 4 7 8 1 24 1 13 :=
  (Route.bc (Route.split 4 8 3 4 1 0 10 14 5 8 1 (Route.bc (Route.ab part1074)) (Route.bc (Route.ab part1129))))
private theorem part1131 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 1 0 2 4 1 1 1 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part1047))))
private theorem part1132 : Route 2 4 8 1 14 2 2 :=
  (Route.split 2 4 4 4 0 1 8 6 1 1 2 part1127 part1131)
private theorem part1133 : Route 4 4 8 2 4 13 4 :=
  (Route.bc (Route.split 4 8 2 2 1 1 2 2 2 2 13 (Route.bc (Route.ab part1132)) (Route.bc (Route.ab part1132))))
private theorem part1134 : Route 4 7 8 3 22 3 8 :=
  (Route.bc (Route.split 4 8 3 4 1 2 9 13 4 4 3 (Route.bc (Route.ab part838)) (Route.bc (Route.ab part1133))))
private theorem part1135 : Route 7 8 8 4 4 21 21 :=
  (Route.split 7 8 4 4 1 3 1 3 13 8 21 (Route.bc (Route.ab part1130)) (Route.bc (Route.ab part1134)))
private theorem part1136 : Route 4 7 8 3 22 2 9 :=
  (Route.bc (Route.split 4 8 3 4 1 2 10 12 4 5 2 (Route.bc (Route.ab part860)) (Route.bc (Route.ab part699))))
private theorem part1137 : Route 7 8 8 6 5 17 19 :=
  (Route.split 7 8 4 4 3 3 2 3 9 8 19 (Route.bc (Route.ab part1136)) (Route.bc (Route.ab part1134)))
private theorem part1138 : Route 7 8 16 10 9 38 15 :=
  (Route.split 7 8 8 8 4 6 4 5 21 17 15 part1135 part1137)
private theorem part1139 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part74 part9)
private theorem part1140 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part694 part1139)
private theorem part1141 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part694 part694)
private theorem part1142 : Route 2 4 8 1 12 1 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 6 6 1 2 1 (Route.bc (Route.ab part1140)) (Route.bc (Route.ab part1141))))
private theorem part1143 : Route 2 4 4 0 6 2 3 :=
  (Route.split 2 4 2 2 0 0 3 3 1 1 3 (Route.bc part398) (Route.bc part398))
private theorem part1144 : Route 2 4 8 1 12 3 2 :=
  (Route.split 2 4 4 4 0 1 6 6 2 1 2 part1143 part1131)
private theorem part1145 : Route 4 4 8 2 4 11 5 :=
  (Route.bc (Route.split 4 8 2 2 1 1 1 3 3 2 11 (Route.bc (Route.ab part1142)) (Route.bc (Route.ab part1144))))
private theorem part1146 : Route 4 7 8 3 20 3 9 :=
  (Route.bc (Route.split 4 8 3 4 1 2 9 11 4 5 3 (Route.bc (Route.ab part838)) (Route.bc (Route.ab part1145))))
private theorem part1147 : Route 7 8 8 6 6 17 18 :=
  (Route.bc (Route.split 7 8 4 4 3 3 3 3 9 9 17 (Route.bc (Route.ab part1146)) (Route.bc (Route.ab part1146))))
private theorem part1148 : Route 3 4 8 2 2 8 4 :=
  (Route.bc (Route.split 3 8 2 2 1 1 1 1 2 2 8 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part570))))
private theorem part1149 : Route 3 8 8 3 7 7 8 :=
  (Route.bc (Route.split 3 8 4 4 2 1 2 5 4 4 7 (Route.bc part1148) (Route.bc part838)))
private theorem part1150 : Route 4 8 8 4 6 10 10 :=
  (Route.split 4 8 4 4 2 2 3 3 5 5 10 (Route.bc part699) (Route.bc part699))
private theorem part1151 : Route 7 8 8 7 3 17 18 :=
  (Route.ab (Route.bc (Route.split 8 8 3 4 3 4 7 10 8 10 3 (Route.bc (Route.ab part1149)) (Route.bc (Route.ab part1150)))))
private theorem part1152 : Route 7 8 16 13 9 35 11 :=
  (Route.split 7 8 8 8 6 7 6 3 17 18 11 part1147 (Route.bc part1151))
private theorem part1153 : Route 7 16 16 23 18 25 26 :=
  (Route.bc (Route.split 7 16 8 8 10 13 9 9 15 11 25 (Route.bc part1138) (Route.bc part1152)))
private theorem part1154 : Route 3 4 9 1 6 10 4 :=
  (Route.split 3 4 4 5 0 1 4 2 4 6 4 part574 part120)
private theorem part1155 : Route 3 8 9 2 9 9 9 :=
  (Route.bc (Route.split 3 9 4 4 1 1 3 6 5 4 9 (Route.bc part1117) (Route.bc part1154)))
private theorem part1156 : Route 2 5 8 1 5 5 4 :=
  (Route.bc (Route.split 2 8 2 3 0 1 2 3 2 2 5 (Route.bc part1141) (Route.bc part616)))
private theorem part1157 : Route 2 5 8 2 4 6 2 :=
  (Route.split 2 5 4 4 1 1 2 2 3 3 2 (Route.bc part76) (Route.bc part76))
private theorem part1158 : Route 4 5 8 3 3 11 6 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 2 5 6 4 2 3 (Route.bc (Route.ab part1156)) (Route.bc (Route.ab part1157)))))
private theorem part1159 : Route 4 8 9 5 6 11 9 :=
  (Route.split 4 8 4 5 2 3 3 3 5 6 9 (Route.bc part699) (Route.bc part1158))
private theorem part1160 : Route 7 8 9 7 4 20 18 :=
  (Route.ab (Route.bc (Route.split 8 9 3 4 2 5 9 11 9 9 4 (Route.bc (Route.ab part1155)) (Route.bc (Route.ab part1159)))))
private theorem part1161 : Route 2 4 9 1 12 2 3 :=
  (Route.split 2 4 4 5 0 1 6 6 1 1 3 part810 part11)
private theorem part1162 : Route 4 4 9 2 4 11 6 :=
  (Route.bc (Route.split 4 9 2 2 1 1 2 2 3 3 11 (Route.bc (Route.ab part1161)) (Route.bc (Route.ab part1161))))
private theorem part1163 : Route 4 7 9 3 24 3 9 :=
  (Route.bc (Route.split 4 9 3 4 1 2 13 11 3 6 3 (Route.bc (Route.ab part966)) (Route.bc (Route.ab part1162))))
private theorem part1164 : Route 7 8 9 6 6 21 18 :=
  (Route.bc (Route.split 7 9 4 4 3 3 3 3 9 9 21 (Route.bc (Route.ab part1163)) (Route.bc (Route.ab part1163))))
private theorem part1165 : Route 7 9 16 13 10 36 14 :=
  (Route.split 7 9 8 8 7 6 4 6 18 18 14 (Route.bc part1160) (Route.bc part1164))
private theorem part1166 : Route 7 16 18 26 20 28 23 :=
  (Route.split 7 16 9 9 13 13 10 10 14 14 23 (Route.bc part1165) (Route.bc part1165))
private theorem part1167 : Route 7 16 34 49 38 53 0 :=
  (Route.split 7 16 16 18 23 26 18 20 25 28 0 part1153 part1166)
private theorem part1168 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70)))
private theorem part1169 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part1168)) (Route.bc (Route.ab part35)))
private theorem part1170 : Route 4 4 5 1 2 9 5 :=
  (Route.split 4 4 2 3 0 1 1 1 4 5 5 (Route.bc (Route.ab part810)) (Route.bc (Route.ab part1169)))
private theorem part1171 : Route 4 5 7 2 15 9 1 :=
  (Route.split 4 5 3 4 1 1 6 9 4 5 1 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part1170)))
private theorem part1172 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part1126) (Route.bc part1126))
private theorem part1173 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part1172)) (Route.bc (Route.ab part1169)))
private theorem part1174 : Route 4 5 7 1 16 11 1 :=
  (Route.split 4 5 3 4 0 1 6 10 6 5 1 (Route.bc (Route.ab part451)) (Route.bc (Route.ab part1173)))
private theorem part1175 : Route 5 7 8 3 20 2 14 :=
  (Route.split 5 7 4 4 2 1 9 11 1 1 14 (Route.bc (Route.ab part1171)) (Route.bc (Route.ab part1174)))
private theorem part1176 : Route 7 8 9 6 5 23 17 :=
  (Route.split 7 8 4 5 3 3 3 2 9 14 17 (Route.bc (Route.ab part1146)) (Route.bc (Route.ab part1175)))
private theorem part1177 : Route 7 8 17 12 11 41 11 :=
  (Route.split 7 8 8 9 6 6 6 5 18 23 11 (Route.bc part1147) part1176)
private theorem part1178 : Route 4 9 9 4 7 12 12 :=
  (Route.ab (Route.bc (Route.split 9 9 2 2 2 2 6 6 6 6 7 (Route.bc (Route.ab part1071)) (Route.bc (Route.ab part1071)))))
private theorem part1179 : Route 7 9 9 7 4 20 22 :=
  (Route.ab (Route.bc (Route.split 9 9 3 4 3 4 8 12 10 12 4 (Route.bc (Route.ab part1118)) (Route.bc (Route.ab part1178)))))
private theorem part1180 : Route 7 9 17 13 10 40 14 :=
  (Route.split 7 9 8 9 6 7 6 4 18 22 14 (Route.bc part1164) (Route.bc part1179))
private theorem part1181 : Route 7 17 17 25 21 25 28 :=
  (Route.split 7 17 8 9 12 13 11 10 11 14 28 (Route.bc part1177) (Route.bc part1180))
private theorem part1182 : Route 3 8 17 6 13 16 5 :=
  (Route.split 3 8 8 9 3 3 7 6 7 9 5 part1149 part1075)
private theorem part1183 : Route 3 9 9 3 11 8 9 :=
  (Route.bc (Route.split 3 9 4 5 1 2 6 5 4 5 8 (Route.bc part1154) (Route.bc part1094)))
private theorem part1184 : Route 3 9 17 6 17 16 6 :=
  (Route.split 3 9 8 9 3 3 6 11 8 8 6 (Route.bc part1075) part1183)
private theorem part1185 : Route 3 17 17 12 30 10 11 :=
  (Route.bc (Route.split 3 17 8 9 6 6 13 17 5 6 10 (Route.bc part1182) (Route.bc part1184)))
private theorem part1186 : Route 2 2 17 1 2 14 1 :=
  (Route.split 2 2 8 9 1 0 1 1 6 8 1 part1140 part1068)
private theorem part1187 : Route 2 4 17 2 4 13 2 :=
  (Route.bc (Route.split 2 17 2 2 1 1 2 2 1 1 13 (Route.bc part1186) (Route.bc part1186)))
private theorem part1188 : Route 2 8 17 4 8 11 4 :=
  (Route.bc (Route.split 2 17 4 4 2 2 4 4 2 2 11 (Route.bc part1187) (Route.bc part1187)))
private theorem part1189 : Route 2 4 9 1 4 6 3 :=
  (Route.split 2 4 4 5 0 1 2 2 3 3 3 part696 part76)
private theorem part1190 : Route 2 8 9 2 8 5 6 :=
  (Route.bc (Route.split 2 9 4 4 1 1 4 4 3 3 5 (Route.bc part1189) (Route.bc part1189)))
private theorem part1191 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part3 part34)
private theorem part1192 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part5) (Route.bc part1191)))
private theorem part1193 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part1055) (Route.bc part1055)))
private theorem part1194 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part1193) (Route.bc part370))
private theorem part1195 : Route 2 5 5 0 10 3 3 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 3 3 0 10 (Route.bc (Route.ab part1194)) (Route.bc (Route.ab (Route.bc part1194))))))
private theorem part1196 : Route 2 5 9 1 14 6 2 :=
  (Route.split 2 5 4 5 1 0 4 10 3 3 2 (Route.bc part1192) part1195)
private theorem part1197 : Route 2 9 9 2 18 5 5 :=
  (Route.split 2 9 4 5 1 1 4 14 3 2 5 (Route.bc part1189) (Route.bc part1196))
private theorem part1198 : Route 2 9 17 4 26 11 3 :=
  (Route.split 2 9 8 9 2 2 8 18 6 5 3 (Route.bc part1190) part1197)
private theorem part1199 : Route 2 17 17 8 34 7 7 :=
  (Route.split 2 17 8 9 4 4 8 26 4 3 7 (Route.bc part1188) (Route.bc part1198))
private theorem part1200 : Route 4 17 17 16 26 14 14 :=
  (Route.ab (Route.bc (Route.split 17 17 2 2 8 8 7 7 7 7 26 (Route.bc (Route.ab part1199)) (Route.bc (Route.ab part1199)))))
private theorem part1201 : Route 7 17 17 28 14 24 25 :=
  (Route.ab (Route.bc (Route.split 17 17 3 4 12 16 10 14 11 14 14 (Route.bc (Route.ab part1185)) (Route.bc (Route.ab part1200)))))
private theorem part1202 : Route 7 17 34 53 35 49 0 :=
  (Route.split 7 17 17 17 25 28 21 14 25 24 0 part1181 part1201)
private theorem part1203 : Route 7 33 34 102 73 0 0 :=
  (Route.bc (Route.split 7 34 16 17 49 53 38 35 0 0 0 (Route.bc part1167) (Route.bc part1202)))
private theorem part1204 : Route 12 33 34 175 0 0 0 :=
  (Route.ab (Route.bc (Route.split 33 34 5 7 73 102 0 0 0 0 0 (Route.bc (Route.ab part1123)) (Route.bc (Route.ab part1203)))))
theorem route_12_33_34 : Route 12 33 34 175 0 0 0 := part1204

end RectangularH3.SplitRoute26
