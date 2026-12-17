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
private theorem part4 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part5 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part4) (Route.bc part4)))
private theorem part6 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part7 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part8 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part6 part7)
private theorem part9 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part8)
private theorem part10 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part9) (Route.bc part4)))
private theorem part11 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part10)))))
private theorem part12 : Route 2 2 5 1 2 5 0 :=
  (Route.split 2 2 2 3 0 1 1 1 2 3 0 (Route.bc part3) part11)
private theorem part13 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part4)
private theorem part14 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part7)
private theorem part15 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part7 (Route.ab part8))
private theorem part16 : Route 1 1 5 1 1 2 0 :=
  (Route.split 1 1 2 3 0 1 0 1 1 1 0 part14 part15)
private theorem part17 : Route 1 2 5 1 5 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 1 3 2 0 0 1 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part16))))
private theorem part18 : Route 1 3 5 1 8 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 1 3 5 0 0 1 (Route.bc (Route.ab part13)) (Route.bc part17)))
private theorem part19 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4))))
private theorem part20 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part6)
private theorem part21 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part20) (Route.bc part1))
private theorem part22 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part21)
private theorem part23 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part4)) (Route.bc part22))
private theorem part24 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part19) part23)
private theorem part25 : Route 2 3 5 2 7 1 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 1 1 0 0 0 7 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part24)))))
private theorem part26 : Route 2 5 5 3 12 0 0 :=
  (Route.split 2 5 2 3 1 2 5 7 0 0 0 (Route.bc (Route.ab part12)) (Route.bc part25))
private theorem part27 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part2)))
private theorem part28 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part27))
private theorem part29 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part14)
private theorem part30 : Route 1 2 3 0 2 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 1 1 0 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part29))))
private theorem part31 : Route 2 3 3 1 1 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 1 0 1 2 1 1 (Route.bc (Route.ab part30)) (Route.bc part28)))
private theorem part32 : Route 2 3 5 2 2 4 0 :=
  (Route.split 2 3 2 3 1 1 1 1 1 3 0 (Route.bc part28) (Route.bc part31))
private theorem part33 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part13))))
private theorem part34 : Route 1 3 5 0 9 2 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 3 6 0 0 2 (Route.bc (Route.ab part13)) (Route.bc part33)))
private theorem part35 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part34)))))
private theorem part36 : Route 3 3 5 2 2 7 0 :=
  (Route.bc (Route.split 3 5 1 2 1 1 0 2 0 0 7 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part35))))
private theorem part37 : Route 3 5 5 4 11 0 0 :=
  (Route.split 3 5 2 3 2 2 4 7 0 0 0 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part36)))
private theorem part38 : Route 5 5 5 7 0 0 8 :=
  (Route.split 5 5 2 3 3 4 0 0 0 0 8 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part37)))
private theorem part39 : Route 5 5 6 8 0 0 7 :=
  (Route.split 5 5 3 3 4 4 0 0 0 0 7 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part37)))
private theorem part40 : Route 5 5 11 15 0 0 0 :=
  (Route.split 5 5 5 6 7 8 0 0 0 0 0 part38 part39)
theorem route_5_5_11 : Route 5 5 11 15 0 0 0 := part40
private theorem part41 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part42 : Route 2 2 3 1 0 2 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 1 1 (Route.bc (Route.ab part2)) part27)
private theorem part43 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part41)) (Route.bc part42))
private theorem part44 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part45 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part22)) (Route.bc part44))
private theorem part46 : Route 2 3 6 2 3 2 1 :=
  (Route.split 2 3 3 3 1 1 0 3 2 0 1 part43 part45)
private theorem part47 : Route 2 3 6 2 2 2 2 :=
  (Route.split 2 3 3 3 1 1 1 1 1 1 2 part31 part31)
private theorem part48 : Route 2 6 6 4 5 0 3 :=
  (Route.bc (Route.split 2 6 3 3 2 2 3 2 1 2 0 (Route.bc part46) (Route.bc part47)))
private theorem part49 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part4) (Route.bc part5))
private theorem part50 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part29) (Route.bc (Route.ab part4))))
private theorem part51 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part50)) (Route.bc part28)))
private theorem part52 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part51))))
private theorem part53 : Route 3 3 6 2 3 3 3 :=
  (Route.split 3 3 3 3 1 1 1 2 2 1 3 part52 (Route.ab part52))
private theorem part54 : Route 1 2 3 1 3 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 1 0 0 0 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part9))))
private theorem part55 : Route 1 3 3 1 5 0 0 :=
  (Route.split 1 3 1 2 0 1 2 3 0 0 0 (Route.bc (Route.ab part4)) (Route.bc part54))
private theorem part56 : Route 2 3 3 1 5 0 1 :=
  (Route.split 2 3 1 2 0 1 2 3 0 0 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part11)))
private theorem part57 : Route 3 3 3 2 0 1 4 :=
  (Route.split 3 3 1 2 1 1 0 0 0 1 4 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part56)))
private theorem part58 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part4)) (Route.bc part19))
private theorem part59 : Route 3 3 3 1 1 1 5 :=
  (Route.split 3 3 1 2 0 1 0 1 1 0 5 (Route.bc (Route.ab part58)) (Route.bc (Route.ab (Route.bc part56))))
private theorem part60 : Route 3 3 6 3 1 2 3 :=
  (Route.split 3 3 3 3 2 1 0 1 1 1 3 part57 part59)
private theorem part61 : Route 3 6 6 5 4 0 6 :=
  (Route.bc (Route.split 3 6 3 3 2 3 3 1 3 3 0 (Route.bc part53) (Route.bc part60)))
private theorem part62 : Route 5 6 6 9 0 0 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 4 5 0 0 3 6 0 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part61)))))
private theorem part63 : Route 5 6 12 18 0 0 0 :=
  (Route.split 5 6 6 6 9 9 0 0 0 0 0 part62 part62)
theorem route_5_6_12 : Route 5 6 12 18 0 0 0 := part63
private theorem part64 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part65 : Route 1 2 2 0 4 0 0 :=
  (Route.split 1 2 1 1 0 0 2 2 0 0 0 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part64)))
private theorem part66 : Route 2 2 2 0 0 0 4 :=
  (Route.split 2 2 1 1 0 0 0 0 0 0 4 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part65)))
private theorem part67 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part66) part44)
private theorem part68 : Route 2 2 5 2 1 2 0 :=
  (Route.split 2 2 2 3 1 1 0 1 1 1 0 part27 part28)
private theorem part69 : Route 2 4 5 2 9 1 0 :=
  (Route.bc (Route.split 2 5 2 2 0 2 7 2 0 0 1 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part68))))
private theorem part70 : Route 2 5 7 3 17 0 0 :=
  (Route.split 2 5 3 4 1 2 8 9 0 0 0 (Route.bc part35) (Route.bc part69))
private theorem part71 : Route 4 5 7 6 14 0 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 3 3 0 0 0 0 14 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70)))))
private theorem part72 : Route 5 6 7 9 0 11 0 :=
  (Route.bc (Route.split 5 7 2 4 3 6 0 0 0 0 11 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part71))))
private theorem part73 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part3)
private theorem part74 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 1 0 1 1 1 2 1 (Route.bc part28) (Route.bc part73))
private theorem part75 : Route 2 3 7 2 3 6 0 :=
  (Route.split 2 3 3 4 1 1 1 2 3 3 0 (Route.bc part31) part74)
private theorem part76 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part7)))
private theorem part77 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part76)))
private theorem part78 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part77)
private theorem part79 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part78))))
private theorem part80 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 1 (Route.bc part8) (Route.bc part76))
private theorem part81 : Route 2 2 2 1 0 1 2 :=
  (Route.bc (Route.split 2 2 1 1 1 0 0 0 1 1 1 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part2))))
private theorem part82 : Route 2 2 3 1 0 3 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 2 1 (Route.bc (Route.ab part2)) (Route.bc part81))
private theorem part83 : Route 2 3 4 1 1 2 3 :=
  (Route.split 2 3 2 2 0 1 1 0 1 1 3 (Route.bc part79) (Route.bc part82))
private theorem part84 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part27 part3)
private theorem part85 : Route 2 4 4 2 2 1 2 :=
  (Route.bc (Route.split 2 4 2 2 1 1 1 1 1 1 1 (Route.bc part84) (Route.bc part84)))
private theorem part86 : Route 2 4 7 3 3 5 0 :=
  (Route.split 2 4 3 4 1 2 1 2 3 2 0 (Route.bc part83) (Route.bc part85))
private theorem part87 : Route 2 7 7 5 6 0 3 :=
  (Route.split 2 7 3 4 2 3 3 3 0 0 3 (Route.bc part75) (Route.bc part86))
private theorem part88 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part41)) (Route.bc part44))
private theorem part89 : Route 2 3 3 2 3 0 0 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 1 0 0 0 0 3 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part23)))))
private theorem part90 : Route 3 3 3 3 0 0 2 :=
  (Route.split 3 3 1 2 1 2 0 0 0 0 2 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part89)))
private theorem part91 : Route 3 3 5 3 1 5 0 :=
  (Route.split 3 3 2 3 0 3 1 0 3 2 0 (Route.bc (Route.ab part88)) (Route.bc part90))
private theorem part92 : Route 3 3 6 3 1 7 0 :=
  (Route.split 3 3 1 5 0 3 0 1 2 5 0 (Route.bc (Route.ab part49)) part91)
private theorem part93 : Route 3 3 7 3 1 9 0 :=
  (Route.split 3 3 1 6 0 3 0 1 2 7 0 (Route.bc (Route.ab part49)) part92)
private theorem part94 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41))))
private theorem part95 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part94) (Route.bc part44))
private theorem part96 : Route 2 3 5 2 7 0 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 1 0 0 0 0 7 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24)))))
private theorem part97 : Route 3 4 5 3 2 6 0 :=
  (Route.bc (Route.split 3 5 2 2 1 2 2 0 0 0 6 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part96))))
private theorem part98 : Route 3 4 7 3 4 9 0 :=
  (Route.split 3 4 2 5 0 3 2 2 3 6 0 (Route.bc (Route.ab part95)) part97)
private theorem part99 : Route 3 7 7 6 5 0 6 :=
  (Route.split 3 7 3 4 3 3 1 4 0 0 6 (Route.bc part93) (Route.bc part98))
private theorem part100 : Route 5 7 7 11 0 0 9 :=
  (Route.ab (Route.bc (Route.split 7 7 2 3 5 6 0 0 3 6 0 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part99)))))
private theorem part101 : Route 5 7 13 20 0 0 0 :=
  (Route.split 5 7 6 7 9 11 0 0 0 0 0 (Route.bc part72) part100)
theorem route_5_7_13 : Route 5 7 13 20 0 0 0 := part101
private theorem part102 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part4) (Route.bc part10))
private theorem part103 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 0 0 2 1 2 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part102)))))
private theorem part104 : Route 3 3 4 2 1 5 1 :=
  (Route.split 3 3 2 2 1 1 1 0 2 3 1 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part103)))
private theorem part105 : Route 3 4 5 3 8 2 0 :=
  (Route.split 3 4 2 3 1 2 3 5 1 1 0 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part104)))
private theorem part106 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part107 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part106 part3)
private theorem part108 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 1 1 2 1 2 (Route.bc part107) (Route.bc part84)))
private theorem part109 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part44) (Route.bc part42))
private theorem part110 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19))))
private theorem part111 : Route 2 3 4 1 3 0 3 :=
  (Route.split 2 3 2 2 0 1 2 1 0 0 3 (Route.bc part110) (Route.bc part11))
private theorem part112 : Route 3 4 4 2 1 2 5 :=
  (Route.bc (Route.split 3 4 2 2 1 1 1 0 2 3 2 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part111))))
private theorem part113 : Route 4 4 5 3 4 8 0 :=
  (Route.split 4 4 2 3 1 2 2 2 3 5 0 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part112)))
private theorem part114 : Route 4 5 7 6 6 0 5 :=
  (Route.split 4 5 3 4 3 3 2 4 0 0 5 (Route.bc (Route.ab part105)) (Route.bc part113))
private theorem part115 : Route 2 3 5 1 4 5 0 :=
  (Route.split 2 3 2 3 0 1 2 2 2 3 0 (Route.bc (Route.ab part73)) (Route.bc part103))
private theorem part116 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part13) (Route.bc part13)))
private theorem part117 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part14))
private theorem part118 : Route 1 2 5 1 2 2 0 :=
  (Route.split 1 2 2 3 0 1 1 1 1 1 0 part117 part10)
private theorem part119 : Route 1 4 5 1 6 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 1 4 2 0 0 2 (Route.bc part116) (Route.bc part118)))
private theorem part120 : Route 2 4 5 2 5 4 0 :=
  (Route.ab (Route.bc (Route.split 4 5 1 1 1 1 2 2 0 0 5 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part119)))))
private theorem part121 : Route 2 5 7 3 9 0 3 :=
  (Route.split 2 5 3 4 1 2 4 5 0 0 3 (Route.bc part115) (Route.bc part120))
private theorem part122 : Route 4 5 7 6 6 0 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 3 3 0 0 3 3 6 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part121)))))
private theorem part123 : Route 5 7 8 12 0 11 0 :=
  (Route.split 5 7 4 4 6 6 0 0 5 6 0 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part122)))
private theorem part124 : Route 4 4 5 4 2 7 0 :=
  (Route.bc (Route.split 4 5 2 2 2 2 1 1 0 0 7 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part69))))
private theorem part125 : Route 4 5 7 7 4 0 4 :=
  (Route.split 4 5 3 4 3 4 2 2 0 0 4 (Route.bc (Route.ab part105)) (Route.bc part124))
private theorem part126 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part33) (Route.bc part33)))
private theorem part127 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part64 part1)
private theorem part128 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part127) (Route.bc part127)))
private theorem part129 : Route 1 4 4 0 4 0 3 :=
  (Route.split 1 4 2 2 0 0 2 2 0 0 3 (Route.bc part128) (Route.bc part128))
private theorem part130 : Route 2 3 4 2 3 0 1 :=
  (Route.split 2 3 1 3 1 1 0 3 0 0 1 (Route.bc (Route.ab part22)) part45)
private theorem part131 : Route 3 4 4 4 0 1 2 :=
  (Route.bc (Route.split 3 4 2 2 2 2 0 0 1 1 1 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part130))))
private theorem part132 : Route 4 4 4 4 0 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 3 0 4 0 1 3 2 0 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part131)))))
private theorem part133 : Route 4 4 5 4 1 8 0 :=
  (Route.split 4 4 1 4 0 4 0 1 3 5 0 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part132)))
private theorem part134 : Route 4 5 5 4 3 0 8 :=
  (Route.split 4 5 1 4 0 4 2 1 0 0 8 (Route.bc (Route.ab part126)) (Route.bc part133))
private theorem part135 : Route 4 5 6 4 5 0 8 :=
  (Route.split 4 5 1 5 0 4 2 3 0 0 8 (Route.bc (Route.ab part126)) part134)
private theorem part136 : Route 4 5 7 4 7 0 8 :=
  (Route.split 4 5 1 6 0 4 2 5 0 0 8 (Route.bc (Route.ab part126)) part135)
private theorem part137 : Route 5 7 8 11 0 12 0 :=
  (Route.split 5 7 4 4 7 4 0 0 4 8 0 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part136)))
private theorem part138 : Route 5 8 14 23 0 0 0 :=
  (Route.split 5 8 7 7 12 11 0 0 0 0 0 (Route.bc part123) (Route.bc part137))
theorem route_5_8_14 : Route 5 8 14 23 0 0 0 := part138
private theorem part139 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part35))))
private theorem part140 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part49)) (Route.bc (Route.ab (Route.bc part49))))))
private theorem part141 : Route 3 3 5 3 2 4 0 :=
  (Route.split 3 3 2 3 0 3 2 0 2 2 0 (Route.bc (Route.ab part140)) (Route.bc part90))
private theorem part142 : Route 3 5 6 4 12 0 1 :=
  (Route.split 3 5 3 3 3 1 4 8 0 0 1 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part139)))
private theorem part143 : Route 3 5 9 5 20 0 0 :=
  (Route.split 3 5 3 6 1 4 8 12 0 0 0 (Route.bc (Route.ab part139)) part142)
private theorem part144 : Route 5 6 9 10 0 15 0 :=
  (Route.bc (Route.split 5 9 3 3 5 5 0 0 0 0 15 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part143))))
private theorem part145 : Route 5 9 9 15 0 0 10 :=
  (Route.split 5 9 3 6 5 10 0 0 0 0 10 (Route.bc (Route.ab part143)) (Route.bc part144))
private theorem part146 : Route 5 9 15 25 0 0 0 :=
  (Route.split 5 9 6 9 10 15 0 0 0 0 0 (Route.bc part144) part145)
theorem route_5_9_15 : Route 5 9 15 25 0 0 0 := part146
private theorem part147 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part148 : Route 1 1 5 1 1 1 0 :=
  (Route.split 1 1 2 3 0 1 0 1 0 1 0 part147 part15)
private theorem part149 : Route 1 2 5 1 4 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 1 3 0 0 1 (Route.bc part148) (Route.bc (Route.ab part13))))
private theorem part150 : Route 1 3 5 1 7 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 1 3 4 0 0 1 (Route.bc (Route.ab part13)) (Route.bc part149)))
private theorem part151 : Route 1 5 5 1 13 0 1 :=
  (Route.split 1 5 2 3 0 1 6 7 0 0 1 (Route.bc part33) (Route.bc part150))
private theorem part152 : Route 2 3 5 2 3 3 0 :=
  (Route.split 2 3 2 3 1 1 1 2 1 2 0 (Route.bc part28) (Route.bc part51))
private theorem part153 : Route 3 5 5 3 11 0 2 :=
  (Route.split 3 5 2 3 2 1 3 8 0 0 2 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part139)))
private theorem part154 : Route 4 5 5 4 10 0 3 :=
  (Route.ab (Route.bc (Route.split 5 5 1 3 1 3 0 0 1 2 10 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part153)))))
private theorem part155 : Route 2 4 5 2 5 3 0 :=
  (Route.split 2 4 2 3 1 1 2 3 1 2 0 (Route.bc (Route.ab part84)) (Route.bc part109))
private theorem part156 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34)))))
private theorem part157 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part156))))
private theorem part158 : Route 4 5 5 3 11 0 4 :=
  (Route.split 4 5 2 3 2 1 3 8 0 0 4 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part157)))
private theorem part159 : Route 4 5 10 7 21 0 0 :=
  (Route.split 4 5 5 5 4 3 10 11 0 0 0 part154 part158)
private theorem part160 : Route 5 8 10 14 0 14 0 :=
  (Route.bc (Route.split 5 10 4 4 7 7 0 0 0 0 14 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part159))))
private theorem part161 : Route 5 10 16 28 0 0 0 :=
  (Route.split 5 10 8 8 14 14 0 0 0 0 0 (Route.bc part160) (Route.bc part160))
theorem route_5_10_16 : Route 5 10 16 28 0 0 0 := part161
private theorem part162 : Route 1 5 6 1 16 0 1 :=
  (Route.split 1 5 3 3 0 1 9 7 0 0 1 (Route.bc part34) (Route.bc part150))
private theorem part163 : Route 1 5 11 2 29 0 0 :=
  (Route.split 1 5 5 6 1 1 13 16 0 0 0 part151 part162)
private theorem part164 : Route 2 5 11 4 27 0 0 :=
  (Route.ab (Route.bc (Route.split 5 11 1 1 2 2 0 0 0 0 27 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part163)))))
private theorem part165 : Route 4 5 11 8 23 0 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 4 4 0 0 0 0 23 (Route.bc (Route.ab part164)) (Route.bc (Route.ab part164)))))
private theorem part166 : Route 3 4 5 3 4 5 0 :=
  (Route.ab (Route.bc (Route.split 4 5 1 2 1 2 2 3 0 0 4 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part155)))))
private theorem part167 : Route 4 5 6 4 13 0 3 :=
  (Route.split 4 5 3 3 3 1 5 8 0 0 3 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part157)))
private theorem part168 : Route 4 5 11 7 24 0 0 :=
  (Route.split 4 5 5 6 3 4 11 13 0 0 0 part158 part167)
private theorem part169 : Route 5 8 11 15 0 16 0 :=
  (Route.bc (Route.split 5 11 4 4 8 7 0 0 0 0 16 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part168))))
private theorem part170 : Route 5 5 5 4 0 5 10 :=
  (Route.split 5 5 1 4 1 3 0 0 1 4 10 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part158)))
private theorem part171 : Route 2 3 5 1 8 3 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 1 2 1 0 0 8 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part18)))))
private theorem part172 : Route 3 5 5 2 7 0 7 :=
  (Route.split 3 5 2 3 1 1 3 4 0 0 7 (Route.bc (Route.ab part171)) (Route.bc part139))
private theorem part173 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 1 0 1 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part50)))))
private theorem part174 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 0 1 2 0 1 1 2 (Route.bc part173) (Route.bc part42))
private theorem part175 : Route 2 3 5 1 2 3 2 :=
  (Route.split 2 3 1 4 0 1 0 2 1 2 2 (Route.bc (Route.ab part41)) part174)
private theorem part176 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part5) (Route.bc part5))
private theorem part177 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part109))))
private theorem part178 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part23)) part177)
private theorem part179 : Route 3 5 5 3 6 0 5 :=
  (Route.bc (Route.split 3 5 2 3 1 2 3 3 2 3 0 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part178))))
private theorem part180 : Route 5 5 6 5 0 12 4 :=
  (Route.split 5 5 3 3 2 3 0 0 7 5 4 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part179)))
private theorem part181 : Route 5 5 11 9 0 22 0 :=
  (Route.split 5 5 5 6 4 5 0 0 10 12 0 (Route.bc part170) part180)
private theorem part182 : Route 5 9 11 16 0 15 0 :=
  (Route.bc (Route.split 5 11 4 5 7 9 0 0 0 0 15 (Route.bc (Route.ab part168)) (Route.bc part181)))
private theorem part183 : Route 5 11 17 31 0 0 0 :=
  (Route.split 5 11 8 9 15 16 0 0 0 0 0 (Route.bc part169) (Route.bc part182))
theorem route_5_11_17 : Route 5 11 17 31 0 0 0 := part183
private theorem part184 : Route 2 3 5 1 7 3 0 :=
  (Route.split 2 3 2 3 0 1 4 3 1 2 0 (Route.bc (Route.ab part79)) (Route.bc part45))
private theorem part185 : Route 3 4 5 2 6 6 0 :=
  (Route.bc (Route.split 3 5 2 2 1 1 3 3 0 0 6 (Route.bc (Route.ab part184)) (Route.bc (Route.ab part184))))
private theorem part186 : Route 3 4 5 1 7 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 4 0 0 8 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part156))))
private theorem part187 : Route 4 5 6 3 14 0 5 :=
  (Route.split 4 5 3 3 2 1 6 8 0 0 5 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part186)))
private theorem part188 : Route 5 6 8 7 0 8 10 :=
  (Route.split 5 6 4 4 3 4 0 0 5 3 10 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part167)))
private theorem part189 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part13) (Route.bc part116)))
private theorem part190 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part73)) (Route.bc part45))
private theorem part191 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part190)))))
private theorem part192 : Route 3 5 8 4 11 0 4 :=
  (Route.split 3 5 3 5 1 3 5 6 0 0 4 (Route.bc part191) part179)
private theorem part193 : Route 5 6 8 8 0 7 8 :=
  (Route.bc (Route.split 5 8 3 3 4 4 0 0 4 4 7 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part192))))
private theorem part194 : Route 5 8 12 15 0 18 0 :=
  (Route.split 5 8 6 6 7 8 0 0 10 8 0 (Route.bc part188) (Route.bc part193))
private theorem part195 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 0 1 1 0 1 2 1 part3 part42)
private theorem part196 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part106 part73)
private theorem part197 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 1 1 2 3 (Route.bc part195) (Route.bc part196)))
private theorem part198 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part5) part49)
private theorem part199 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 1 3 0 2 0 1 2 3 3 (Route.bc (Route.ab part198)) (Route.bc part178)))
private theorem part200 : Route 4 5 5 3 6 0 8 :=
  (Route.bc (Route.split 4 5 2 3 1 2 3 3 3 5 0 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part199))))
private theorem part201 : Route 5 5 8 6 0 16 3 :=
  (Route.split 5 5 4 4 3 3 0 0 8 8 3 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part200)))
private theorem part202 : Route 5 5 12 9 0 24 0 :=
  (Route.split 5 5 4 8 3 6 0 0 8 16 0 (Route.bc (Route.ab part200)) part201)
private theorem part203 : Route 5 10 12 18 0 15 0 :=
  (Route.bc (Route.split 5 12 5 5 9 9 0 0 0 0 15 (Route.bc part202) (Route.bc part202)))
private theorem part204 : Route 5 12 18 33 0 0 0 :=
  (Route.split 5 12 8 10 15 18 0 0 0 0 0 (Route.bc part194) (Route.bc part203))
theorem route_5_12_18 : Route 5 12 18 33 0 0 0 := part204
private theorem part205 : Route 5 6 9 8 0 9 9 :=
  (Route.split 5 6 4 5 3 5 0 0 5 4 9 (Route.bc (Route.ab part187)) (Route.bc part180))
private theorem part206 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part94 part107)
private theorem part207 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 0 1 0 1 3 2 1 part94 part84)
private theorem part208 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part206) (Route.bc part207)))
private theorem part209 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58)))))
private theorem part210 : Route 3 3 4 1 0 3 5 :=
  (Route.split 3 3 2 2 0 1 0 0 2 1 5 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part56)))
private theorem part211 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 1 3 0 1 0 1 2 4 3 (Route.bc (Route.ab part176)) (Route.bc part177)))
private theorem part212 : Route 3 4 7 2 1 11 2 :=
  (Route.split 3 4 3 4 1 1 0 1 5 6 2 (Route.bc part210) (Route.bc part211))
private theorem part213 : Route 4 5 7 3 16 0 5 :=
  (Route.bc (Route.split 4 7 2 3 1 2 5 11 3 2 0 (Route.bc (Route.ab part208)) (Route.bc (Route.ab part212))))
private theorem part214 : Route 5 5 7 6 0 13 3 :=
  (Route.split 5 5 3 4 3 3 0 0 5 8 3 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part200)))
private theorem part215 : Route 5 7 9 9 0 8 10 :=
  (Route.split 5 7 4 5 3 6 0 0 5 3 10 (Route.bc (Route.ab part213)) (Route.bc part214))
private theorem part216 : Route 5 9 13 17 0 19 0 :=
  (Route.split 5 9 6 7 8 9 0 0 9 10 0 (Route.bc part205) (Route.bc part215))
private theorem part217 : Route 3 3 5 1 5 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 3 0 0 8 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part171))))
private theorem part218 : Route 3 5 5 2 8 0 7 :=
  (Route.split 3 5 2 3 1 1 3 5 0 0 7 (Route.bc (Route.ab part171)) (Route.bc part217))
private theorem part219 : Route 3 5 10 4 15 0 5 :=
  (Route.split 3 5 5 5 2 2 7 8 0 0 5 part172 part218)
private theorem part220 : Route 3 5 5 2 8 0 6 :=
  (Route.split 3 5 2 3 1 1 3 5 0 0 6 (Route.bc (Route.ab part184)) (Route.bc part191))
private theorem part221 : Route 3 5 10 5 14 0 3 :=
  (Route.split 3 5 5 5 3 2 6 8 0 0 3 part179 part220)
private theorem part222 : Route 5 6 10 9 0 10 8 :=
  (Route.bc (Route.split 5 10 3 3 4 5 0 0 5 3 10 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part221))))
private theorem part223 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33))))
private theorem part224 : Route 2 2 3 1 2 2 0 :=
  (Route.split 2 2 1 2 0 1 1 1 1 1 0 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part27)))
private theorem part225 : Route 2 2 5 1 3 4 0 :=
  (Route.split 2 2 2 3 0 1 1 2 2 2 0 (Route.bc part3) part224)
private theorem part226 : Route 2 4 5 1 10 3 0 :=
  (Route.bc (Route.split 2 5 2 2 0 1 6 4 0 0 3 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part225))))
private theorem part227 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part189)))))
private theorem part228 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part227))))
private theorem part229 : Route 4 5 5 2 8 0 9 :=
  (Route.split 4 5 2 3 1 1 3 5 0 0 9 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part228)))
private theorem part230 : Route 4 5 10 5 14 0 6 :=
  (Route.split 4 5 5 5 3 2 6 8 0 0 6 part200 part229)
private theorem part231 : Route 5 7 10 10 0 9 9 :=
  (Route.bc (Route.split 5 10 3 4 5 5 0 0 3 6 9 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part230))))
private theorem part232 : Route 5 10 13 19 0 17 0 :=
  (Route.split 5 10 6 7 9 10 0 0 8 9 0 (Route.bc part222) (Route.bc part231))
private theorem part233 : Route 5 13 19 36 0 0 0 :=
  (Route.split 5 13 9 10 17 19 0 0 0 0 0 (Route.bc part216) (Route.bc part232))
theorem route_5_13_19 : Route 5 13 19 36 0 0 0 := part233
private theorem part234 : Route 3 5 7 2 17 0 4 :=
  (Route.split 3 5 3 4 1 1 7 10 0 0 4 (Route.bc (Route.ab part191)) (Route.bc part228))
private theorem part235 : Route 4 5 7 5 14 0 2 :=
  (Route.split 4 5 2 5 2 3 3 11 0 0 2 (Route.bc (Route.ab part155)) part158)
private theorem part236 : Route 5 7 7 7 0 6 12 :=
  (Route.split 5 7 3 4 2 5 0 0 4 2 12 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part235)))
private theorem part237 : Route 5 7 10 9 0 10 10 :=
  (Route.split 5 7 3 7 2 7 0 0 4 6 10 (Route.bc (Route.ab part234)) part236)
private theorem part238 : Route 5 7 20 19 0 19 0 :=
  (Route.split 5 7 10 10 10 9 0 0 9 10 0 part231 part237)
private theorem part239 : Route 5 14 20 38 0 0 0 :=
  (Route.bc (Route.split 5 20 7 7 19 19 0 0 0 0 0 (Route.bc part238) (Route.bc part238)))
theorem route_5_14_20 : Route 5 14 20 38 0 0 0 := part239
private theorem part240 : Route 2 5 5 2 8 0 3 :=
  (Route.split 2 5 2 3 1 1 3 5 0 0 3 (Route.bc part225) (Route.bc part190))
private theorem part241 : Route 1 2 3 1 2 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 1 0 0 1 (Route.bc part4) (Route.bc part15)))
private theorem part242 : Route 1 3 3 1 3 0 1 :=
  (Route.split 1 3 1 2 0 1 1 2 0 0 1 (Route.bc part4) (Route.bc part241))
private theorem part243 : Route 1 3 5 1 5 2 0 :=
  (Route.split 1 3 2 3 0 1 2 3 1 1 0 (Route.bc part50) (Route.bc part242))
private theorem part244 : Route 1 5 5 1 9 0 2 :=
  (Route.split 1 5 2 3 0 1 4 5 0 0 2 (Route.bc part116) (Route.bc part243))
private theorem part245 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part116) (Route.bc part189))
private theorem part246 : Route 2 5 5 1 9 0 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 1 0 0 0 2 3 9 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part245)))))
private theorem part247 : Route 4 5 5 3 7 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 2 1 0 0 3 5 7 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part246)))))
private theorem part248 : Route 5 5 7 5 0 14 5 :=
  (Route.split 5 5 3 4 2 3 0 0 6 8 5 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part247)))
private theorem part249 : Route 5 5 8 5 0 17 5 :=
  (Route.split 5 5 4 4 3 2 0 0 8 9 5 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part229)))
private theorem part250 : Route 5 5 15 10 0 31 0 :=
  (Route.split 5 5 7 8 5 5 0 0 14 17 0 part248 part249)
private theorem part251 : Route 5 10 15 20 0 21 0 :=
  (Route.bc (Route.split 5 15 5 5 10 10 0 0 0 0 21 (Route.bc part250) (Route.bc part250)))
private theorem part252 : Route 5 7 11 10 0 11 9 :=
  (Route.split 5 7 4 7 3 7 0 0 5 6 9 (Route.bc (Route.ab part213)) part236)
private theorem part253 : Route 2 3 5 1 5 5 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 1 3 2 0 0 5 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part243)))))
private theorem part254 : Route 3 4 5 2 9 4 0 :=
  (Route.bc (Route.split 3 5 2 2 1 1 5 4 0 0 4 (Route.bc (Route.ab part253)) (Route.bc (Route.ab part190))))
private theorem part255 : Route 4 5 6 3 9 0 8 :=
  (Route.split 4 5 3 3 2 1 4 5 0 0 8 (Route.bc (Route.ab part254)) (Route.bc (Route.ab part228)))
private theorem part256 : Route 4 5 11 6 15 0 5 :=
  (Route.split 4 5 5 6 3 3 6 9 0 0 5 part200 part255)
private theorem part257 : Route 4 5 6 2 10 0 9 :=
  (Route.split 4 5 3 3 1 1 5 5 0 0 9 (Route.bc (Route.ab part228)) (Route.bc (Route.ab part228)))
private theorem part258 : Route 4 5 11 5 16 0 6 :=
  (Route.split 4 5 5 6 3 2 6 10 0 0 6 part200 part257)
private theorem part259 : Route 5 8 11 11 0 10 11 :=
  (Route.bc (Route.split 5 11 4 4 6 5 0 0 5 6 10 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part258))))
private theorem part260 : Route 5 11 15 21 0 20 0 :=
  (Route.split 5 11 7 8 10 11 0 0 9 11 0 (Route.bc part252) (Route.bc part259))
private theorem part261 : Route 5 15 21 41 0 0 0 :=
  (Route.split 5 15 10 11 20 21 0 0 0 0 0 (Route.bc part251) (Route.bc part260))
theorem route_5_15_21 : Route 5 15 21 41 0 0 0 := part261
private theorem part262 : Route 3 4 5 2 8 4 0 :=
  (Route.bc (Route.split 3 5 2 2 1 1 4 4 0 0 4 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part190))))
private theorem part263 : Route 3 5 8 3 18 0 3 :=
  (Route.split 3 5 4 4 1 2 10 8 0 0 3 (Route.bc part228) (Route.bc part262))
private theorem part264 : Route 3 5 8 3 19 0 3 :=
  (Route.split 3 5 4 4 2 1 9 10 0 0 3 (Route.bc part254) (Route.bc part228))
private theorem part265 : Route 3 5 16 6 37 0 0 :=
  (Route.split 3 5 8 8 3 3 18 19 0 0 0 part263 part264)
private theorem part266 : Route 5 6 7 4 0 15 8 :=
  (Route.bc (Route.split 5 7 3 3 2 2 0 0 4 4 15 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part234))))
private theorem part267 : Route 5 7 9 6 0 12 13 :=
  (Route.split 5 7 3 6 2 4 0 0 4 8 13 (Route.bc (Route.ab part234)) (Route.bc part266))
private theorem part268 : Route 5 7 19 15 0 22 4 :=
  (Route.split 5 7 9 10 6 9 0 0 12 10 4 part267 part237)
private theorem part269 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part106 part106)
private theorem part270 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 0 1 0 1 4 3 1 part269 part195)
private theorem part271 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part110)) (Route.bc part28))
private theorem part272 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 2 4 0 1 4 5 0 1 1 (Route.bc (Route.ab part110)) part271)
private theorem part273 : Route 2 3 9 1 15 1 1 :=
  (Route.split 2 3 3 6 0 1 6 9 0 1 1 part209 part272)
private theorem part274 : Route 2 5 9 2 22 0 2 :=
  (Route.bc (Route.split 2 9 2 3 1 1 7 15 1 1 0 (Route.bc (Route.ab part270)) (Route.bc part273)))
private theorem part275 : Route 4 5 9 4 20 0 4 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 2 0 0 2 2 20 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part274)))))
private theorem part276 : Route 3 5 5 2 11 0 4 :=
  (Route.split 3 5 2 3 1 1 4 7 0 0 4 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part191)))
private theorem part277 : Route 3 5 9 3 21 0 3 :=
  (Route.split 3 5 4 5 1 2 10 11 0 0 3 (Route.bc part228) part276)
private theorem part278 : Route 5 5 9 5 0 19 5 :=
  (Route.bc (Route.split 5 9 2 3 2 3 0 0 2 3 19 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part277))))
private theorem part279 : Route 5 9 9 9 0 9 15 :=
  (Route.split 5 9 4 5 4 5 0 0 4 5 15 (Route.bc (Route.ab part275)) (Route.bc part278))
private theorem part280 : Route 2 5 5 3 10 0 0 :=
  (Route.split 2 5 2 3 2 1 2 8 0 0 0 (Route.bc (Route.ab part68)) (Route.bc part35))
private theorem part281 : Route 5 5 5 5 0 4 8 :=
  (Route.split 5 5 2 3 3 2 0 0 0 4 8 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part276)))
private theorem part282 : Route 5 5 9 8 0 16 1 :=
  (Route.split 5 5 4 5 3 5 0 0 8 8 1 (Route.bc (Route.ab part200)) (Route.bc part281))
private theorem part283 : Route 5 9 10 13 0 6 11 :=
  (Route.split 5 9 5 5 8 5 0 0 1 5 11 (Route.bc part282) (Route.bc part278))
private theorem part284 : Route 5 9 19 22 0 15 2 :=
  (Route.split 5 9 9 10 9 13 0 0 9 6 2 part279 part283)
private theorem part285 : Route 5 16 19 37 0 0 6 :=
  (Route.bc (Route.split 5 19 7 9 15 22 0 0 4 2 0 (Route.bc part268) (Route.bc part284)))
private theorem part286 : Route 5 16 22 43 0 0 0 :=
  (Route.split 5 16 3 19 6 37 0 0 0 0 0 (Route.bc (Route.ab part265)) part285)
theorem route_5_16_22 : Route 5 16 22 43 0 0 0 := part286
private theorem part287 : Route 5 5 17 10 0 36 0 :=
  (Route.split 5 5 8 9 5 5 0 0 17 19 0 part249 part278)
private theorem part288 : Route 3 5 17 6 40 0 0 :=
  (Route.split 3 5 8 9 3 3 19 21 0 0 0 part264 part277)
private theorem part289 : Route 5 6 17 12 0 34 0 :=
  (Route.bc (Route.split 5 17 3 3 6 6 0 0 0 0 34 (Route.bc (Route.ab part288)) (Route.bc (Route.ab part288))))
private theorem part290 : Route 5 11 17 22 0 24 0 :=
  (Route.bc (Route.split 5 17 5 6 10 12 0 0 0 0 24 (Route.bc part287) (Route.bc part289)))
private theorem part291 : Route 5 12 17 24 0 22 0 :=
  (Route.bc (Route.split 5 17 6 6 12 12 0 0 0 0 22 (Route.bc part289) (Route.bc part289)))
private theorem part292 : Route 5 17 23 46 0 0 0 :=
  (Route.split 5 17 11 12 22 24 0 0 0 0 0 (Route.bc part290) (Route.bc part291))
theorem route_5_17_23 : Route 5 17 23 46 0 0 0 := part292
private theorem part293 : Route 5 6 9 6 0 18 6 :=
  (Route.bc (Route.split 5 9 3 3 3 3 0 0 3 3 18 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part277))))
private theorem part294 : Route 5 9 12 12 0 12 12 :=
  (Route.split 5 9 6 6 6 6 0 0 6 6 12 (Route.bc part293) (Route.bc part293))
private theorem part295 : Route 5 12 18 24 0 24 0 :=
  (Route.split 5 12 9 9 12 12 0 0 12 12 0 (Route.bc part294) (Route.bc part294))
private theorem part296 : Route 5 18 24 48 0 0 0 :=
  (Route.split 5 18 12 12 24 24 0 0 0 0 0 (Route.bc part295) (Route.bc part295))
theorem route_5_18_24 : Route 5 18 24 48 0 0 0 := part296
private theorem part297 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part106)) part44)
private theorem part298 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part297) (Route.bc part297)))
private theorem part299 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part7)) part1)
private theorem part300 : Route 1 1 5 0 3 3 0 :=
  (Route.split 1 1 2 3 0 0 1 2 1 2 0 part1 part299)
private theorem part301 : Route 1 2 5 0 5 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 3 0 0 3 (Route.bc part13) (Route.bc part300)))
private theorem part302 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part299) (Route.bc part4)))
private theorem part303 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part299) (Route.bc part302))
private theorem part304 : Route 1 3 5 0 9 3 0 :=
  (Route.split 1 3 2 3 0 0 4 5 1 2 0 (Route.bc part78) (Route.bc part303))
private theorem part305 : Route 1 5 5 0 14 0 3 :=
  (Route.split 1 5 2 3 0 0 5 9 0 0 3 (Route.bc part301) (Route.bc part304))
private theorem part306 : Route 2 5 5 1 13 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 1 0 0 3 1 13 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part151)))))
private theorem part307 : Route 2 5 9 1 23 0 4 :=
  (Route.split 2 5 4 5 0 1 10 13 0 0 4 (Route.bc part298) part306)
private theorem part308 : Route 4 5 9 3 21 0 6 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 1 0 0 2 4 21 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part307)))))
private theorem part309 : Route 5 7 9 6 0 18 9 :=
  (Route.bc (Route.split 5 9 3 4 3 3 0 0 3 6 18 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part308))))
private theorem part310 : Route 5 9 13 12 0 15 12 :=
  (Route.split 5 9 6 7 6 6 0 0 6 9 12 (Route.bc part293) (Route.bc part309))
private theorem part311 : Route 5 9 25 24 0 27 0 :=
  (Route.split 5 9 12 13 12 12 0 0 12 15 0 part294 part310)
private theorem part312 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part191)))
private theorem part313 : Route 3 5 10 3 24 0 3 :=
  (Route.split 3 5 5 5 2 1 11 13 0 0 3 part276 part312)
private theorem part314 : Route 5 6 10 6 0 21 6 :=
  (Route.bc (Route.split 5 10 3 3 3 3 0 0 3 3 21 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part313))))
private theorem part315 : Route 2 3 5 1 6 4 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 3 0 0 4 (Route.bc (Route.ab part301)) (Route.bc part225)))
private theorem part316 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part147)
private theorem part317 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part316) (Route.bc (Route.ab part29))))
private theorem part318 : Route 1 3 3 0 1 0 3 :=
  (Route.bc (Route.split 1 3 1 2 0 0 0 1 1 2 0 (Route.bc part316) (Route.bc part317)))
private theorem part319 : Route 2 3 3 0 1 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 1 (Route.bc (Route.ab part318)) (Route.bc (Route.ab (Route.bc part318))))))
private theorem part320 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part4) (Route.bc part302))
private theorem part321 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part320)) (Route.bc (Route.ab part45))))
private theorem part322 : Route 3 3 5 1 6 7 0 :=
  (Route.split 3 3 2 3 0 1 3 3 3 4 0 (Route.bc (Route.ab part319)) (Route.bc (Route.ab part321)))
private theorem part323 : Route 3 5 5 2 11 0 5 :=
  (Route.split 3 5 2 3 1 1 4 7 0 0 5 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part322)))
private theorem part324 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part7 (Route.ab part7))
private theorem part325 : Route 1 1 5 1 2 2 0 :=
  (Route.split 1 1 2 3 0 1 1 1 1 1 0 part324 part15)
private theorem part326 : Route 1 2 5 1 5 2 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 2 3 0 0 2 (Route.bc part325) (Route.bc part300)))
private theorem part327 : Route 2 2 5 1 4 5 0 :=
  (Route.bc (Route.split 2 5 1 1 1 0 2 2 0 0 5 (Route.bc (Route.ab part326)) (Route.bc (Route.ab part33))))
private theorem part328 : Route 2 3 5 1 6 5 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 2 4 0 0 5 (Route.bc (Route.ab part33)) (Route.bc part327)))
private theorem part329 : Route 3 5 5 2 12 0 5 :=
  (Route.split 3 5 2 3 1 1 5 7 0 0 5 (Route.bc (Route.ab part328)) (Route.bc (Route.ab part322)))
private theorem part330 : Route 3 5 10 4 23 0 3 :=
  (Route.split 3 5 5 5 2 2 11 12 0 0 3 part323 part329)
private theorem part331 : Route 5 6 10 7 0 20 6 :=
  (Route.bc (Route.split 5 10 3 3 3 4 0 0 3 3 20 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part330))))
private theorem part332 : Route 5 10 12 13 0 12 14 :=
  (Route.split 5 10 6 6 6 7 0 0 6 6 14 (Route.bc part314) (Route.bc part331))
private theorem part333 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part106 part42)
private theorem part334 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 5 5 1 0 0 1 4 4 1 part333 part196)
private theorem part335 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part110)))
private theorem part336 : Route 2 3 10 1 17 1 1 :=
  (Route.split 2 3 4 6 0 1 8 9 0 1 1 part335 part272)
private theorem part337 : Route 2 5 10 2 25 0 2 :=
  (Route.bc (Route.split 2 10 2 3 1 1 8 17 1 1 0 (Route.bc (Route.ab part334)) (Route.bc part336)))
private theorem part338 : Route 2 5 6 2 14 0 2 :=
  (Route.split 2 5 3 3 1 1 7 7 0 0 2 (Route.bc part184) (Route.bc part184))
private theorem part339 : Route 2 5 10 3 24 0 1 :=
  (Route.split 2 5 4 6 1 2 10 14 0 0 1 (Route.bc part226) part338)
private theorem part340 : Route 4 5 10 5 22 0 3 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 2 3 0 0 2 1 22 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part339)))))
private theorem part341 : Route 5 7 10 8 0 19 6 :=
  (Route.bc (Route.split 5 10 3 4 3 5 0 0 3 3 19 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part340))))
private theorem part342 : Route 5 10 13 14 0 12 13 :=
  (Route.split 5 10 6 7 6 8 0 0 6 6 13 (Route.bc part314) (Route.bc part341))
private theorem part343 : Route 5 10 25 27 0 24 0 :=
  (Route.split 5 10 12 13 13 14 0 0 12 12 0 part332 part342)
private theorem part344 : Route 5 19 25 51 0 0 0 :=
  (Route.bc (Route.split 5 25 9 10 24 27 0 0 0 0 0 (Route.bc part311) (Route.bc part343)))
theorem route_5_19_25 : Route 5 19 25 51 0 0 0 := part344

end RectangularH3.SplitRoute26
