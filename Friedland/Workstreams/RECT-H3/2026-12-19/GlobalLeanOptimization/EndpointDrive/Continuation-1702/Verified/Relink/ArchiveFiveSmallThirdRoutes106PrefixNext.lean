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
end RectangularH3.SplitRoute26
