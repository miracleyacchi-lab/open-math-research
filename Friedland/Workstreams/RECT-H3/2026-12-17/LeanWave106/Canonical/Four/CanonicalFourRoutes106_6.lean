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
private theorem part6 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part7 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part5)) (Route.bc part6))
private theorem part8 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part4)) (Route.bc part7))
private theorem part9 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part10 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part9))))
private theorem part11 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part9)) (Route.bc part10))
private theorem part12 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part5) (Route.bc part11))
private theorem part13 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part14 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part13)
private theorem part15 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part14) (Route.bc part1))
private theorem part16 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part15)
private theorem part17 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part9)) (Route.bc part16))
private theorem part18 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part10) part17)
private theorem part19 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part12)))))
private theorem part20 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part19))))
private theorem part21 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part20)))
private theorem part22 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part16)) (Route.bc part6))
private theorem part23 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part7) (Route.bc part22))
private theorem part24 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part11)) (Route.bc (Route.ab (Route.bc part11))))))
private theorem part25 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part24)))
private theorem part26 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part9) (Route.bc part9)))
private theorem part27 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part9) (Route.bc part26))
private theorem part28 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part7))))
private theorem part29 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 2 5 6 3 1 (Route.bc (Route.ab part25)) (Route.bc (Route.ab (Route.bc part28))))
private theorem part30 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part29))))
private theorem part31 : Route 3 5 11 2 27 10 0 :=
  (Route.split 3 5 5 6 1 1 13 14 4 6 0 (Route.bc part21) part30)
private theorem part32 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part3) (Route.bc part3))
private theorem part33 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10))))
private theorem part34 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part2)))
private theorem part35 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part34))
private theorem part36 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part33)) (Route.bc part35))
private theorem part37 : Route 2 4 5 1 9 2 1 :=
  (Route.split 2 4 2 3 0 1 4 5 1 1 1 (Route.bc (Route.ab part32)) (Route.bc part36))
private theorem part38 : Route 2 5 7 2 17 1 1 :=
  (Route.split 2 5 3 4 1 1 8 9 0 1 1 (Route.bc part19) (Route.bc part37))
private theorem part39 : Route 2 5 11 3 26 2 0 :=
  (Route.split 2 5 4 7 1 2 9 17 1 1 0 (Route.bc part37) part38)
private theorem part40 : Route 5 5 11 5 12 24 0 :=
  (Route.bc (Route.split 5 11 2 3 3 2 2 10 0 0 24 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part31))))
private theorem part41 : Route 5 8 11 7 22 22 0 :=
  (Route.bc (Route.split 5 11 3 5 2 5 10 12 0 0 22 (Route.bc (Route.ab part31)) (Route.bc part40)))
private theorem part42 : Route 8 10 11 14 44 15 0 :=
  (Route.bc (Route.split 8 11 5 5 7 7 22 22 0 0 15 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41))))
private theorem part43 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part44 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part43)))
private theorem part45 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part44)))
private theorem part46 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part45)
private theorem part47 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part46))))
private theorem part48 : Route 2 2 5 0 2 6 1 :=
  (Route.split 2 2 2 3 0 0 1 1 2 4 1 (Route.bc part3) part47)
private theorem part49 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part26)) (Route.bc part35))
private theorem part50 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part33)) part49)
private theorem part51 : Route 2 5 5 1 13 1 2 :=
  (Route.bc (Route.split 2 5 2 3 0 1 6 7 1 1 1 (Route.bc (Route.ab part48)) (Route.bc part50)))
private theorem part52 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab (Route.bc part27))))))
private theorem part53 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part33)) part52)
private theorem part54 : Route 2 5 6 1 14 3 1 :=
  (Route.split 2 5 3 3 1 0 7 7 1 2 1 (Route.bc part50) (Route.bc part53))
private theorem part55 : Route 2 5 11 2 27 5 0 :=
  (Route.split 2 5 5 6 1 1 13 14 2 3 0 (Route.bc part51) part54)
private theorem part56 : Route 4 5 11 4 25 10 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 2 2 5 5 0 0 25 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part55)))))
private theorem part57 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part9)
private theorem part58 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part57))))
private theorem part59 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part60 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part13 part43)
private theorem part61 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part60)
private theorem part62 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 0 1 0 part59 part61)
private theorem part63 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 0 3 0 0 1 (Route.bc part62) (Route.bc (Route.ab part57))))
private theorem part64 : Route 1 3 5 1 6 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 1 3 3 0 0 1 (Route.bc (Route.ab part57)) (Route.bc part63)))
private theorem part65 : Route 1 5 5 1 12 0 1 :=
  (Route.split 1 5 2 3 0 1 6 6 0 0 1 (Route.bc part58) (Route.bc part64))
private theorem part66 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part43)
private theorem part67 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part66)
private theorem part68 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part67) (Route.bc (Route.ab part9))))
private theorem part69 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part9)) (Route.bc part68))
private theorem part70 : Route 1 3 5 0 8 1 1 :=
  (Route.split 1 3 2 3 0 0 4 4 0 1 1 (Route.bc part10) part69)
private theorem part71 : Route 1 5 6 0 16 2 1 :=
  (Route.split 1 5 3 3 0 0 8 8 1 1 1 (Route.bc part70) (Route.bc part70))
private theorem part72 : Route 1 5 11 1 28 3 0 :=
  (Route.split 1 5 5 6 1 0 12 16 1 2 0 (Route.bc part65) part71)
private theorem part73 : Route 2 5 11 2 27 6 0 :=
  (Route.ab (Route.bc (Route.split 5 11 1 1 1 1 3 3 0 0 27 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part72)))))
private theorem part74 : Route 4 5 11 4 25 11 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 2 2 5 6 0 0 25 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part73)))))
private theorem part75 : Route 5 8 11 8 21 21 0 :=
  (Route.bc (Route.split 5 11 4 4 4 4 10 11 0 0 21 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part74))))
private theorem part76 : Route 8 10 11 15 43 14 0 :=
  (Route.bc (Route.split 8 11 5 5 7 8 22 21 0 0 14 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part75))))
private theorem part77 : Route 10 11 16 29 29 0 29 :=
  (Route.split 10 11 8 8 14 15 15 14 0 0 29 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part76)))
private theorem part78 : Route 11 16 20 58 0 58 0 :=
  (Route.split 11 16 10 10 29 29 0 0 29 29 0 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part77)))
private theorem part79 : Route 11 20 32 116 0 0 0 :=
  (Route.split 11 20 16 16 58 58 0 0 0 0 0 (Route.bc part78) (Route.bc part78))
theorem route_11_20_32 : Route 11 20 32 116 0 0 0 := part79
private theorem part80 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part81 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part80 part3)
private theorem part82 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part81) (Route.bc part81)))
private theorem part83 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part16))))
private theorem part84 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part6) (Route.bc part83))
private theorem part85 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part26) (Route.bc part26))
private theorem part86 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part85)))))
private theorem part87 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part86))))
private theorem part88 : Route 4 4 5 1 6 10 1 :=
  (Route.split 4 4 2 3 0 1 3 3 4 6 1 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part87)))
private theorem part89 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part90 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part89) (Route.bc part6))
private theorem part91 : Route 3 3 4 2 1 3 2 :=
  (Route.split 3 3 2 2 1 1 0 1 2 1 2 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part49)))
private theorem part92 : Route 3 4 5 2 5 5 1 :=
  (Route.split 3 4 2 3 0 2 2 3 3 2 1 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part91)))
private theorem part93 : Route 4 5 7 3 15 2 4 :=
  (Route.split 4 5 3 4 2 1 5 10 1 1 4 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part88)))
private theorem part94 : Route 4 5 11 4 25 3 3 :=
  (Route.split 4 5 4 7 1 3 10 15 1 2 3 (Route.bc (Route.ab part88)) part93)
private theorem part95 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part6) part22)
private theorem part96 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 0 2 2 2 6 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part53))))
private theorem part97 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part11)))))
private theorem part98 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part24)))
private theorem part99 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part90)) (Route.bc part98))
private theorem part100 : Route 4 5 6 1 15 7 2 :=
  (Route.split 4 5 3 3 1 0 6 9 4 3 2 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part99)))
private theorem part101 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part97 part49)
private theorem part102 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part52 part97)
private theorem part103 : Route 2 6 6 1 18 1 3 :=
  (Route.bc (Route.split 2 6 3 3 1 0 9 9 1 2 1 (Route.bc part101) (Route.bc part102)))
private theorem part104 : Route 4 6 6 2 17 2 6 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 1 1 3 3 17 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103)))))
private theorem part105 : Route 4 6 11 3 32 4 5 :=
  (Route.split 4 6 5 6 1 2 15 17 2 2 5 (Route.bc part100) part104)
private theorem part106 : Route 4 11 11 7 57 0 8 :=
  (Route.bc (Route.split 4 11 5 6 4 3 25 32 3 5 0 (Route.bc part94) (Route.bc part105)))
private theorem part107 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part66))
private theorem part108 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part107)) (Route.bc part3))
private theorem part109 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 1 0 0 2 1 1 2 (Route.bc part83) (Route.bc part108))
private theorem part110 : Route 2 4 5 1 3 4 2 :=
  (Route.split 2 4 2 3 0 1 1 2 2 2 2 (Route.bc part81) (Route.bc part109))
private theorem part111 : Route 2 3 5 0 8 2 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 1 1 1 1 8 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70)))))
private theorem part112 : Route 3 4 5 1 3 7 3 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 2 1 2 7 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part111))))
private theorem part113 : Route 4 5 5 2 11 2 5 :=
  (Route.bc (Route.split 4 5 2 3 1 1 4 7 2 3 2 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part112))))
private theorem part114 : Route 4 5 6 2 13 6 2 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 3 3 1 1 13 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part54)))))
private theorem part115 : Route 4 5 11 4 24 11 0 :=
  (Route.split 4 5 5 6 2 2 11 13 5 6 0 (Route.bc part113) part114)
private theorem part116 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part57) (Route.bc part57)))
private theorem part117 : Route 2 2 5 1 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 1 3 1 0 0 3 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part63)))))
private theorem part118 : Route 2 3 5 1 7 3 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part117))))
private theorem part119 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part4)) part24)
private theorem part120 : Route 3 4 5 1 6 7 1 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 3 0 1 7 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part119))))
private theorem part121 : Route 4 5 6 2 14 2 5 :=
  (Route.split 4 5 3 3 1 1 7 7 1 1 5 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part120)))
private theorem part122 : Route 4 6 11 4 31 11 0 :=
  (Route.split 4 6 5 6 2 2 14 17 5 6 0 (Route.bc part121) (Route.bc part104))
private theorem part123 : Route 4 11 11 8 55 0 7 :=
  (Route.split 4 11 5 6 4 4 24 31 0 0 7 (Route.bc part115) (Route.bc part122))
private theorem part124 : Route 4 11 22 15 112 0 0 :=
  (Route.split 4 11 11 11 7 8 57 55 0 0 0 part106 part123)
private theorem part125 : Route 8 11 22 30 97 0 0 :=
  (Route.ab (Route.bc (Route.split 11 22 4 4 15 15 0 0 0 0 97 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part124)))))
private theorem part126 : Route 11 16 22 60 0 67 0 :=
  (Route.bc (Route.split 11 22 8 8 30 30 0 0 0 0 67 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part125))))
private theorem part127 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part80 part4)
private theorem part128 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part2 part68)
private theorem part129 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part34 part4)
private theorem part130 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part128)) (Route.bc part129)))
private theorem part131 : Route 2 5 5 1 3 3 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 1 2 2 2 3 (Route.bc part127) (Route.bc part130)))
private theorem part132 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part7)) (Route.bc part28))
private theorem part133 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part50)) (Route.bc part132))
private theorem part134 : Route 5 5 5 2 2 7 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 1 3 4 4 7 2 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part133)))))
private theorem part135 : Route 5 5 6 2 8 14 2 :=
  (Route.split 5 5 3 3 1 1 4 4 7 7 2 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133)))
private theorem part136 : Route 5 5 11 4 15 25 0 :=
  (Route.split 5 5 5 6 2 2 7 8 11 14 0 (Route.bc (Route.ab part134)) part135)
private theorem part137 : Route 5 10 11 8 30 21 0 :=
  (Route.bc (Route.split 5 11 5 5 4 4 15 15 0 0 21 (Route.bc part136) (Route.bc part136)))
private theorem part138 : Route 5 11 18 15 52 0 14 :=
  (Route.split 5 11 8 10 7 8 22 30 0 0 14 (Route.bc part41) (Route.bc part137))
private theorem part139 : Route 10 11 18 30 37 0 28 :=
  (Route.ab (Route.bc (Route.split 11 18 5 5 15 15 0 0 14 14 37 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part138)))))
private theorem part140 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part127) (Route.bc part129)))
private theorem part141 : Route 4 5 5 1 12 2 6 :=
  (Route.bc (Route.split 4 5 2 3 1 0 3 9 3 3 2 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part99))))
private theorem part142 : Route 4 5 12 4 27 4 3 :=
  (Route.split 4 5 5 7 1 3 12 15 2 2 3 part141 part93)
private theorem part143 : Route 4 6 12 4 34 4 4 :=
  (Route.split 4 6 6 6 2 2 17 17 2 2 4 part104 part104)
private theorem part144 : Route 4 11 12 8 61 0 7 :=
  (Route.bc (Route.split 4 12 5 6 4 4 27 34 3 4 0 (Route.bc part142) (Route.bc part143)))
private theorem part145 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part89) part7)
private theorem part146 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part84))))
private theorem part147 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part17)) part146)
private theorem part148 : Route 3 5 5 2 6 1 6 :=
  (Route.bc (Route.split 3 5 2 3 0 2 3 3 3 3 1 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part147))))
private theorem part149 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part150 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part149 part1)
private theorem part151 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part150) (Route.bc part150)))
private theorem part152 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part32))))
private theorem part153 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part27)))))
private theorem part154 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part7)))
private theorem part155 : Route 3 4 5 0 3 4 7 :=
  (Route.split 3 4 2 3 0 0 2 1 1 3 7 (Route.bc (Route.ab part152)) (Route.bc part154))
private theorem part156 : Route 4 5 5 1 7 2 10 :=
  (Route.bc (Route.split 4 5 2 3 1 0 3 4 3 7 2 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part155))))
private theorem part157 : Route 5 5 7 3 3 16 5 :=
  (Route.split 5 5 3 4 2 1 1 2 6 10 5 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part156)))
private theorem part158 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part52))))
private theorem part159 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part22)) part158)
private theorem part160 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part6) part7)
private theorem part161 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 2 3 0 1 2 3 1 0 2 (Route.bc part108) part22)
private theorem part162 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 1 3 2 5 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part161))))
private theorem part163 : Route 3 5 7 2 4 8 4 :=
  (Route.split 3 5 3 4 1 1 2 2 3 5 4 (Route.bc part159) (Route.bc part162))
private theorem part164 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part108)))
private theorem part165 : Route 3 3 5 0 2 5 5 :=
  (Route.split 3 3 2 3 0 0 1 1 2 3 5 (Route.bc (Route.ab part164)) part28)
private theorem part166 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part7)))
private theorem part167 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part36)) (Route.bc part166))
private theorem part168 : Route 3 5 7 1 5 10 4 :=
  (Route.split 3 5 3 4 0 1 2 3 5 5 4 (Route.bc part165) (Route.bc part167))
private theorem part169 : Route 5 6 7 3 18 3 8 :=
  (Route.bc (Route.split 5 7 3 3 2 1 8 10 4 4 3 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part168))))
private theorem part170 : Route 5 7 11 6 34 13 0 :=
  (Route.split 5 7 5 6 3 3 16 18 5 8 0 (Route.bc (Route.ab part157)) (Route.bc part169))
private theorem part171 : Route 5 11 12 10 59 0 9 :=
  (Route.split 5 11 5 7 4 6 25 34 0 0 9 (Route.bc (Route.ab part136)) (Route.bc part170))
private theorem part172 : Route 9 11 12 18 51 0 16 :=
  (Route.ab (Route.bc (Route.split 11 12 4 5 8 10 0 0 7 9 51 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part171)))))
private theorem part173 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part4) (Route.bc part4))
private theorem part174 : Route 3 4 5 1 7 6 1 :=
  (Route.split 3 4 2 3 0 1 4 3 2 4 1 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part146)))
private theorem part175 : Route 3 5 5 1 8 2 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 5 3 3 2 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part159))))
private theorem part176 : Route 3 5 9 2 15 3 5 :=
  (Route.split 3 5 4 5 1 1 7 8 1 2 5 (Route.bc part174) part175)
private theorem part177 : Route 2 3 6 1 9 3 0 :=
  (Route.split 2 3 3 3 0 1 6 3 1 2 0 part24 (Route.bc part22))
private theorem part178 : Route 3 4 6 2 4 8 1 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 1 0 1 8 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part101))))
private theorem part179 : Route 3 3 6 0 6 10 1 :=
  (Route.split 3 3 3 3 0 0 3 3 5 5 1 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part28)))
private theorem part180 : Route 3 5 6 1 9 9 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 3 6 0 1 9 (Route.bc (Route.ab part177)) (Route.bc part179)))
private theorem part181 : Route 3 6 9 3 13 2 7 :=
  (Route.split 3 6 4 5 2 1 4 9 1 1 7 (Route.bc part178) (Route.bc part180))
private theorem part182 : Route 3 9 11 5 28 12 0 :=
  (Route.split 3 9 5 6 2 3 15 13 5 7 0 (Route.bc part176) (Route.bc part181))
private theorem part183 : Route 2 3 11 1 17 6 0 :=
  (Route.split 2 3 5 6 0 1 8 9 3 3 0 part119 part177)
private theorem part184 : Route 3 4 11 2 12 16 0 :=
  (Route.bc (Route.split 3 11 2 2 1 1 6 6 0 0 16 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part183))))
private theorem part185 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part5) (Route.bc part27))
private theorem part186 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part4)) (Route.bc part22))
private theorem part187 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part186)))))
private theorem part188 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part119)) (Route.bc part187))
private theorem part189 : Route 3 5 11 2 17 16 0 :=
  (Route.split 3 5 5 6 1 1 8 9 7 9 0 (Route.bc part188) part180)
private theorem part190 : Route 3 9 11 4 29 14 0 :=
  (Route.bc (Route.split 3 11 4 5 2 2 12 17 0 0 14 (Route.bc part184) (Route.bc part189)))
private theorem part191 : Route 6 9 11 9 24 26 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 5 4 12 14 0 0 24 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part190)))))
private theorem part192 : Route 6 9 11 10 23 24 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 5 5 12 12 0 0 23 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part182)))))
private theorem part193 : Route 9 11 12 19 50 0 14 :=
  (Route.split 9 11 6 6 9 10 26 24 0 0 14 (Route.bc (Route.ab part191)) (Route.bc (Route.ab part192)))
private theorem part194 : Route 11 12 18 37 0 30 32 :=
  (Route.split 11 12 9 9 18 19 0 0 16 14 32 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part193)))
private theorem part195 : Route 11 18 22 67 0 60 0 :=
  (Route.split 11 18 10 12 30 37 0 0 28 32 0 (Route.bc (Route.ab part139)) (Route.bc part194))
private theorem part196 : Route 11 22 34 127 0 0 0 :=
  (Route.split 11 22 16 18 60 67 0 0 0 0 0 (Route.bc part126) (Route.bc part195))
theorem route_11_22_34 : Route 11 22 34 127 0 0 0 := part196
private theorem part197 : Route 2 3 6 0 9 4 1 :=
  (Route.split 2 3 3 3 0 0 3 6 3 1 1 (Route.bc part7) part24)
private theorem part198 : Route 2 3 11 1 16 7 0 :=
  (Route.split 2 3 5 6 1 0 7 9 3 4 0 part118 part197)
private theorem part199 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part43 (Route.ab part60))
private theorem part200 : Route 1 1 5 1 1 2 0 :=
  (Route.split 1 1 2 3 0 1 0 1 1 1 0 part66 part199)
private theorem part201 : Route 1 2 5 1 5 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 1 3 2 0 0 1 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part200))))
private theorem part202 : Route 1 3 5 1 8 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 1 3 5 0 0 1 (Route.bc (Route.ab part57)) (Route.bc part201)))
private theorem part203 : Route 2 3 5 1 8 3 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 1 2 0 0 8 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part12)))))
private theorem part204 : Route 2 3 11 1 17 7 0 :=
  (Route.split 2 3 5 6 1 0 8 9 3 4 0 part203 part197)
private theorem part205 : Route 2 6 11 2 33 6 0 :=
  (Route.bc (Route.split 2 11 3 3 1 1 16 17 0 0 6 (Route.bc part198) (Route.bc part204)))
private theorem part206 : Route 2 11 11 4 60 0 4 :=
  (Route.split 2 11 5 6 2 2 27 33 0 0 4 (Route.bc part73) (Route.bc part205))
private theorem part207 : Route 4 11 11 8 56 0 8 :=
  (Route.ab (Route.bc (Route.split 11 11 2 2 4 4 0 0 4 4 56 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part206)))))
private theorem part208 : Route 8 11 11 15 49 0 16 :=
  (Route.ab (Route.bc (Route.split 11 11 4 4 7 8 0 0 8 8 49 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part207)))))
private theorem part209 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part68)) (Route.bc part35)))
private theorem part210 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part209))))
private theorem part211 : Route 3 3 5 1 2 4 4 :=
  (Route.split 3 3 2 3 0 1 1 1 2 2 4 (Route.bc (Route.ab part164)) part210)
private theorem part212 : Route 3 5 6 2 8 8 1 :=
  (Route.split 3 5 3 3 1 1 4 4 4 4 1 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part211)))
private theorem part213 : Route 3 5 11 3 16 14 0 :=
  (Route.split 3 5 5 6 1 2 8 8 6 8 0 (Route.bc part175) part212)
private theorem part214 : Route 5 6 11 5 30 14 0 :=
  (Route.bc (Route.split 5 11 3 3 3 2 14 16 0 0 14 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part189))))
private theorem part215 : Route 5 11 11 9 55 0 10 :=
  (Route.split 5 11 5 6 4 5 25 30 0 0 10 (Route.bc (Route.ab part136)) (Route.bc part214))
private theorem part216 : Route 9 11 11 16 48 0 18 :=
  (Route.ab (Route.bc (Route.split 11 11 4 5 7 9 0 0 8 10 48 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part215)))))
private theorem part217 : Route 11 11 17 31 0 34 33 :=
  (Route.split 11 11 8 9 15 16 0 0 16 18 33 (Route.bc (Route.ab part208)) (Route.bc (Route.ab part216)))
private theorem part218 : Route 2 6 11 2 32 6 0 :=
  (Route.bc (Route.split 2 11 3 3 1 1 16 16 0 0 6 (Route.bc part198) (Route.bc part198)))
private theorem part219 : Route 2 11 12 4 65 0 4 :=
  (Route.split 2 11 6 6 2 2 32 33 0 0 4 (Route.bc part218) (Route.bc part205))
private theorem part220 : Route 4 11 12 8 61 0 8 :=
  (Route.ab (Route.bc (Route.split 11 12 2 2 4 4 0 0 4 4 61 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part219)))))
private theorem part221 : Route 8 11 12 16 53 0 15 :=
  (Route.ab (Route.bc (Route.split 11 12 4 4 8 8 0 0 7 8 53 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part220)))))
private theorem part222 : Route 11 12 17 34 0 31 35 :=
  (Route.split 11 12 8 9 16 18 0 0 15 16 35 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part172)))
private theorem part223 : Route 11 17 23 65 0 68 0 :=
  (Route.split 11 17 11 12 31 34 0 0 33 35 0 (Route.bc part217) (Route.bc part222))
private theorem part224 : Route 9 11 23 34 99 0 0 :=
  (Route.split 9 11 11 12 16 18 48 51 0 0 0 part216 part172)
private theorem part225 : Route 11 18 23 68 0 65 0 :=
  (Route.bc (Route.split 11 23 9 9 34 34 0 0 0 0 65 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part224))))
private theorem part226 : Route 11 23 35 133 0 0 0 :=
  (Route.split 11 23 17 18 65 68 0 0 0 0 0 (Route.bc part223) (Route.bc part225))
theorem route_11_23_35 : Route 11 23 35 133 0 0 0 := part226
private theorem part227 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part43)) part1)
private theorem part228 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part227) (Route.bc part9)))
private theorem part229 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part228)) (Route.bc part6))
private theorem part230 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part89)) (Route.bc part229))
private theorem part231 : Route 3 4 5 0 8 8 1 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 3 0 1 8 (Route.bc (Route.ab part230)) (Route.bc (Route.ab part119))))
private theorem part232 : Route 4 5 6 1 14 2 7 :=
  (Route.split 4 5 3 3 1 0 6 8 1 1 7 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part231)))
private theorem part233 : Route 5 5 6 2 3 13 7 :=
  (Route.split 5 5 3 3 1 1 2 1 6 7 7 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part188)))
private theorem part234 : Route 5 6 9 3 5 14 12 :=
  (Route.split 5 6 4 5 1 2 2 3 7 7 12 (Route.bc (Route.ab part232)) (Route.bc part233))
private theorem part235 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12)))))
private theorem part236 : Route 3 4 5 0 8 9 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 4 0 0 9 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part235))))
private theorem part237 : Route 4 5 6 1 15 1 7 :=
  (Route.split 4 5 3 3 0 1 9 6 0 1 7 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part174)))
private theorem part238 : Route 5 5 6 2 2 14 7 :=
  (Route.split 5 5 3 3 1 1 1 1 7 7 7 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part188)))
private theorem part239 : Route 5 6 9 3 3 14 13 :=
  (Route.split 5 6 4 5 1 2 1 2 7 7 13 (Route.bc (Route.ab part237)) (Route.bc part238))
private theorem part240 : Route 5 9 12 6 8 25 11 :=
  (Route.split 5 9 6 6 3 3 5 3 12 13 11 (Route.bc part234) (Route.bc part239))
private theorem part241 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part6) (Route.bc part6))
private theorem part242 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part6) part241)
private theorem part243 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part242)) (Route.bc (Route.ab part102))))
private theorem part244 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22)))
private theorem part245 : Route 3 4 5 3 1 3 3 :=
  (Route.split 3 4 2 3 1 2 1 0 1 2 3 (Route.bc (Route.ab part36)) (Route.bc part244))
private theorem part246 : Route 3 5 6 3 2 6 3 :=
  (Route.split 3 5 2 4 0 3 1 1 3 3 3 (Route.bc (Route.ab part160)) (Route.bc part245))
private theorem part247 : Route 3 6 9 3 4 8 6 :=
  (Route.split 3 6 4 5 0 3 2 2 5 3 6 (Route.bc part243) (Route.bc part246))
private theorem part248 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part28 part28)
private theorem part249 : Route 3 3 9 0 3 9 5 :=
  (Route.split 3 3 3 6 0 0 1 2 3 6 5 part28 part248)
private theorem part250 : Route 3 3 9 1 3 8 4 :=
  (Route.split 3 3 4 5 1 0 1 2 3 5 4 part146 part165)
private theorem part251 : Route 3 6 9 1 6 8 9 :=
  (Route.bc (Route.split 3 9 3 3 0 1 3 3 5 4 8 (Route.bc part249) (Route.bc part250)))
private theorem part252 : Route 6 6 9 4 3 16 15 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 1 8 8 6 9 3 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part251)))))
private theorem part253 : Route 6 9 12 8 6 30 12 :=
  (Route.split 6 9 6 6 4 4 3 3 15 15 12 (Route.bc part252) (Route.bc part252))
private theorem part254 : Route 9 11 12 14 55 0 23 :=
  (Route.bc (Route.split 9 12 5 6 6 8 25 30 11 12 0 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part253))))
private theorem part255 : Route 11 12 18 32 0 39 37 :=
  (Route.split 11 12 9 9 14 18 0 0 23 16 37 (Route.bc (Route.ab part254)) (Route.bc (Route.ab part172)))
private theorem part256 : Route 11 12 36 69 0 69 0 :=
  (Route.split 11 12 18 18 32 37 0 0 39 30 0 part255 part194)
private theorem part257 : Route 11 24 36 138 0 0 0 :=
  (Route.bc (Route.split 11 36 12 12 69 69 0 0 0 0 0 (Route.bc part256) (Route.bc part256)))
theorem route_11_24_36 : Route 11 24 36 138 0 0 0 := part257
private theorem part258 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part3 part3)
private theorem part259 : Route 2 4 5 1 5 4 1 :=
  (Route.split 2 4 2 3 0 1 2 3 2 2 1 (Route.bc part258) (Route.bc part84))
private theorem part260 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58))))
private theorem part261 : Route 2 4 5 0 6 6 1 :=
  (Route.bc (Route.split 2 5 2 2 0 0 2 4 1 0 6 (Route.bc part48) (Route.bc part260)))
private theorem part262 : Route 4 4 5 1 5 10 2 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 0 4 6 1 1 5 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part261)))))
private theorem part263 : Route 4 5 6 2 14 3 4 :=
  (Route.split 4 5 2 4 1 1 4 10 1 2 4 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part262)))
private theorem part264 : Route 5 6 9 4 5 11 12 :=
  (Route.split 5 6 4 5 2 2 3 2 4 7 12 (Route.bc (Route.ab part263)) (Route.bc part238))
private theorem part265 : Route 3 3 4 0 3 4 4 :=
  (Route.split 3 3 1 3 0 0 1 2 1 3 4 (Route.bc (Route.ab part69)) part158)
private theorem part266 : Route 3 3 9 1 5 9 3 :=
  (Route.split 3 3 4 5 0 1 3 2 4 5 3 part265 part159)
private theorem part267 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part229)) part28)
private theorem part268 : Route 3 3 9 1 2 9 4 :=
  (Route.split 3 3 4 5 1 0 1 1 3 6 4 part146 part267)
private theorem part269 : Route 3 6 9 2 7 8 7 :=
  (Route.bc (Route.split 3 9 3 3 1 1 5 2 3 4 8 (Route.bc part266) (Route.bc part268)))
private theorem part270 : Route 2 3 9 1 9 2 2 :=
  (Route.split 2 3 4 5 1 0 3 6 1 1 2 part84 part160)
private theorem part271 : Route 3 4 9 2 4 8 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 2 2 2 2 8 (Route.bc (Route.ab part270)) (Route.bc (Route.ab part270))))
private theorem part272 : Route 3 6 9 3 6 7 6 :=
  (Route.bc (Route.split 3 9 2 4 1 2 2 4 2 4 7 (Route.bc (Route.ab part270)) (Route.bc part271)))
private theorem part273 : Route 6 6 9 5 4 15 13 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 2 3 8 7 7 6 4 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part272)))))
private theorem part274 : Route 6 9 11 9 26 25 0 :=
  (Route.split 6 9 5 6 4 5 11 15 12 13 0 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part273)))
private theorem part275 : Route 3 5 9 2 14 2 6 :=
  (Route.split 3 5 4 5 1 1 6 8 1 1 6 (Route.bc part120) part188)
private theorem part276 : Route 5 6 9 4 4 12 12 :=
  (Route.bc (Route.split 5 9 3 3 2 2 2 2 6 6 12 (Route.bc (Route.ab part275)) (Route.bc (Route.ab part275))))
private theorem part277 : Route 3 5 6 1 3 8 5 :=
  (Route.split 3 5 3 3 0 1 1 2 5 3 5 (Route.bc part267) (Route.bc part159))
private theorem part278 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part28) (Route.bc part28))
private theorem part279 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part101)) (Route.bc part278)))
private theorem part280 : Route 5 6 6 2 17 2 9 :=
  (Route.bc (Route.split 5 6 3 3 1 1 8 9 5 4 2 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part279))))
private theorem part281 : Route 6 6 9 4 4 15 15 :=
  (Route.split 6 6 4 5 2 2 2 2 6 9 15 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part280)))
private theorem part282 : Route 6 9 11 8 27 27 0 :=
  (Route.split 6 9 5 6 4 4 12 15 12 15 0 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part281)))
private theorem part283 : Route 9 11 12 17 52 0 18 :=
  (Route.split 9 11 6 6 9 8 25 27 0 0 18 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part282)))
private theorem part284 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part3 part4)
private theorem part285 : Route 2 2 9 0 3 6 2 :=
  (Route.split 2 2 4 5 0 0 1 2 3 3 2 part81 part284)
private theorem part286 : Route 2 5 9 1 15 2 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 6 9 2 2 2 (Route.bc (Route.ab part285)) (Route.bc part270)))
private theorem part287 : Route 4 5 9 2 14 4 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 2 2 4 4 14 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part286)))))
private theorem part288 : Route 5 7 9 4 6 12 14 :=
  (Route.bc (Route.split 5 9 3 4 2 2 2 4 6 8 12 (Route.bc (Route.ab part275)) (Route.bc (Route.ab part287))))
private theorem part289 : Route 3 3 5 0 3 4 5 :=
  (Route.split 3 3 2 3 0 0 2 1 1 3 5 (Route.bc (Route.ab (Route.bc part164))) part28)
private theorem part290 : Route 3 3 9 1 4 7 4 :=
  (Route.split 3 3 4 5 1 0 1 3 3 4 4 part146 part289)
private theorem part291 : Route 3 4 9 1 4 7 6 :=
  (Route.split 3 4 4 5 1 0 1 3 3 4 6 part87 part155)
private theorem part292 : Route 3 7 9 2 8 6 10 :=
  (Route.bc (Route.split 3 9 3 4 1 1 4 4 4 6 6 (Route.bc part290) (Route.bc part291)))
private theorem part293 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part36)))
private theorem part294 : Route 3 4 7 3 2 7 2 :=
  (Route.split 3 4 3 4 2 1 1 1 2 5 2 (Route.bc part91) (Route.bc part293))
private theorem part295 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part160))))
private theorem part296 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part159) (Route.bc part295))
private theorem part297 : Route 3 7 9 4 6 7 6 :=
  (Route.split 3 7 4 5 3 1 2 4 2 5 6 (Route.bc part294) (Route.bc part296))
private theorem part298 : Route 6 7 9 6 4 13 16 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 4 6 7 10 6 4 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part297)))))
private theorem part299 : Route 7 9 11 10 25 30 0 :=
  (Route.split 7 9 5 6 4 6 12 13 14 16 0 (Route.bc (Route.ab part288)) (Route.bc (Route.ab part298)))
private theorem part300 : Route 9 11 13 18 57 0 17 :=
  (Route.split 9 11 6 7 8 10 27 30 0 0 17 (Route.bc (Route.ab part282)) (Route.bc (Route.ab part299)))
private theorem part301 : Route 9 11 25 35 109 0 0 :=
  (Route.split 9 11 12 13 17 18 52 57 0 0 0 part283 part300)
private theorem part302 : Route 11 18 25 70 0 74 0 :=
  (Route.bc (Route.split 11 25 9 9 35 35 0 0 0 0 74 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part301))))
private theorem part303 : Route 5 5 12 4 5 27 5 :=
  (Route.split 5 5 6 6 2 2 2 3 14 13 5 part238 part233)
private theorem part304 : Route 3 3 6 1 2 9 2 :=
  (Route.split 3 3 3 3 0 1 1 1 5 4 2 (Route.bc part28) (Route.bc part210))
private theorem part305 : Route 3 5 6 2 3 8 3 :=
  (Route.bc (Route.split 3 6 2 3 1 1 1 2 1 2 8 (Route.bc (Route.ab part101)) (Route.bc part304)))
private theorem part306 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part9) (Route.bc part228))
private theorem part307 : Route 2 3 3 0 4 1 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 2 1 4 (Route.bc (Route.ab part306)) (Route.bc (Route.ab part69)))))
private theorem part308 : Route 3 3 3 0 1 4 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 4 (Route.bc (Route.ab part306)) (Route.bc (Route.ab part307))))
private theorem part309 : Route 3 3 5 0 2 6 5 :=
  (Route.split 3 3 2 3 0 0 1 1 2 4 5 (Route.bc (Route.ab part164)) part308)
private theorem part310 : Route 3 5 6 1 4 8 5 :=
  (Route.split 3 5 3 3 0 1 2 2 5 3 5 (Route.bc part309) (Route.bc part159))
private theorem part311 : Route 5 6 6 3 16 2 8 :=
  (Route.bc (Route.split 5 6 3 3 2 1 8 8 3 5 2 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part310))))
private theorem part312 : Route 5 6 12 5 33 4 6 :=
  (Route.split 5 6 6 6 2 3 17 16 2 2 6 part280 part311)
private theorem part313 : Route 5 11 12 9 60 0 11 :=
  (Route.bc (Route.split 5 12 5 6 4 5 27 33 5 6 0 (Route.bc (Route.ab part303)) (Route.bc part312)))
private theorem part314 : Route 10 11 12 19 50 0 20 :=
  (Route.ab (Route.bc (Route.split 11 12 5 5 9 10 0 0 11 9 50 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part171)))))
private theorem part315 : Route 5 6 11 4 31 16 0 :=
  (Route.split 5 6 5 6 2 2 14 17 7 9 0 (Route.bc (Route.ab part238)) (Route.bc part280))
private theorem part316 : Route 6 10 11 9 30 26 0 :=
  (Route.bc (Route.split 6 11 5 5 4 5 16 14 0 0 26 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part214))))
private theorem part317 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part83 part81)
private theorem part318 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part4) (Route.bc (Route.ab part33)))
private theorem part319 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part97 part318)
private theorem part320 : Route 2 5 7 1 16 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 0 5 11 1 2 1 (Route.bc (Route.ab part317)) (Route.bc part319)))
private theorem part321 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part97 part36)
private theorem part322 : Route 2 6 7 1 22 1 3 :=
  (Route.bc (Route.split 2 7 3 3 1 0 11 11 1 2 1 (Route.bc part321) (Route.bc part319)))
private theorem part323 : Route 2 7 11 2 38 6 0 :=
  (Route.split 2 7 5 6 1 1 16 22 3 3 0 (Route.bc part320) (Route.bc part322))
private theorem part324 : Route 3 5 7 1 18 2 4 :=
  (Route.split 3 5 2 5 0 1 5 13 1 1 4 (Route.bc (Route.ab part8)) part21)
private theorem part325 : Route 3 6 7 2 19 1 5 :=
  (Route.split 3 6 2 5 1 1 5 14 0 1 5 (Route.bc (Route.ab part23)) (Route.bc part30))
private theorem part326 : Route 3 7 11 3 37 9 0 :=
  (Route.split 3 7 5 6 1 2 18 19 4 5 0 (Route.bc part324) (Route.bc part325))
private theorem part327 : Route 5 7 11 5 35 15 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 3 2 3 6 9 0 0 35 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part326)))))
private theorem part328 : Route 7 10 11 11 28 29 0 :=
  (Route.bc (Route.split 7 11 5 5 6 5 13 15 0 0 29 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part327))))
private theorem part329 : Route 10 11 13 20 55 0 19 :=
  (Route.split 10 11 6 7 9 11 26 29 0 0 19 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part328)))
private theorem part330 : Route 10 11 25 39 105 0 0 :=
  (Route.split 10 11 12 13 19 20 50 55 0 0 0 part314 part329)
private theorem part331 : Route 11 19 25 74 0 70 0 :=
  (Route.bc (Route.split 11 25 9 10 35 39 0 0 0 0 70 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part330))))
private theorem part332 : Route 11 25 37 144 0 0 0 :=
  (Route.split 11 25 18 19 70 74 0 0 0 0 0 (Route.bc part302) (Route.bc part331))
theorem route_11_25_37 : Route 11 25 37 144 0 0 0 := part332
private theorem part333 : Route 2 2 9 0 2 7 2 :=
  (Route.split 2 2 4 5 0 0 1 1 3 4 2 part81 part127)
private theorem part334 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part89) (Route.bc part83))
private theorem part335 : Route 2 3 9 1 3 6 2 :=
  (Route.split 2 3 4 5 1 0 0 3 3 3 2 part334 part145)
private theorem part336 : Route 2 5 9 1 5 6 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 2 3 2 2 6 (Route.bc part333) (Route.bc part335)))
private theorem part337 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part86)) (Route.bc part146))
private theorem part338 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part83) part7)
private theorem part339 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part97)) part25)
private theorem part340 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part338)) (Route.bc part339)))
private theorem part341 : Route 3 5 9 2 4 6 7 :=
  (Route.split 3 5 4 5 1 1 1 3 3 3 7 (Route.bc part337) part340)
private theorem part342 : Route 5 5 9 3 3 12 11 :=
  (Route.ab (Route.bc (Route.split 5 9 2 3 1 2 6 6 4 7 3 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part341)))))
private theorem part343 : Route 4 5 9 2 4 12 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 6 6 4 4 4 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part336)))))
private theorem part344 : Route 5 6 9 3 18 3 12 :=
  (Route.bc (Route.split 5 9 2 4 1 2 6 12 4 8 3 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part343))))
private theorem part345 : Route 5 9 11 6 30 23 0 :=
  (Route.split 5 9 5 6 3 3 12 18 11 12 0 (Route.bc (Route.ab part342)) (Route.bc part344))
private theorem part346 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part116) (Route.bc part185))
private theorem part347 : Route 2 5 5 0 10 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 0 3 7 2 2 2 (Route.bc (Route.ab part284)) (Route.bc part53)))
private theorem part348 : Route 3 5 5 0 10 2 7 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 2 3 4 10 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part347)))))
private theorem part349 : Route 3 5 9 1 17 3 6 :=
  (Route.split 3 5 4 5 1 0 7 10 1 2 6 (Route.bc part174) part348)
private theorem part350 : Route 3 4 6 2 6 8 0 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 3 0 0 8 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part177))))
private theorem part351 : Route 3 6 9 3 15 1 7 :=
  (Route.split 3 6 4 5 2 1 6 9 0 1 7 (Route.bc part350) (Route.bc part180))
private theorem part352 : Route 3 9 11 4 32 13 0 :=
  (Route.split 3 9 5 6 1 3 17 15 6 7 0 (Route.bc part349) (Route.bc part351))
private theorem part353 : Route 6 9 11 8 28 26 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 4 4 13 13 0 0 28 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part352)))))
private theorem part354 : Route 9 11 11 14 49 0 22 :=
  (Route.split 9 11 5 6 6 8 23 26 0 0 22 (Route.bc (Route.ab part345)) (Route.bc (Route.ab part353)))
private theorem part355 : Route 5 5 11 4 5 26 4 :=
  (Route.split 5 5 4 7 1 3 2 3 10 16 4 (Route.bc (Route.ab part156)) part157)
private theorem part356 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part160)) (Route.bc part159)))
private theorem part357 : Route 5 5 6 2 9 13 2 :=
  (Route.split 5 5 3 3 1 1 4 5 7 6 2 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part356)))
private theorem part358 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part149)
private theorem part359 : Route 1 1 6 0 1 5 0 :=
  (Route.split 1 1 3 3 0 0 0 1 3 2 0 part358 part9)
private theorem part360 : Route 1 2 6 0 2 5 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 1 1 0 0 5 (Route.bc part359) (Route.bc part359)))
private theorem part361 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part358) (Route.bc part358)))
private theorem part362 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part358) (Route.bc part361))
private theorem part363 : Route 1 3 6 0 3 5 0 :=
  (Route.split 1 3 3 3 0 0 0 3 3 2 0 (Route.bc part362) (Route.bc part27))
private theorem part364 : Route 1 5 6 0 5 5 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 2 3 0 0 5 (Route.bc part360) (Route.bc part363)))
private theorem part365 : Route 2 5 6 2 3 4 2 :=
  (Route.split 2 5 2 4 1 1 1 2 1 3 2 (Route.bc part129) (Route.bc part140))
private theorem part366 : Route 3 5 6 2 3 9 2 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 0 2 5 4 0 2 3 (Route.bc (Route.ab part364)) (Route.bc (Route.ab part365)))))
private theorem part367 : Route 3 5 6 1 4 6 6 :=
  (Route.split 3 5 2 4 0 1 2 2 2 4 6 (Route.bc (Route.ab part53)) (Route.bc part96))
private theorem part368 : Route 5 6 6 3 15 2 8 :=
  (Route.bc (Route.split 5 6 3 3 2 1 9 6 2 6 2 (Route.bc (Route.ab part366)) (Route.bc (Route.ab part367))))
private theorem part369 : Route 5 6 11 5 28 4 6 :=
  (Route.split 5 6 5 6 2 3 13 15 2 2 6 (Route.bc (Route.ab part357)) part368)
private theorem part370 : Route 5 11 11 9 54 0 10 :=
  (Route.bc (Route.split 5 11 5 6 4 5 26 28 4 6 0 (Route.bc (Route.ab part355)) (Route.bc part369)))
private theorem part371 : Route 10 11 11 18 45 0 20 :=
  (Route.ab (Route.bc (Route.split 11 11 5 5 9 9 0 0 10 10 45 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part370)))))
private theorem part372 : Route 11 11 19 32 0 42 31 :=
  (Route.split 11 11 9 10 14 18 0 0 22 20 31 (Route.bc (Route.ab part354)) (Route.bc (Route.ab part371)))
private theorem part373 : Route 5 5 11 4 16 24 0 :=
  (Route.split 5 5 5 6 2 2 7 9 11 13 0 (Route.bc (Route.ab part134)) part357)
private theorem part374 : Route 5 11 11 8 55 0 12 :=
  (Route.split 5 11 5 6 4 4 24 31 0 0 12 (Route.bc (Route.ab part373)) (Route.bc part315))
private theorem part375 : Route 10 11 11 17 46 0 22 :=
  (Route.ab (Route.bc (Route.split 11 11 5 5 9 8 0 0 10 12 46 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part374)))))
private theorem part376 : Route 11 11 19 31 0 44 32 :=
  (Route.split 11 11 9 10 14 17 0 0 22 22 32 (Route.bc (Route.ab part354)) (Route.bc (Route.ab part375)))
private theorem part377 : Route 11 11 38 63 0 86 0 :=
  (Route.split 11 11 19 19 32 31 0 0 42 44 0 part372 part376)
private theorem part378 : Route 4 7 11 4 36 12 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 2 2 6 6 0 0 36 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part323)))))
private theorem part379 : Route 7 9 11 9 27 31 0 :=
  (Route.bc (Route.split 7 11 4 5 4 5 12 15 0 0 31 (Route.bc (Route.ab part378)) (Route.bc (Route.ab part327))))
private theorem part380 : Route 7 11 19 20 55 0 20 :=
  (Route.split 7 11 9 10 9 11 27 28 0 0 20 (Route.bc part379) (Route.bc part328))
private theorem part381 : Route 4 5 9 2 13 3 9 :=
  (Route.split 4 5 4 5 1 1 6 7 1 2 9 (Route.bc part88) part156)
private theorem part382 : Route 2 2 9 1 2 6 1 :=
  (Route.split 2 2 4 5 0 1 1 1 3 3 1 part81 part129)
private theorem part383 : Route 2 4 9 1 4 6 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 2 2 1 2 6 (Route.bc part382) (Route.bc part333)))
private theorem part384 : Route 4 4 9 2 3 12 6 :=
  (Route.ab (Route.bc (Route.split 4 9 2 2 1 1 6 6 3 3 3 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part383)))))
private theorem part385 : Route 4 6 9 3 18 2 9 :=
  (Route.bc (Route.split 4 9 2 4 1 2 6 12 3 6 2 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part384))))
private theorem part386 : Route 4 9 11 5 31 18 0 :=
  (Route.split 4 9 5 6 2 3 13 18 9 9 0 (Route.bc part381) (Route.bc part385))
private theorem part387 : Route 4 4 5 1 7 9 1 :=
  (Route.split 4 4 2 3 0 1 3 4 4 5 1 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part293)))
private theorem part388 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part4 part4)
private theorem part389 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part7 part22)
private theorem part390 : Route 2 5 6 1 10 1 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 4 6 2 2 1 (Route.bc (Route.ab part388)) (Route.bc part389)))
private theorem part391 : Route 4 5 6 2 9 2 8 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 1 1 4 4 9 (Route.bc (Route.ab part390)) (Route.bc (Route.ab part390)))))
private theorem part392 : Route 4 5 10 3 16 3 7 :=
  (Route.split 4 5 4 6 1 2 7 9 1 2 7 (Route.bc part387) part391)
private theorem part393 : Route 3 4 10 1 5 10 5 :=
  (Route.split 3 4 5 5 1 0 3 2 4 6 5 part167 part295)
private theorem part394 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part150) (Route.bc part151)))
private theorem part395 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part4) (Route.bc part35))
private theorem part396 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part395)))))
private theorem part397 : Route 3 4 6 1 3 4 6 :=
  (Route.split 3 4 3 3 0 1 1 2 3 1 6 (Route.bc part154) (Route.bc part396))
private theorem part398 : Route 3 4 10 2 4 7 5 :=
  (Route.split 3 4 4 6 1 1 1 3 3 4 5 part87 part397)
private theorem part399 : Route 4 6 10 3 17 3 10 :=
  (Route.bc (Route.split 4 10 3 3 1 2 10 7 5 5 3 (Route.bc (Route.ab part393)) (Route.bc (Route.ab part398))))
private theorem part400 : Route 4 10 11 6 33 17 0 :=
  (Route.split 4 10 5 6 3 3 16 17 7 10 0 (Route.bc part392) (Route.bc part399))
private theorem part401 : Route 4 11 19 11 64 0 12 :=
  (Route.split 4 11 9 10 5 6 31 33 0 0 12 (Route.bc part386) (Route.bc part400))
private theorem part402 : Route 8 11 19 22 53 0 24 :=
  (Route.ab (Route.bc (Route.split 11 19 4 4 11 11 0 0 12 12 53 (Route.bc (Route.ab part401)) (Route.bc (Route.ab part401)))))
private theorem part403 : Route 11 15 19 42 0 33 44 :=
  (Route.bc (Route.split 11 19 7 8 20 22 0 0 20 24 33 (Route.bc (Route.ab part380)) (Route.bc (Route.ab part402))))
private theorem part404 : Route 4 5 8 2 18 2 6 :=
  (Route.split 4 5 4 4 1 1 9 9 1 1 6 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part387)))
private theorem part405 : Route 5 5 8 3 4 17 6 :=
  (Route.split 5 5 3 5 1 2 2 2 6 11 6 (Route.bc (Route.ab part175)) (Route.bc part134))
private theorem part406 : Route 5 8 9 5 6 12 15 :=
  (Route.split 5 8 4 5 2 3 2 4 6 6 15 (Route.bc (Route.ab part404)) (Route.bc part405))
private theorem part407 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc part154) (Route.bc part154))
private theorem part408 : Route 3 4 9 0 3 9 7 :=
  (Route.split 3 4 3 6 0 0 1 2 3 6 7 (Route.bc part154) part407)
private theorem part409 : Route 3 4 4 2 2 2 4 :=
  (Route.split 3 4 2 2 1 1 1 1 1 1 4 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part36)))
private theorem part410 : Route 3 4 9 3 5 6 3 :=
  (Route.split 3 4 4 5 2 1 2 3 2 4 3 part409 part167)
private theorem part411 : Route 3 8 9 3 8 6 10 :=
  (Route.bc (Route.split 3 9 4 4 0 3 3 5 7 3 6 (Route.bc part408) (Route.bc part410)))
private theorem part412 : Route 6 8 9 6 5 12 20 :=
  (Route.ab (Route.bc (Route.split 8 9 3 3 3 3 6 6 10 10 5 (Route.bc (Route.ab part411)) (Route.bc (Route.ab part411)))))
private theorem part413 : Route 8 9 11 11 24 35 0 :=
  (Route.split 8 9 5 6 5 6 12 12 15 20 0 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part412)))
private theorem part414 : Route 9 11 15 21 65 0 14 :=
  (Route.split 9 11 7 8 10 11 30 35 0 0 14 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part413)))
private theorem part415 : Route 8 10 11 12 27 34 0 :=
  (Route.ab (Route.bc (Route.split 10 11 4 4 6 6 17 17 0 0 27 (Route.bc (Route.ab part400)) (Route.bc (Route.ab part400)))))
private theorem part416 : Route 10 11 15 23 63 0 16 :=
  (Route.split 10 11 7 8 11 12 29 34 0 0 16 (Route.bc (Route.ab part328)) (Route.bc (Route.ab part415)))
private theorem part417 : Route 11 15 19 44 0 30 42 :=
  (Route.split 11 15 9 10 21 23 0 0 14 16 42 (Route.bc (Route.ab part414)) (Route.bc (Route.ab part416)))
private theorem part418 : Route 11 15 38 86 0 63 0 :=
  (Route.split 11 15 19 19 42 44 0 0 33 30 0 part403 part417)
private theorem part419 : Route 11 26 38 149 0 0 0 :=
  (Route.bc (Route.split 11 38 11 15 63 86 0 0 0 0 0 (Route.bc part377) (Route.bc part418)))
theorem route_11_26_38 : Route 11 26 38 149 0 0 0 := part419

end RectangularH3.SplitRoute26
