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
private theorem part3 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part4 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part5 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part4)
private theorem part6 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part0 part5)
private theorem part7 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part6)))
private theorem part8 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part7))
private theorem part9 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part3) part8)
private theorem part10 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part2)
private theorem part11 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10))))
private theorem part12 : Route 1 3 5 0 9 2 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 3 6 0 0 2 (Route.bc (Route.ab part10)) (Route.bc part11)))
private theorem part13 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part12)))))
private theorem part14 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12)))))
private theorem part15 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part14))))
private theorem part16 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part17 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part16)) (Route.bc (Route.ab (Route.bc part16))))
private theorem part18 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part5) (Route.bc part1))
private theorem part19 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part16)))
private theorem part20 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part17 part19)
private theorem part21 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part22 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part16)
private theorem part23 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part7))))
private theorem part24 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part21) (Route.bc part23))
private theorem part25 : Route 2 4 5 2 5 3 0 :=
  (Route.split 2 4 2 3 1 1 2 3 1 2 0 (Route.bc (Route.ab part20)) (Route.bc part24))
private theorem part26 : Route 4 4 5 4 3 6 0 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 2 2 3 3 0 0 3 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25)))))
private theorem part27 : Route 4 5 7 5 14 0 2 :=
  (Route.split 4 5 3 4 1 4 8 6 0 0 2 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part26)))
private theorem part28 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part10) (Route.bc part10)))
private theorem part29 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part10) (Route.bc part28)))
private theorem part30 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part16)) part17)
private theorem part31 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part7)) (Route.bc part21))
private theorem part32 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part30)) (Route.bc part31))
private theorem part33 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part32)))))
private theorem part34 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part29)))))
private theorem part35 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part34))))
private theorem part36 : Route 3 5 7 2 17 0 4 :=
  (Route.split 3 5 3 4 1 1 7 10 0 0 4 (Route.bc (Route.ab part33)) (Route.bc part35))
private theorem part37 : Route 5 6 7 4 0 15 8 :=
  (Route.bc (Route.split 5 7 3 3 2 2 0 0 4 4 15 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part36))))
private theorem part38 : Route 5 7 10 9 0 10 10 :=
  (Route.split 5 7 4 6 5 4 0 0 2 8 10 (Route.bc (Route.ab part27)) (Route.bc part37))
private theorem part39 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22))))
private theorem part40 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part41 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part40)
private theorem part42 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part41)
private theorem part43 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part42) (Route.bc (Route.ab part2))))
private theorem part44 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part16)) (Route.ab part19))
private theorem part45 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part43)) (Route.bc part44)))
private theorem part46 : Route 2 3 5 1 2 3 2 :=
  (Route.split 2 3 2 3 0 1 0 2 2 1 2 (Route.bc part39) part45)
private theorem part47 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part48 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part47))
private theorem part49 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part47) part48)
private theorem part50 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part23) part31)
private theorem part51 : Route 3 3 5 2 1 3 3 :=
  (Route.bc (Route.split 3 5 1 2 0 2 0 1 2 1 3 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part50))))
private theorem part52 : Route 3 5 5 3 6 0 5 :=
  (Route.bc (Route.split 3 5 2 3 1 2 3 3 2 3 0 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part51))))
private theorem part53 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))
private theorem part54 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part53 part30)
private theorem part55 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part19 part30)
private theorem part56 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part54) (Route.bc part55)))
private theorem part57 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 1 3 0 2 0 1 2 3 3 (Route.bc (Route.ab part49)) (Route.bc part51)))
private theorem part58 : Route 4 5 5 3 6 0 8 :=
  (Route.bc (Route.split 4 5 2 3 1 2 3 3 3 5 0 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part57))))
private theorem part59 : Route 5 5 7 6 0 13 3 :=
  (Route.split 5 5 3 4 3 3 0 0 5 8 3 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part58)))
private theorem part60 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part40)) part1)
private theorem part61 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part60) (Route.bc part2)))
private theorem part62 : Route 2 2 3 1 2 2 0 :=
  (Route.bc (Route.split 2 3 1 1 0 1 2 0 0 0 2 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part7))))
private theorem part63 : Route 2 2 5 1 3 4 0 :=
  (Route.split 2 2 2 3 0 1 1 2 2 2 0 (Route.bc part17) part62)
private theorem part64 : Route 2 3 5 1 7 3 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part63))))
private theorem part65 : Route 3 5 5 2 8 0 6 :=
  (Route.split 3 5 2 3 1 1 3 5 0 0 6 (Route.bc (Route.ab part64)) (Route.bc part33))
private theorem part66 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part11))))
private theorem part67 : Route 2 4 5 1 10 3 0 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 6 0 0 3 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part66))))
private theorem part68 : Route 4 5 5 2 8 0 9 :=
  (Route.split 4 5 2 3 1 1 3 5 0 0 9 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part35)))
private theorem part69 : Route 5 5 7 4 0 15 6 :=
  (Route.split 5 5 3 4 2 2 0 0 6 9 6 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part68)))
private theorem part70 : Route 5 7 10 10 0 9 9 :=
  (Route.split 5 7 5 5 6 4 0 0 3 6 9 (Route.bc part59) (Route.bc part69))
private theorem part71 : Route 5 7 20 19 0 19 0 :=
  (Route.split 5 7 10 10 9 10 0 0 10 9 0 part38 part70)
private theorem part72 : Route 5 14 20 38 0 0 0 :=
  (Route.bc (Route.split 5 20 7 7 19 19 0 0 0 0 0 (Route.bc part71) (Route.bc part71)))
theorem route_5_14_20 : Route 5 14 20 38 0 0 0 := part72
private theorem part73 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part4 part40)
private theorem part74 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part40 (Route.ab part73))
private theorem part75 : Route 1 2 3 1 2 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part74)))
private theorem part76 : Route 1 3 3 1 3 0 1 :=
  (Route.split 1 3 1 2 0 1 1 2 0 0 1 (Route.bc part2) (Route.bc part75))
private theorem part77 : Route 1 3 5 1 5 2 0 :=
  (Route.split 1 3 2 3 0 1 2 3 1 1 0 (Route.bc part43) (Route.bc part76))
private theorem part78 : Route 2 3 5 1 5 5 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 2 3 0 0 5 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part29)))))
private theorem part79 : Route 3 4 5 2 9 4 0 :=
  (Route.bc (Route.split 3 5 2 2 1 1 5 4 0 0 4 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part32))))
private theorem part80 : Route 4 5 5 3 7 0 8 :=
  (Route.split 4 5 2 3 1 2 3 4 0 0 8 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part79)))
private theorem part81 : Route 5 5 8 6 0 16 4 :=
  (Route.split 5 5 4 4 3 3 0 0 8 8 4 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part80)))
private theorem part82 : Route 5 5 15 10 0 31 0 :=
  (Route.split 5 5 7 8 4 6 0 0 15 16 0 part69 part81)
private theorem part83 : Route 5 10 15 20 0 21 0 :=
  (Route.bc (Route.split 5 15 5 5 10 10 0 0 0 0 21 (Route.bc part82) (Route.bc part82)))
private theorem part84 : Route 5 7 11 10 0 11 9 :=
  (Route.split 5 7 5 6 6 4 0 0 3 8 9 (Route.bc part59) (Route.bc part37))
private theorem part85 : Route 4 5 6 2 10 0 9 :=
  (Route.split 4 5 3 3 1 1 5 5 0 0 9 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35)))
private theorem part86 : Route 4 5 11 5 16 0 6 :=
  (Route.split 4 5 5 6 3 2 6 10 0 0 6 part58 part85)
private theorem part87 : Route 4 5 6 3 9 0 8 :=
  (Route.split 4 5 3 3 1 2 5 4 0 0 8 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part79)))
private theorem part88 : Route 4 5 11 6 15 0 5 :=
  (Route.split 4 5 5 6 3 3 6 9 0 0 5 part58 part87)
private theorem part89 : Route 5 8 11 11 0 10 11 :=
  (Route.bc (Route.split 5 11 4 4 5 6 0 0 6 5 10 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part88))))
private theorem part90 : Route 5 11 15 21 0 20 0 :=
  (Route.split 5 11 7 8 10 11 0 0 9 11 0 (Route.bc part84) (Route.bc part89))
private theorem part91 : Route 5 15 21 41 0 0 0 :=
  (Route.split 5 15 10 11 20 21 0 0 0 0 0 (Route.bc part83) (Route.bc part90))
theorem route_5_15_21 : Route 5 15 21 41 0 0 0 := part91
private theorem part92 : Route 3 5 8 3 19 0 3 :=
  (Route.split 3 5 4 4 1 2 10 9 0 0 3 (Route.bc part35) (Route.bc part79))
private theorem part93 : Route 3 4 5 2 8 4 0 :=
  (Route.bc (Route.split 3 5 2 2 1 1 4 4 0 0 4 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part32))))
private theorem part94 : Route 3 5 8 3 18 0 3 :=
  (Route.split 3 5 4 4 2 1 8 10 0 0 3 (Route.bc part93) (Route.bc part35))
private theorem part95 : Route 3 5 16 6 37 0 0 :=
  (Route.split 3 5 8 8 3 3 19 18 0 0 0 part92 part94)
private theorem part96 : Route 5 7 9 6 0 12 13 :=
  (Route.split 5 7 3 6 2 4 0 0 4 8 13 (Route.bc (Route.ab part36)) (Route.bc part37))
private theorem part97 : Route 5 7 19 15 0 22 4 :=
  (Route.split 5 7 9 10 6 9 0 0 12 10 4 part96 part38)
private theorem part98 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part53 part19)
private theorem part99 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 1 0 0 1 3 4 1 part98 part54)
private theorem part100 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part3))
private theorem part101 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100)))))
private theorem part102 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part47)) (Route.bc part44))
private theorem part103 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part101 part102)
private theorem part104 : Route 2 3 9 1 15 1 1 :=
  (Route.split 2 3 3 6 0 1 6 9 0 1 1 part101 part103)
private theorem part105 : Route 2 5 9 2 22 0 2 :=
  (Route.bc (Route.split 2 9 2 3 1 1 7 15 1 1 0 (Route.bc (Route.ab part99)) (Route.bc part104)))
private theorem part106 : Route 4 5 9 4 20 0 4 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 2 0 0 2 2 20 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part105)))))
private theorem part107 : Route 3 5 5 2 11 0 4 :=
  (Route.split 3 5 2 3 1 1 4 7 0 0 4 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part33)))
private theorem part108 : Route 3 5 9 3 21 0 3 :=
  (Route.split 3 5 4 5 1 2 10 11 0 0 3 (Route.bc part35) part107)
private theorem part109 : Route 5 5 9 5 0 19 5 :=
  (Route.bc (Route.split 5 9 2 3 2 3 0 0 2 3 19 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part108))))
private theorem part110 : Route 5 9 9 9 0 9 15 :=
  (Route.split 5 9 4 5 4 5 0 0 4 5 15 (Route.bc (Route.ab part106)) (Route.bc part109))
private theorem part111 : Route 2 2 5 2 1 2 0 :=
  (Route.split 2 2 2 3 1 1 0 1 1 1 0 part19 part44)
private theorem part112 : Route 2 5 5 3 10 0 0 :=
  (Route.split 2 5 2 3 2 1 2 8 0 0 0 (Route.bc (Route.ab part111)) (Route.bc part13))
private theorem part113 : Route 5 5 5 5 0 4 8 :=
  (Route.split 5 5 2 3 3 2 0 0 0 4 8 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part107)))
private theorem part114 : Route 5 5 9 8 0 16 1 :=
  (Route.split 5 5 4 5 3 5 0 0 8 8 1 (Route.bc (Route.ab part58)) (Route.bc part113))
private theorem part115 : Route 5 9 10 13 0 6 11 :=
  (Route.split 5 9 5 5 8 5 0 0 1 5 11 (Route.bc part114) (Route.bc part109))
private theorem part116 : Route 5 9 19 22 0 15 2 :=
  (Route.split 5 9 9 10 9 13 0 0 9 6 2 part110 part115)
private theorem part117 : Route 5 16 19 37 0 0 6 :=
  (Route.bc (Route.split 5 19 7 9 15 22 0 0 4 2 0 (Route.bc part97) (Route.bc part116)))
private theorem part118 : Route 5 16 22 43 0 0 0 :=
  (Route.split 5 16 3 19 6 37 0 0 0 0 0 (Route.bc (Route.ab part95)) part117)
theorem route_5_16_22 : Route 5 16 22 43 0 0 0 := part118

end RectangularH3.SplitRoute26
