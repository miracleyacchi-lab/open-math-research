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
private theorem part3 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part2)
private theorem part4 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part3) (Route.bc part3)))
private theorem part5 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part3) (Route.bc part4)))
private theorem part6 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))))
private theorem part7 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part8 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part7)) (Route.bc (Route.ab (Route.bc part7))))
private theorem part9 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part7)) part8)
private theorem part10 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part11 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part10)
private theorem part12 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part0 part11)
private theorem part13 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part12)))
private theorem part14 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part15 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part13)) (Route.bc part14))
private theorem part16 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part9)) (Route.bc part15))
private theorem part17 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part16)))))
private theorem part18 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part17)))
private theorem part19 : Route 3 5 5 2 11 0 4 :=
  (Route.split 3 5 2 3 1 1 4 7 0 0 4 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part17)))
private theorem part20 : Route 3 5 10 3 24 0 3 :=
  (Route.split 3 5 5 5 1 2 13 11 0 0 3 part18 part19)
private theorem part21 : Route 5 6 10 6 0 21 6 :=
  (Route.bc (Route.split 5 10 3 3 3 3 0 0 3 3 21 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part23 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part22)) part1)
private theorem part24 : Route 1 1 5 0 3 3 0 :=
  (Route.split 1 1 2 3 0 0 1 2 1 2 0 part1 part23)
private theorem part25 : Route 1 2 5 0 5 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 2 0 0 3 (Route.bc part24) (Route.bc part3)))
private theorem part26 : Route 2 2 5 0 5 6 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 0 3 3 0 0 5 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25)))))
private theorem part27 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part7)
private theorem part28 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part27))))
private theorem part29 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part23) (Route.bc part2)))
private theorem part30 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part29)) (Route.bc part14))
private theorem part31 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part28)) (Route.bc part30))
private theorem part32 : Route 2 5 5 0 14 0 5 :=
  (Route.split 2 5 2 3 0 0 6 8 0 0 5 (Route.bc (Route.ab part26)) (Route.bc part31))
private theorem part33 : Route 2 2 5 0 4 6 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 0 3 3 0 0 4 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4)))))
private theorem part34 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part22)
private theorem part35 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part34)
private theorem part36 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 1 0 0 0 0 1 0 part11 part35)
private theorem part37 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 1 3 0 0 0 1 (Route.bc (Route.ab part3)) (Route.bc part36)))
private theorem part38 : Route 2 2 5 1 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 1 0 1 3 0 0 3 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part4)))))
private theorem part39 : Route 2 3 5 1 7 3 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part38))))
private theorem part40 : Route 2 5 5 1 13 0 3 :=
  (Route.split 2 5 2 3 0 1 6 7 0 0 3 (Route.bc (Route.ab part33)) (Route.bc part39))
private theorem part41 : Route 4 5 5 1 13 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 1 0 0 5 3 13 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part40)))))
private theorem part42 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part7)))
private theorem part43 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part42)) part14)
private theorem part44 : Route 2 4 5 1 8 4 0 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 5 0 0 4 (Route.bc part38) (Route.bc part43)))
private theorem part45 : Route 3 4 5 1 8 7 0 :=
  (Route.bc (Route.split 3 5 2 2 0 1 5 3 0 0 7 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part39))))
private theorem part46 : Route 4 5 5 2 11 0 7 :=
  (Route.split 4 5 2 3 1 1 4 7 0 0 7 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part45)))
private theorem part47 : Route 4 5 10 3 24 0 6 :=
  (Route.split 4 5 5 5 1 2 13 11 0 0 6 part41 part46)
private theorem part48 : Route 5 7 10 6 0 21 9 :=
  (Route.bc (Route.split 5 10 3 4 3 3 0 0 3 6 21 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part47))))
private theorem part49 : Route 5 10 13 12 0 15 15 :=
  (Route.split 5 10 6 7 6 6 0 0 6 9 15 (Route.bc part21) (Route.bc part48))
private theorem part50 : Route 3 5 6 2 14 0 4 :=
  (Route.split 3 5 3 3 1 1 7 7 0 0 4 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17)))
private theorem part51 : Route 3 5 11 4 25 0 2 :=
  (Route.split 3 5 5 6 2 2 11 14 0 0 2 part19 part50)
private theorem part52 : Route 5 6 11 8 0 21 4 :=
  (Route.bc (Route.split 5 11 3 3 4 4 0 0 2 2 21 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part51))))
private theorem part53 : Route 5 5 7 2 0 13 12 :=
  (Route.split 5 5 3 4 1 1 0 0 5 8 12 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part41)))
private theorem part54 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part13))))
private theorem part55 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part42 part8)
private theorem part56 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part54 part55)
private theorem part57 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part28 part55)
private theorem part58 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part57) (Route.bc part56)))
private theorem part59 : Route 2 6 7 2 3 4 4 :=
  (Route.bc (Route.split 2 7 2 4 1 1 1 2 1 3 4 (Route.bc part56) (Route.bc part58)))
private theorem part60 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part27)) (Route.bc part14))
private theorem part61 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part14) (Route.bc part14))
private theorem part62 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part60 part61)
private theorem part63 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part15)))
private theorem part64 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part65 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part64))))
private theorem part66 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part11) (Route.bc part1))
private theorem part67 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part7)))
private theorem part68 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part7)) (Route.ab part67))
private theorem part69 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part65)) (Route.bc part68))
private theorem part70 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part69)))
private theorem part71 : Route 3 4 7 3 1 6 3 :=
  (Route.split 3 4 3 4 2 1 0 1 2 4 3 (Route.bc part63) part70)
private theorem part72 : Route 3 6 7 3 2 6 6 :=
  (Route.bc (Route.split 3 7 2 4 0 3 1 1 3 3 6 (Route.bc (Route.ab part62)) (Route.bc part71)))
private theorem part73 : Route 5 6 7 5 0 10 10 :=
  (Route.ab (Route.bc (Route.split 6 7 2 3 2 3 4 6 4 6 0 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part72)))))
private theorem part74 : Route 5 7 11 7 0 22 8 :=
  (Route.split 5 7 5 6 2 5 0 0 12 10 8 (Route.bc part53) (Route.bc part73))
private theorem part75 : Route 5 11 13 15 0 12 14 :=
  (Route.split 5 11 6 7 8 7 0 0 4 8 14 (Route.bc part52) (Route.bc part74))
private theorem part76 : Route 5 13 21 27 0 29 0 :=
  (Route.split 5 13 10 11 12 15 0 0 15 14 0 (Route.bc part49) (Route.bc part75))
private theorem part77 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part42 part54)
private theorem part78 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part42 part9)
private theorem part79 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 5 5 1 0 0 1 4 4 1 part77 part78)
private theorem part80 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part64))
private theorem part81 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part64) part80)
private theorem part82 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part81)))))
private theorem part83 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part84 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part83)) (Route.bc part68))
private theorem part85 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part65)) part84)
private theorem part86 : Route 2 3 10 1 17 1 1 :=
  (Route.split 2 3 5 5 0 1 10 7 0 1 1 part82 part85)
private theorem part87 : Route 2 5 10 2 25 0 2 :=
  (Route.bc (Route.split 2 10 2 3 1 1 8 17 1 1 0 (Route.bc (Route.ab part79)) (Route.bc part86)))
private theorem part88 : Route 4 5 10 4 23 0 4 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 2 2 0 0 2 2 23 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part87)))))
private theorem part89 : Route 5 7 10 7 0 20 7 :=
  (Route.bc (Route.split 5 10 3 4 3 4 0 0 3 4 20 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part88))))
private theorem part90 : Route 5 10 14 13 0 16 14 :=
  (Route.split 5 10 7 7 6 7 0 0 9 7 14 (Route.bc part48) (Route.bc part89))
private theorem part91 : Route 5 5 6 4 0 8 9 :=
  (Route.split 5 5 3 3 2 2 0 0 4 4 9 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19)))
private theorem part92 : Route 2 5 5 1 10 0 4 :=
  (Route.split 2 5 2 3 0 1 5 5 0 0 4 (Route.bc part43) (Route.bc part16))
private theorem part93 : Route 2 5 8 2 15 0 3 :=
  (Route.split 2 5 3 5 1 1 5 10 0 0 3 (Route.bc part16) part92)
private theorem part94 : Route 3 5 5 1 10 0 7 :=
  (Route.split 3 5 2 3 0 1 5 5 0 0 7 (Route.bc (Route.ab part31)) (Route.bc part17))
private theorem part95 : Route 3 5 8 2 15 0 6 :=
  (Route.split 3 5 3 5 1 1 5 10 0 0 6 (Route.bc part17) part94)
private theorem part96 : Route 5 5 8 4 0 13 9 :=
  (Route.bc (Route.split 5 8 2 3 2 2 0 0 3 6 13 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part95))))
private theorem part97 : Route 5 5 14 8 0 21 5 :=
  (Route.split 5 5 6 8 4 4 0 0 8 13 5 part91 part96)
private theorem part98 : Route 3 5 6 2 10 0 6 :=
  (Route.split 3 5 3 3 1 1 5 5 0 0 6 (Route.bc part17) (Route.bc part17))
private theorem part99 : Route 3 5 14 4 25 0 4 :=
  (Route.split 3 5 6 8 2 2 10 15 0 0 4 part98 part95)
private theorem part100 : Route 5 6 14 8 0 21 8 :=
  (Route.bc (Route.split 5 14 3 3 4 4 0 0 4 4 21 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part99))))
private theorem part101 : Route 5 11 14 16 0 13 13 :=
  (Route.bc (Route.split 5 14 5 6 8 8 0 0 5 8 13 (Route.bc part97) (Route.bc part100)))
private theorem part102 : Route 5 14 21 29 0 27 0 :=
  (Route.split 5 14 10 11 13 16 0 0 14 13 0 (Route.bc part90) (Route.bc part101))
private theorem part103 : Route 5 21 27 56 0 0 0 :=
  (Route.split 5 21 13 14 27 29 0 0 0 0 0 (Route.bc part76) (Route.bc part102))
theorem route_5_21_27 : Route 5 21 27 56 0 0 0 := part103

end RectangularH3.SplitRoute26
