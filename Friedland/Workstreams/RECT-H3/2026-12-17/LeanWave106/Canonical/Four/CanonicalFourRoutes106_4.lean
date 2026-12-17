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
private theorem part5 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part6 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part7 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part8 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part6 part7)
private theorem part9 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part8)
private theorem part10 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 0 1 0 part5 part9)
private theorem part11 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 0 3 0 0 1 (Route.bc part10) (Route.bc (Route.ab part3))))
private theorem part12 : Route 2 2 5 1 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 1 3 1 0 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part11)))))
private theorem part13 : Route 2 3 5 1 7 3 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part12))))
private theorem part14 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part15 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab (Route.bc part14))))
private theorem part16 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part14)) part15)
private theorem part17 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part18 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part17))
private theorem part19 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part18)) (Route.bc (Route.ab (Route.bc part18))))))
private theorem part20 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part16)) part19)
private theorem part21 : Route 3 4 5 1 6 7 1 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 3 0 1 7 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part14)
private theorem part23 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part24 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part23))
private theorem part25 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part22) (Route.bc part24))
private theorem part26 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part6)
private theorem part27 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part26) (Route.bc part1))
private theorem part28 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part27)
private theorem part29 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part30 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part28)) (Route.bc part29))
private theorem part31 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part16)) (Route.bc part30))
private theorem part32 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part31)))))
private theorem part33 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part20)) (Route.bc part32))
private theorem part34 : Route 3 5 9 2 14 2 6 :=
  (Route.split 3 5 4 5 1 1 6 8 1 1 6 (Route.bc part21) part33)
private theorem part35 : Route 5 6 9 4 4 12 12 :=
  (Route.bc (Route.split 5 9 3 3 2 2 2 2 6 6 12 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34))))
private theorem part36 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14)))
private theorem part37 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part36 part15)
private theorem part38 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part15 part16)
private theorem part39 : Route 2 2 9 0 3 6 2 :=
  (Route.split 2 2 4 5 0 0 1 2 3 3 2 part37 part38)
private theorem part40 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part28))))
private theorem part41 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part29) (Route.bc part40))
private theorem part42 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part22)) (Route.bc part29))
private theorem part43 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part29) part42)
private theorem part44 : Route 2 3 9 1 9 2 2 :=
  (Route.split 2 3 4 5 1 0 3 6 1 1 2 part41 part43)
private theorem part45 : Route 2 5 9 1 15 2 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 6 9 2 2 2 (Route.bc (Route.ab part39)) (Route.bc part44)))
private theorem part46 : Route 4 5 9 2 14 4 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 2 2 4 4 14 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part45)))))
private theorem part47 : Route 5 7 9 4 6 12 14 :=
  (Route.bc (Route.split 5 9 3 4 2 2 2 4 6 8 12 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part46))))
private theorem part48 : Route 5 9 13 8 10 26 8 :=
  (Route.split 5 9 6 7 4 4 4 6 12 14 8 (Route.bc part35) (Route.bc part47))
private theorem part49 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part16) (Route.bc part16))
private theorem part50 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part23) (Route.bc part23))
private theorem part51 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part41))))
private theorem part52 : Route 3 4 5 1 7 6 1 :=
  (Route.split 3 4 2 3 0 1 4 3 2 4 1 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part51)))
private theorem part53 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part7)
private theorem part54 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part7 (Route.ab part8))
private theorem part55 : Route 1 1 5 1 1 2 0 :=
  (Route.split 1 1 2 3 0 1 0 1 1 1 0 part53 part54)
private theorem part56 : Route 1 2 5 1 5 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 1 3 2 0 0 1 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part55))))
private theorem part57 : Route 1 3 5 1 8 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 1 3 5 0 0 1 (Route.bc (Route.ab part3)) (Route.bc part56)))
private theorem part58 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part22) (Route.bc part18))
private theorem part59 : Route 2 3 5 1 8 3 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 1 2 0 0 8 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part58)))))
private theorem part60 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58)))))
private theorem part61 : Route 3 4 5 1 7 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 4 0 0 8 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part60))))
private theorem part62 : Route 4 5 6 2 14 1 6 :=
  (Route.split 4 5 3 3 1 1 6 8 1 0 6 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part61)))
private theorem part63 : Route 5 5 6 2 2 14 7 :=
  (Route.split 5 5 3 3 1 1 1 1 7 7 7 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))
private theorem part64 : Route 5 6 9 4 3 13 12 :=
  (Route.split 5 6 4 5 2 2 1 2 6 7 12 (Route.bc (Route.ab part62)) (Route.bc part63))
private theorem part65 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22))))
private theorem part66 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part65) (Route.bc part40))
private theorem part67 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part65) part42)
private theorem part68 : Route 2 3 9 1 3 6 2 :=
  (Route.split 2 3 4 5 1 0 0 3 3 3 2 part66 part67)
private theorem part69 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part14)))
private theorem part70 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part69 part16)
private theorem part71 : Route 2 2 9 1 2 6 1 :=
  (Route.split 2 2 4 5 0 1 1 1 3 3 1 part37 part70)
private theorem part72 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part36 part16)
private theorem part73 : Route 2 2 9 0 2 7 2 :=
  (Route.split 2 2 4 5 0 0 1 1 3 4 2 part37 part72)
private theorem part74 : Route 2 4 9 1 4 6 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 2 2 1 2 6 (Route.bc part71) (Route.bc part73)))
private theorem part75 : Route 2 7 9 2 7 5 5 :=
  (Route.bc (Route.split 2 9 3 4 1 1 3 4 2 3 5 (Route.bc part68) (Route.bc part74)))
private theorem part76 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part7)) part1)
private theorem part77 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part76) (Route.bc part2)))
private theorem part78 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part77)) (Route.bc part29))
private theorem part79 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part42))))
private theorem part80 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part78)) part79)
private theorem part81 : Route 3 3 9 1 2 9 4 :=
  (Route.split 3 3 4 5 1 0 1 1 3 6 4 part51 part80)
private theorem part82 : Route 3 4 9 2 4 8 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 2 2 2 2 8 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part44))))
private theorem part83 : Route 3 7 9 3 6 7 8 :=
  (Route.bc (Route.split 3 9 3 4 1 2 2 4 4 4 7 (Route.bc part81) (Route.bc part82)))
private theorem part84 : Route 5 7 9 5 4 12 13 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 2 3 5 7 5 8 4 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part83)))))
private theorem part85 : Route 5 9 13 9 7 25 8 :=
  (Route.split 5 9 6 7 4 5 3 4 12 13 8 (Route.bc part64) (Route.bc part84))
private theorem part86 : Route 5 13 18 17 17 16 17 :=
  (Route.split 5 13 9 9 8 9 10 7 8 8 17 (Route.bc part48) (Route.bc part85))
private theorem part87 : Route 3 4 5 0 8 9 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 4 0 0 9 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part60))))
private theorem part88 : Route 4 5 6 1 15 1 7 :=
  (Route.split 4 5 3 3 0 1 9 6 0 1 7 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part52)))
private theorem part89 : Route 5 6 9 3 3 14 13 :=
  (Route.split 5 6 4 5 1 2 1 2 7 7 13 (Route.bc (Route.ab part88)) (Route.bc part63))
private theorem part90 : Route 5 9 13 8 7 26 9 :=
  (Route.split 5 9 6 7 3 5 3 4 13 13 9 (Route.bc part89) (Route.bc part84))
private theorem part91 : Route 5 6 10 4 4 14 12 :=
  (Route.split 5 6 5 5 2 2 2 2 7 7 12 (Route.bc part63) (Route.bc part63))
private theorem part92 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part15) (Route.bc part15))
private theorem part93 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17))))
private theorem part94 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part14)) (Route.ab part69))
private theorem part95 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part93)) (Route.bc part94))
private theorem part96 : Route 2 4 5 1 9 2 1 :=
  (Route.split 2 4 2 3 0 1 4 5 1 1 1 (Route.bc (Route.ab part92)) (Route.bc part95))
private theorem part97 : Route 2 5 7 1 17 2 2 :=
  (Route.split 2 5 3 4 0 1 8 9 1 1 2 (Route.bc part20) (Route.bc part96))
private theorem part98 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part28))
private theorem part99 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part17) part98)
private theorem part100 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part58)))))
private theorem part101 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part100))))
private theorem part102 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part24)) (Route.bc (Route.ab (Route.bc part24))))))
private theorem part103 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part94) part102)
private theorem part104 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part16)) (Route.bc part42))
private theorem part105 : Route 3 4 5 1 8 4 2 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 5 1 1 4 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part104))))
private theorem part106 : Route 3 5 7 2 16 2 3 :=
  (Route.split 3 5 3 4 1 1 8 8 0 2 3 (Route.bc (Route.ab part101)) (Route.bc part105))
private theorem part107 : Route 5 5 7 3 4 15 5 :=
  (Route.bc (Route.split 5 7 2 3 1 2 2 2 2 3 15 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part106))))
private theorem part108 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part65 part37)
private theorem part109 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part53))
private theorem part110 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part109 part14)
private theorem part111 : Route 1 2 7 0 6 1 1 :=
  (Route.split 1 2 3 4 0 0 3 3 0 1 1 part22 part110)
private theorem part112 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part40 part37)
private theorem part113 : Route 2 3 7 1 2 5 2 :=
  (Route.bc (Route.split 2 7 1 2 0 1 1 1 1 1 5 (Route.bc (Route.ab part111)) (Route.bc part112)))
private theorem part114 : Route 2 5 7 1 3 5 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 1 2 2 2 5 (Route.bc part108) (Route.bc part113)))
private theorem part115 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18)))))
private theorem part116 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part115 part95)
private theorem part117 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24)))))
private theorem part118 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part42)))
private theorem part119 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part79) part118)
private theorem part120 : Route 3 5 7 1 3 11 4 :=
  (Route.bc (Route.split 3 7 2 3 1 0 1 2 1 3 11 (Route.bc (Route.ab part116)) (Route.bc part119)))
private theorem part121 : Route 5 5 7 2 2 16 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 1 1 5 11 4 4 2 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part120)))))
private theorem part122 : Route 5 7 10 5 6 13 13 :=
  (Route.split 5 7 5 5 3 2 4 2 5 8 13 (Route.bc part107) (Route.bc part121))
private theorem part123 : Route 5 10 13 9 10 25 9 :=
  (Route.split 5 10 6 7 4 5 4 6 12 13 9 (Route.bc part91) (Route.bc part122))
private theorem part124 : Route 5 13 19 17 17 18 17 :=
  (Route.split 5 13 9 10 8 9 7 10 9 9 17 (Route.bc part90) (Route.bc part123))
private theorem part125 : Route 5 13 37 34 34 34 0 :=
  (Route.split 5 13 18 19 17 17 17 17 16 18 0 part86 part124)
private theorem part126 : Route 5 26 37 68 68 0 0 :=
  (Route.bc (Route.split 5 37 13 13 34 34 34 34 0 0 0 (Route.bc part125) (Route.bc part125)))
private theorem part127 : Route 10 26 37 136 0 0 0 :=
  (Route.ab (Route.bc (Route.split 26 37 5 5 68 68 0 0 0 0 0 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part126)))))
theorem route_10_26_37 : Route 10 26 37 136 0 0 0 := part127
private theorem part128 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part102))))
private theorem part129 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part30)) part128)
private theorem part130 : Route 3 5 5 1 8 2 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 5 3 3 2 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part129))))
private theorem part131 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part109)) (Route.bc part15))
private theorem part132 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 2 3 0 1 2 3 1 0 2 (Route.bc part131) part30)
private theorem part133 : Route 2 5 5 1 8 1 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 3 5 2 2 1 (Route.bc (Route.ab part38)) (Route.bc part132)))
private theorem part134 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part23) part24)
private theorem part135 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part7 (Route.ab part7))
private theorem part136 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part135)
private theorem part137 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part53)
private theorem part138 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part137) (Route.bc (Route.ab part2))))
private theorem part139 : Route 1 3 3 0 3 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 0 1 2 1 1 1 (Route.bc part136) (Route.bc part138)))
private theorem part140 : Route 1 3 5 0 5 1 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 1 2 (Route.bc part23) part139)
private theorem part141 : Route 2 3 5 0 5 1 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 1 2 2 5 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part140)))))
private theorem part142 : Route 2 5 5 0 9 1 6 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 5 2 4 1 (Route.bc (Route.ab part72)) (Route.bc part141)))
private theorem part143 : Route 4 5 5 1 8 2 10 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 0 1 1 4 6 8 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part142)))))
private theorem part144 : Route 5 5 7 2 4 16 7 :=
  (Route.split 5 5 3 4 1 1 2 2 6 10 7 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part143)))
private theorem part145 : Route 5 5 13 4 6 30 5 :=
  (Route.split 5 5 6 7 2 2 2 4 14 16 5 part63 part144)
private theorem part146 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part14 part138)
private theorem part147 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part146)) (Route.bc part70)))
private theorem part148 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part131)))
private theorem part149 : Route 1 3 3 0 2 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 0 0 2 1 1 1 (Route.bc part137) (Route.bc part138)))
private theorem part150 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part9) (Route.bc part2)))
private theorem part151 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part138)))))
private theorem part152 : Route 2 3 3 1 1 2 2 :=
  (Route.split 2 3 1 2 0 1 0 1 1 1 2 (Route.bc (Route.ab part22)) (Route.bc part151))
private theorem part153 : Route 3 3 3 1 1 3 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 2 0 1 1 2 2 2 1 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part152)))))
private theorem part154 : Route 3 3 5 1 2 5 4 :=
  (Route.split 3 3 2 3 0 1 1 1 2 3 4 (Route.bc (Route.ab part148)) part153)
private theorem part155 : Route 3 5 5 2 8 1 6 :=
  (Route.bc (Route.split 3 5 2 3 1 1 3 5 2 4 1 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part154))))
private theorem part156 : Route 2 3 5 0 2 4 3 :=
  (Route.bc (Route.split 2 5 1 2 0 0 1 1 1 2 4 (Route.bc (Route.ab part146)) (Route.bc part72)))
private theorem part157 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part2) (Route.bc part77))
private theorem part158 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part30))))
private theorem part159 : Route 3 3 5 1 1 5 4 :=
  (Route.split 3 3 2 3 0 1 1 0 2 3 4 (Route.bc (Route.ab part148)) part158)
private theorem part160 : Route 3 5 5 1 9 1 7 :=
  (Route.bc (Route.split 3 5 2 3 0 1 4 5 3 4 1 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part159))))
private theorem part161 : Route 5 5 6 3 2 13 7 :=
  (Route.split 5 5 3 3 2 1 1 1 6 7 7 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part160)))
private theorem part162 : Route 5 5 13 5 4 29 5 :=
  (Route.split 5 5 6 7 3 2 2 2 13 16 5 part161 part121)
private theorem part163 : Route 5 10 13 9 10 25 10 :=
  (Route.bc (Route.split 5 13 5 5 4 5 6 4 5 5 25 (Route.bc part145) (Route.bc part162)))
private theorem part164 : Route 5 13 19 17 17 19 17 :=
  (Route.split 5 13 9 10 8 9 7 10 9 10 17 (Route.bc part90) (Route.bc part163))
private theorem part165 : Route 5 13 38 34 34 37 0 :=
  (Route.split 5 13 19 19 17 17 17 17 18 19 0 part124 part164)
private theorem part166 : Route 5 13 38 34 34 36 0 :=
  (Route.split 5 13 19 19 17 17 17 17 18 18 0 part124 part124)
private theorem part167 : Route 10 13 38 68 0 73 0 :=
  (Route.ab (Route.bc (Route.split 13 38 5 5 34 34 37 36 0 0 0 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part166)))))
private theorem part168 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part4) (Route.bc part25))
private theorem part169 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part72)) (Route.bc part43)))
private theorem part170 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part169)))))
private theorem part171 : Route 3 5 10 1 18 2 7 :=
  (Route.split 3 5 5 5 1 0 8 10 1 1 7 part33 part170)
private theorem part172 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part37) (Route.bc part37)))
private theorem part173 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part29) (Route.bc part29))
private theorem part174 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part95)))
private theorem part175 : Route 4 4 5 1 7 9 1 :=
  (Route.split 4 4 2 3 0 1 3 4 4 5 1 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part174)))
private theorem part176 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part16 part16)
private theorem part177 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part42 part30)
private theorem part178 : Route 2 5 6 1 10 1 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 4 6 2 2 1 (Route.bc (Route.ab part176)) (Route.bc part177)))
private theorem part179 : Route 4 5 6 2 9 2 8 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 1 1 4 4 9 (Route.bc (Route.ab part178)) (Route.bc (Route.ab part178)))))
private theorem part180 : Route 4 5 10 3 16 3 7 :=
  (Route.split 4 5 4 6 1 2 7 9 1 2 7 (Route.bc part175) part179)
private theorem part181 : Route 5 7 10 4 5 15 14 :=
  (Route.bc (Route.split 5 10 3 4 1 3 2 3 7 7 15 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part180))))
private theorem part182 : Route 5 7 19 9 9 27 9 :=
  (Route.split 5 7 9 10 5 4 4 5 12 15 9 part84 part181)
private theorem part183 : Route 5 14 19 18 18 18 18 :=
  (Route.bc (Route.split 5 19 7 7 9 9 9 9 9 9 18 (Route.bc part182) (Route.bc part182)))
private theorem part184 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part131) (Route.bc part29))
private theorem part185 : Route 2 3 5 0 5 2 3 :=
  (Route.split 2 3 2 3 0 0 2 3 1 1 3 (Route.bc part131) part42)
private theorem part186 : Route 2 3 9 0 10 3 3 :=
  (Route.split 2 3 4 5 0 0 5 5 1 2 3 part184 part185)
private theorem part187 : Route 3 4 9 1 5 9 5 :=
  (Route.bc (Route.split 3 9 2 2 0 1 3 2 3 2 9 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part44))))
private theorem part188 : Route 3 7 9 2 7 8 9 :=
  (Route.bc (Route.split 3 9 3 4 1 1 2 5 4 5 8 (Route.bc part81) (Route.bc part187)))
private theorem part189 : Route 5 7 9 4 5 13 14 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 2 2 5 8 5 9 5 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part188)))))
private theorem part190 : Route 5 7 19 9 11 26 9 :=
  (Route.split 5 7 9 10 4 5 5 6 13 13 9 part189 part122)
private theorem part191 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part50)))))
private theorem part192 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part191))))
private theorem part193 : Route 4 4 5 1 6 10 1 :=
  (Route.split 4 4 2 3 0 1 3 3 4 6 1 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part192)))
private theorem part194 : Route 4 5 7 2 17 2 5 :=
  (Route.split 4 5 3 4 1 1 7 10 1 1 5 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part193)))
private theorem part195 : Route 3 5 5 2 8 0 6 :=
  (Route.split 3 5 2 3 1 1 3 5 0 0 6 (Route.bc (Route.ab part13)) (Route.bc part32))
private theorem part196 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part168)))))
private theorem part197 : Route 4 5 5 0 10 1 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 6 5 10 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part169)))))
private theorem part198 : Route 5 5 7 2 1 17 8 :=
  (Route.split 5 5 3 4 2 0 0 1 6 11 8 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part197)))
private theorem part199 : Route 5 7 9 4 3 13 15 :=
  (Route.split 5 7 4 5 2 2 2 1 5 8 15 (Route.bc (Route.ab part194)) (Route.bc part198))
private theorem part200 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part101)))
private theorem part201 : Route 3 5 7 1 18 2 4 :=
  (Route.split 3 5 2 5 0 1 5 13 1 1 4 (Route.bc (Route.ab part104)) part200)
private theorem part202 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25)))))
private theorem part203 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part202))))
private theorem part204 : Route 3 5 7 2 17 0 4 :=
  (Route.split 3 5 3 4 1 1 7 10 0 0 4 (Route.bc (Route.ab part32)) (Route.bc part203))
private theorem part205 : Route 5 6 7 3 2 16 8 :=
  (Route.bc (Route.split 5 7 3 3 1 2 2 0 4 4 16 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part204))))
private theorem part206 : Route 5 7 10 5 4 13 14 :=
  (Route.split 5 7 4 6 2 3 2 2 5 8 14 (Route.bc (Route.ab part194)) (Route.bc part205))
private theorem part207 : Route 5 7 19 9 7 26 10 :=
  (Route.split 5 7 9 10 4 5 3 4 13 13 10 part199 part206)
private theorem part208 : Route 5 14 19 18 18 17 19 :=
  (Route.bc (Route.split 5 19 7 7 9 9 11 7 9 10 17 (Route.bc part190) (Route.bc part207)))
private theorem part209 : Route 10 14 19 36 0 35 37 :=
  (Route.ab (Route.bc (Route.split 14 19 5 5 18 18 18 17 18 19 0 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part208)))))
private theorem part210 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part65) (Route.bc part65))
private theorem part211 : Route 2 3 9 0 3 7 3 :=
  (Route.split 2 3 4 5 0 0 0 3 4 3 3 part210 part67)
private theorem part212 : Route 2 7 9 1 7 6 6 :=
  (Route.bc (Route.split 2 9 3 4 0 1 3 4 3 3 6 (Route.bc part211) (Route.bc part74)))
private theorem part213 : Route 3 4 7 2 2 10 2 :=
  (Route.bc (Route.split 3 7 2 2 1 1 1 1 1 1 10 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part116))))
private theorem part214 : Route 3 7 9 3 5 6 9 :=
  (Route.split 3 7 4 5 2 1 2 3 2 4 9 (Route.bc part213) (Route.bc part120))
private theorem part215 : Route 5 7 9 4 4 12 15 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 1 3 6 6 6 9 4 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part214)))))
private theorem part216 : Route 5 9 14 8 10 29 8 :=
  (Route.split 5 9 7 7 4 4 4 6 15 14 8 (Route.bc part215) (Route.bc part47))
private theorem part217 : Route 5 9 14 10 8 26 7 :=
  (Route.split 5 9 7 7 5 5 4 4 13 13 7 (Route.bc part84) (Route.bc part84))
private theorem part218 : Route 9 10 14 18 55 0 15 :=
  (Route.bc (Route.split 9 14 5 5 8 10 29 26 8 7 0 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part217))))
private theorem part219 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part220 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part219) (Route.bc part219))
private theorem part221 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part220)) part29)
private theorem part222 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part15 part69)
private theorem part223 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part222))))
private theorem part224 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part221)) part223)
private theorem part225 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part15) (Route.ab (Route.bc part15)))
private theorem part226 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part225) (Route.bc (Route.ab part221)))
private theorem part227 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part15) (Route.bc (Route.ab part69)))
private theorem part228 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part227)))
private theorem part229 : Route 2 4 8 1 16 1 2 :=
  (Route.split 2 4 4 4 0 1 8 8 1 0 2 part226 part228)
private theorem part230 : Route 2 4 14 2 27 2 1 :=
  (Route.split 2 4 6 8 1 1 11 16 1 1 1 part224 part229)
private theorem part231 : Route 4 4 14 4 4 25 2 :=
  (Route.bc (Route.split 4 14 2 2 2 2 2 2 1 1 25 (Route.bc (Route.ab part230)) (Route.bc (Route.ab part230))))
private theorem part232 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 1 0 0 1 2 2 1 part40 part16)
private theorem part233 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 4 2 1 1 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part232))))
private theorem part234 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part221) (Route.bc part221))
private theorem part235 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part221) part234)
private theorem part236 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 3 5 8 (Route.bc (Route.ab part233)) (Route.bc (Route.ab part235))))
private theorem part237 : Route 4 6 6 2 2 7 11 :=
  (Route.bc (Route.split 4 6 2 4 1 1 1 1 3 8 7 (Route.bc (Route.ab part233)) (Route.bc part236)))
private theorem part238 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part16 part65)
private theorem part239 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part15) part225)
private theorem part240 : Route 2 4 6 0 5 5 3 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 4 2 1 5 (Route.bc part238) (Route.bc part239)))
private theorem part241 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part16) (Route.bc part94))
private theorem part242 : Route 2 4 6 1 4 3 3 :=
  (Route.split 2 4 3 3 0 1 2 2 2 1 3 (Route.bc part49) (Route.bc part241))
private theorem part243 : Route 4 4 6 1 4 8 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 5 3 3 3 4 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part242)))))
private theorem part244 : Route 4 6 8 2 5 14 7 :=
  (Route.split 4 6 4 4 1 1 1 4 8 6 7 (Route.bc part236) (Route.bc part243))
private theorem part245 : Route 4 6 14 4 7 25 5 :=
  (Route.split 4 6 6 8 2 2 2 5 11 14 5 (Route.bc part237) part244)
private theorem part246 : Route 4 10 14 8 11 21 7 :=
  (Route.bc (Route.split 4 14 4 6 4 4 4 7 2 5 21 (Route.bc part231) (Route.bc part245)))
private theorem part247 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part23)) (Route.bc part94))
private theorem part248 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part115 part247)
private theorem part249 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part79) (Route.bc part79))
private theorem part250 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part248)) (Route.bc part249)))
private theorem part251 : Route 3 6 10 2 6 8 8 :=
  (Route.split 3 6 5 5 1 1 3 3 4 4 8 (Route.bc part250) (Route.bc part250))
private theorem part252 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30)))
private theorem part253 : Route 3 4 5 3 1 3 3 :=
  (Route.split 3 4 2 3 1 2 1 0 1 2 3 (Route.bc (Route.ab part95)) (Route.bc part252))
private theorem part254 : Route 3 5 6 3 2 6 3 :=
  (Route.split 3 5 2 4 0 3 1 1 3 3 3 (Route.bc (Route.ab part43)) (Route.bc part253))
private theorem part255 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43))))
private theorem part256 : Route 3 5 6 0 3 9 6 :=
  (Route.split 3 5 2 4 0 0 1 2 3 6 6 (Route.bc (Route.ab part43)) (Route.bc part255))
private theorem part257 : Route 3 6 10 3 5 9 6 :=
  (Route.split 3 6 5 5 3 0 2 3 3 6 6 (Route.bc part254) (Route.bc part256))
private theorem part258 : Route 6 6 10 5 3 17 14 :=
  (Route.ab (Route.bc (Route.split 6 10 3 3 2 3 8 9 8 6 3 (Route.bc (Route.ab part251)) (Route.bc (Route.ab part257)))))
private theorem part259 : Route 3 4 8 2 2 10 3 :=
  (Route.split 3 4 4 4 1 1 1 1 5 5 3 (Route.bc part174) (Route.bc part174))
private theorem part260 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part93)))
private theorem part261 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part16) (Route.bc (Route.ab part93)))
private theorem part262 : Route 2 3 8 0 13 2 2 :=
  (Route.split 2 3 4 4 0 0 8 5 0 2 2 part260 part261)
private theorem part263 : Route 3 4 8 0 4 13 4 :=
  (Route.bc (Route.split 3 8 2 2 0 0 2 2 2 2 13 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part262))))
private theorem part264 : Route 4 6 8 2 23 2 7 :=
  (Route.bc (Route.split 4 8 3 3 2 0 10 13 3 4 2 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part263))))
private theorem part265 : Route 2 3 6 0 6 2 3 :=
  (Route.split 2 3 3 3 0 0 3 3 1 1 3 part42 part42)
private theorem part266 : Route 2 6 6 1 12 1 5 :=
  (Route.bc (Route.split 2 6 3 3 1 0 6 6 2 3 1 (Route.bc part177) (Route.bc part265)))
private theorem part267 : Route 4 6 6 2 11 2 10 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 1 1 5 5 11 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part266)))))
private theorem part268 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part238) (Route.bc part232)))
private theorem part269 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part219 part1)
private theorem part270 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part269) (Route.bc part269)))
private theorem part271 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part270)) (Route.bc (Route.ab part270)))))
private theorem part272 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part222)))
private theorem part273 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part37))))
private theorem part274 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part273))))
private theorem part275 : Route 4 4 6 1 2 7 8 :=
  (Route.split 4 4 2 4 1 0 1 1 1 6 8 (Route.bc (Route.ab part272)) part274)
private theorem part276 : Route 4 6 6 2 11 1 11 :=
  (Route.bc (Route.split 4 6 2 4 1 1 4 7 3 8 1 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part275))))
private theorem part277 : Route 6 6 8 4 3 21 9 :=
  (Route.split 6 6 4 4 2 2 2 1 10 11 9 (Route.bc (Route.ab part267)) (Route.bc (Route.ab part276)))
private theorem part278 : Route 6 8 10 6 5 16 19 :=
  (Route.split 6 8 4 6 2 4 2 3 7 9 19 (Route.bc (Route.ab part264)) (Route.bc part277))
private theorem part279 : Route 6 10 14 11 8 33 11 :=
  (Route.split 6 10 6 8 5 6 3 5 14 19 11 (Route.bc part258) (Route.bc part278))
private theorem part280 : Route 10 10 14 19 0 54 18 :=
  (Route.ab (Route.bc (Route.split 10 14 4 6 8 11 21 33 7 11 0 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part279)))))
private theorem part281 : Route 10 14 19 37 0 33 36 :=
  (Route.split 10 14 9 10 18 19 0 0 15 18 36 (Route.bc (Route.ab part218)) (Route.bc part280))
private theorem part282 : Route 10 14 38 73 0 68 0 :=
  (Route.split 10 14 19 19 36 37 0 0 35 33 0 part209 part281)
private theorem part283 : Route 10 27 38 141 0 0 0 :=
  (Route.bc (Route.split 10 38 13 14 68 73 0 0 0 0 0 (Route.bc part167) (Route.bc part282)))
theorem route_10_27_38 : Route 10 27 38 141 0 0 0 := part283
private theorem part284 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part40) part42)
private theorem part285 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part16) part102)
private theorem part286 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 2 2 3 (Route.bc (Route.ab part284)) (Route.bc (Route.ab part285))))
private theorem part287 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part221)))
private theorem part288 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part14 part27)
private theorem part289 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part269))))
private theorem part290 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part288) (Route.bc part289))
private theorem part291 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part287)))))
private theorem part292 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part291)))
private theorem part293 : Route 4 5 7 2 3 13 5 :=
  (Route.split 4 5 3 4 1 1 3 0 4 9 5 (Route.bc (Route.ab part286)) (Route.bc part292))
private theorem part294 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part129) (Route.bc part255))
private theorem part295 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 1 3 2 5 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part132))))
private theorem part296 : Route 3 5 7 2 3 9 4 :=
  (Route.split 3 5 3 4 1 1 1 2 4 5 4 (Route.bc part159) (Route.bc part295))
private theorem part297 : Route 5 6 7 3 18 2 9 :=
  (Route.bc (Route.split 5 7 3 3 1 2 9 9 5 4 2 (Route.bc (Route.ab part294)) (Route.bc (Route.ab part296))))
private theorem part298 : Route 5 7 10 5 31 14 0 :=
  (Route.split 5 7 4 6 2 3 13 18 5 9 0 (Route.bc (Route.ab part293)) (Route.bc part297))
private theorem part299 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part65)))
private theorem part300 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part22) (Route.bc part22))
private theorem part301 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part95))))
private theorem part302 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part299)) (Route.bc part301))
private theorem part303 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part72))))
private theorem part304 : Route 4 4 5 0 2 8 8 :=
  (Route.bc (Route.split 4 5 2 2 0 0 1 1 4 4 8 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part303))))
private theorem part305 : Route 4 5 7 1 3 13 7 :=
  (Route.split 4 5 3 4 1 0 1 2 5 8 7 (Route.bc (Route.ab part302)) (Route.bc part304))
private theorem part306 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part98)) part51)
private theorem part307 : Route 3 5 6 3 8 6 0 :=
  (Route.split 3 5 3 3 1 2 5 3 3 3 0 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part306)))
private theorem part308 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part29 part93)
private theorem part309 : Route 2 4 6 0 14 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 7 0 0 5 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part308))))
private theorem part310 : Route 3 4 6 0 14 6 1 :=
  (Route.split 3 4 3 3 0 0 7 7 3 3 1 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part118)))
private theorem part311 : Route 4 5 6 0 11 14 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 5 6 0 1 14 (Route.bc (Route.ab part309)) (Route.bc (Route.ab part310))))
private theorem part312 : Route 5 6 7 3 20 1 8 :=
  (Route.split 5 6 3 4 3 0 6 14 0 1 8 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part311)))
private theorem part313 : Route 5 7 10 4 33 15 0 :=
  (Route.split 5 7 4 6 1 3 13 20 7 8 0 (Route.bc (Route.ab part305)) (Route.bc part312))
private theorem part314 : Route 5 10 14 9 64 0 10 :=
  (Route.split 5 10 7 7 5 4 31 33 0 0 10 (Route.bc part298) (Route.bc part313))
private theorem part315 : Route 10 10 14 18 0 55 20 :=
  (Route.bc (Route.split 10 14 5 5 9 9 0 0 10 10 55 (Route.bc (Route.ab part314)) (Route.bc (Route.ab part314))))
private theorem part316 : Route 10 14 20 37 0 38 36 :=
  (Route.split 10 14 10 10 18 19 0 0 20 18 36 (Route.bc part315) (Route.bc part280))
private theorem part317 : Route 10 14 39 73 0 73 0 :=
  (Route.split 10 14 19 20 36 37 0 0 35 38 0 part209 part316)
private theorem part318 : Route 10 28 39 146 0 0 0 :=
  (Route.bc (Route.split 10 39 14 14 73 73 0 0 0 0 0 (Route.bc part317) (Route.bc part317)))
theorem route_10_28_39 : Route 10 28 39 146 0 0 0 := part318
private theorem part319 : Route 10 14 20 36 0 40 37 :=
  (Route.split 10 14 10 10 18 18 0 0 20 20 37 (Route.bc part315) (Route.bc part315))
private theorem part320 : Route 10 14 40 73 0 78 0 :=
  (Route.split 10 14 20 20 36 37 0 0 40 38 0 part319 part316)
private theorem part321 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part72) (Route.bc part70)))
private theorem part322 : Route 2 5 7 1 4 6 3 :=
  (Route.split 2 5 3 4 0 1 2 2 3 3 3 (Route.bc part156) (Route.bc part321))
private theorem part323 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part150))
private theorem part324 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 1 2 2 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part24)))))
private theorem part325 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 1 0 0 1 3 3 2 (Route.bc (Route.ab part324)) (Route.bc (Route.ab part42)))
private theorem part326 : Route 3 3 7 1 2 11 2 :=
  (Route.split 3 3 3 4 0 1 1 1 5 6 2 (Route.bc part79) part325)
private theorem part327 : Route 3 5 7 2 3 10 3 :=
  (Route.bc (Route.split 3 7 2 3 1 1 1 2 1 2 10 (Route.bc (Route.ab part116)) (Route.bc part326)))
private theorem part328 : Route 5 5 7 3 2 16 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 1 2 6 10 3 3 2 (Route.bc (Route.ab part322)) (Route.bc (Route.ab part327)))))
private theorem part329 : Route 2 5 5 1 3 3 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 1 2 2 2 3 (Route.bc part72) (Route.bc part147)))
private theorem part330 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part93)) part247)
private theorem part331 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part42)) (Route.bc part79))
private theorem part332 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part330)) (Route.bc part331))
private theorem part333 : Route 5 5 5 2 2 7 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 1 3 4 4 7 2 (Route.bc (Route.ab part329)) (Route.bc (Route.ab part332)))))
private theorem part334 : Route 5 5 8 3 3 18 6 :=
  (Route.split 5 5 3 5 1 2 1 2 7 11 6 (Route.bc (Route.ab part33)) (Route.bc part333))
private theorem part335 : Route 5 5 15 6 5 34 3 :=
  (Route.split 5 5 7 8 3 3 2 3 16 18 3 part328 part334)
private theorem part336 : Route 5 5 9 3 3 21 6 :=
  (Route.split 5 5 3 6 1 2 1 2 7 14 6 (Route.bc (Route.ab part33)) part63)
private theorem part337 : Route 5 5 15 5 5 35 4 :=
  (Route.split 5 5 6 9 2 3 2 3 14 21 4 part63 part336)
private theorem part338 : Route 5 10 15 11 10 29 7 :=
  (Route.bc (Route.split 5 15 5 5 6 5 5 5 3 4 29 (Route.bc part335) (Route.bc part337)))
private theorem part339 : Route 5 8 10 6 6 13 14 :=
  (Route.bc (Route.split 5 10 4 4 3 3 3 3 7 7 13 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part180))))
private theorem part340 : Route 5 10 15 10 11 28 9 :=
  (Route.split 5 10 7 8 4 6 5 6 14 14 9 (Route.bc part181) (Route.bc part339))
private theorem part341 : Route 10 10 15 21 0 57 16 :=
  (Route.ab (Route.bc (Route.split 10 15 5 5 11 10 29 28 7 9 0 (Route.bc (Route.ab part338)) (Route.bc (Route.ab part340)))))
private theorem part342 : Route 4 5 6 2 10 0 9 :=
  (Route.split 4 5 3 3 1 1 5 5 0 0 9 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part203)))
private theorem part343 : Route 4 5 10 3 16 1 8 :=
  (Route.split 4 5 4 6 1 2 6 10 1 0 8 (Route.bc part193) part342)
private theorem part344 : Route 5 8 10 6 4 13 15 :=
  (Route.bc (Route.split 5 10 4 4 3 3 3 1 7 8 13 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part343))))
private theorem part345 : Route 5 10 15 10 9 29 9 :=
  (Route.split 5 10 7 8 4 6 5 4 14 15 9 (Route.bc part181) (Route.bc part344))
private theorem part346 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part238) (Route.bc part238)))
private theorem part347 : Route 2 3 3 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part157)))))
private theorem part348 : Route 3 3 4 1 0 6 3 :=
  (Route.split 3 3 2 2 0 1 0 0 4 2 3 (Route.bc (Route.ab part347)) (Route.bc (Route.ab part30)))
private theorem part349 : Route 3 4 6 1 1 6 6 :=
  (Route.split 3 4 3 3 0 1 1 0 3 3 6 (Route.bc part118) (Route.bc part348))
private theorem part350 : Route 4 5 6 1 11 1 10 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 6 4 6 1 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part349))))
private theorem part351 : Route 4 5 10 2 17 2 9 :=
  (Route.split 4 5 4 6 1 1 6 11 1 1 9 (Route.bc part193) part350)
private theorem part352 : Route 5 8 10 5 5 14 16 :=
  (Route.bc (Route.split 5 10 4 4 2 3 2 3 9 7 14 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part180))))
private theorem part353 : Route 5 10 15 9 10 30 10 :=
  (Route.split 5 10 7 8 4 5 5 5 14 16 10 (Route.bc part181) (Route.bc part352))
private theorem part354 : Route 10 10 15 19 0 59 19 :=
  (Route.ab (Route.bc (Route.split 10 15 5 5 10 9 29 30 9 10 0 (Route.bc (Route.ab part345)) (Route.bc (Route.ab part353)))))
private theorem part355 : Route 10 15 20 40 0 35 38 :=
  (Route.split 10 15 10 10 21 19 0 0 16 19 38 (Route.bc part341) (Route.bc part354))
private theorem part356 : Route 10 15 20 38 0 38 40 :=
  (Route.split 10 15 10 10 19 19 0 0 19 19 40 (Route.bc part354) (Route.bc part354))
private theorem part357 : Route 10 15 40 78 0 73 0 :=
  (Route.split 10 15 20 20 40 38 0 0 35 38 0 part355 part356)
private theorem part358 : Route 10 29 40 151 0 0 0 :=
  (Route.bc (Route.split 10 40 14 15 73 78 0 0 0 0 0 (Route.bc part320) (Route.bc part357)))
theorem route_10_29_40 : Route 10 29 40 151 0 0 0 := part358
private theorem part359 : Route 5 15 20 19 19 19 20 :=
  (Route.split 5 15 10 10 10 9 9 10 9 10 20 (Route.bc part345) (Route.bc part353))
private theorem part360 : Route 2 4 5 2 2 2 2 :=
  (Route.bc (Route.split 2 5 2 2 1 1 1 1 1 1 2 (Route.bc part70) (Route.bc part70)))
private theorem part361 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42)))
private theorem part362 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part95)) (Route.bc part361))
private theorem part363 : Route 4 5 5 3 6 1 7 :=
  (Route.bc (Route.split 4 5 2 3 2 1 2 4 2 5 1 (Route.bc (Route.ab part360)) (Route.bc (Route.ab part362))))
private theorem part364 : Route 5 5 7 4 2 14 5 :=
  (Route.split 5 5 3 4 1 3 1 1 7 7 5 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part363)))
private theorem part365 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 1 1 1 2 5 (Route.bc part112) (Route.bc part108)))
private theorem part366 : Route 2 6 7 1 3 5 5 :=
  (Route.bc (Route.split 2 7 2 4 0 1 1 2 2 3 5 (Route.bc part108) (Route.bc part365)))
private theorem part367 : Route 3 6 7 0 4 12 6 :=
  (Route.bc (Route.split 3 7 3 3 0 0 2 2 3 3 12 (Route.bc part119) (Route.bc part119)))
private theorem part368 : Route 5 6 7 1 3 17 11 :=
  (Route.ab (Route.bc (Route.split 6 7 2 3 1 0 5 12 5 6 3 (Route.bc (Route.ab part366)) (Route.bc (Route.ab part367)))))
private theorem part369 : Route 5 7 11 5 5 16 13 :=
  (Route.split 5 7 5 6 4 1 2 3 5 11 13 (Route.bc part364) (Route.bc part368))
private theorem part370 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part17) (Route.bc part138))
private theorem part371 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part173))))
private theorem part372 : Route 3 4 6 0 3 7 6 :=
  (Route.split 3 4 3 3 0 0 1 2 4 3 6 (Route.bc part371) (Route.bc part361))
private theorem part373 : Route 4 5 6 1 11 2 9 :=
  (Route.bc (Route.split 4 6 2 3 1 0 4 7 3 6 2 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part372))))
private theorem part374 : Route 5 6 8 3 2 18 9 :=
  (Route.split 5 6 4 4 2 1 0 2 9 9 9 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part373)))
private theorem part375 : Route 5 8 11 6 5 15 15 :=
  (Route.split 5 8 5 6 3 3 3 2 6 9 15 (Route.bc part334) (Route.bc part374))
private theorem part376 : Route 5 11 15 11 10 28 10 :=
  (Route.split 5 11 7 8 5 6 5 5 13 15 10 (Route.bc part369) (Route.bc part375))
private theorem part377 : Route 5 15 21 20 20 20 19 :=
  (Route.split 5 15 10 11 9 11 10 10 10 10 19 (Route.bc part353) (Route.bc part376))
private theorem part378 : Route 5 15 41 39 39 39 0 :=
  (Route.split 5 15 20 21 19 20 19 20 19 20 0 part359 part377)
private theorem part379 : Route 5 30 41 78 78 0 0 :=
  (Route.bc (Route.split 5 41 15 15 39 39 39 39 0 0 0 (Route.bc part378) (Route.bc part378)))
private theorem part380 : Route 10 30 41 156 0 0 0 :=
  (Route.ab (Route.bc (Route.split 30 41 5 5 78 78 0 0 0 0 0 (Route.bc (Route.ab part379)) (Route.bc (Route.ab part379)))))
theorem route_10_30_41 : Route 10 30 41 156 0 0 0 := part380
private theorem part381 : Route 2 3 7 0 2 6 3 :=
  (Route.bc (Route.split 2 7 1 2 0 0 1 1 1 2 6 (Route.bc (Route.ab part111)) (Route.bc part108)))
private theorem part382 : Route 3 5 7 0 18 2 6 :=
  (Route.bc (Route.split 3 7 2 3 0 0 6 12 3 3 2 (Route.bc (Route.ab part381)) (Route.bc (Route.ab part119))))
private theorem part383 : Route 3 7 10 2 35 10 0 :=
  (Route.split 3 7 5 5 0 2 18 17 6 4 0 (Route.bc part382) (Route.bc part204))
private theorem part384 : Route 2 3 4 0 2 3 3 :=
  (Route.bc (Route.split 2 4 1 2 0 0 1 1 1 2 3 (Route.bc (Route.ab part110)) (Route.bc part37)))
private theorem part385 : Route 2 3 8 1 2 6 2 :=
  (Route.split 2 3 4 4 1 0 0 2 3 3 2 part66 part384)
private theorem part386 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 1 2 7 6 3 part118 part361)
private theorem part387 : Route 3 5 8 1 19 2 5 :=
  (Route.bc (Route.split 3 8 2 3 1 0 6 13 2 3 2 (Route.bc (Route.ab part385)) (Route.bc (Route.ab part386))))
private theorem part388 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part2)) (Route.bc part138))
private theorem part389 : Route 2 3 3 0 4 1 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 2 1 4 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part388)))))
private theorem part390 : Route 3 3 4 1 1 5 3 :=
  (Route.split 3 3 2 2 1 0 0 1 2 3 3 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part389)))
private theorem part391 : Route 3 4 5 1 9 5 1 :=
  (Route.split 3 4 2 3 0 1 4 5 2 3 1 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part390)))
private theorem part392 : Route 3 5 8 2 19 1 4 :=
  (Route.split 3 5 4 4 1 1 10 9 0 1 4 (Route.bc part203) (Route.bc part391))
private theorem part393 : Route 3 8 10 3 38 9 0 :=
  (Route.split 3 8 5 5 1 2 19 19 5 4 0 (Route.bc part387) (Route.bc part392))
private theorem part394 : Route 3 10 15 5 73 0 7 :=
  (Route.split 3 10 7 8 2 3 35 38 0 0 7 (Route.bc part383) (Route.bc part393))
private theorem part395 : Route 6 10 15 10 68 0 14 :=
  (Route.ab (Route.bc (Route.split 10 15 3 3 5 5 0 0 7 7 68 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part394)))))
private theorem part396 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc part118) (Route.bc part118))
private theorem part397 : Route 4 5 6 0 11 2 11 :=
  (Route.bc (Route.split 4 6 2 3 0 0 5 6 4 7 2 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part396))))
private theorem part398 : Route 5 6 8 2 4 19 9 :=
  (Route.split 5 6 4 4 0 2 2 2 11 8 9 (Route.bc (Route.ab part397)) (Route.bc (Route.ab part179)))
private theorem part399 : Route 5 6 15 5 6 35 6 :=
  (Route.split 5 6 7 8 3 2 2 4 16 19 6 part205 part398)
private theorem part400 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part219)
private theorem part401 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part400) (Route.bc part400)))
private theorem part402 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part400) (Route.bc part401))
private theorem part403 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part402)) (Route.bc (Route.ab (Route.bc part402))))))
private theorem part404 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part403 part42)
private theorem part405 : Route 3 3 6 1 2 7 3 :=
  (Route.split 3 3 3 3 0 1 2 0 3 4 3 part128 (Route.bc part158))
private theorem part406 : Route 3 5 6 1 11 2 6 :=
  (Route.bc (Route.split 3 6 2 3 0 1 4 7 3 3 2 (Route.bc (Route.ab part404)) (Route.bc (Route.ab part405))))
private theorem part407 : Route 5 6 7 3 2 15 9 :=
  (Route.split 5 6 3 4 1 2 2 0 6 9 9 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part342)))
private theorem part408 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 4 3 1 2 1 (Route.bc (Route.ab part92)) (Route.bc part41))
private theorem part409 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part410 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part409)) (Route.bc (Route.ab part409))))
private theorem part411 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part410)) (Route.bc (Route.ab part410))))
private theorem part412 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 1 0 7 12 1 0 3 (Route.bc part408) (Route.bc part411))
private theorem part413 : Route 4 5 8 2 18 2 6 :=
  (Route.split 4 5 4 4 1 1 9 9 1 1 6 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part175)))
private theorem part414 : Route 5 6 8 3 3 17 9 :=
  (Route.bc (Route.split 5 8 2 4 1 2 1 2 3 6 17 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part413))))
private theorem part415 : Route 5 6 15 6 5 32 6 :=
  (Route.split 5 6 7 8 3 3 2 3 15 17 6 part407 part414)
private theorem part416 : Route 6 10 15 11 67 0 12 :=
  (Route.bc (Route.split 6 15 5 5 5 6 35 32 6 6 0 (Route.bc (Route.ab part399)) (Route.bc (Route.ab part415))))
private theorem part417 : Route 10 12 15 21 0 57 26 :=
  (Route.bc (Route.split 10 15 6 6 10 11 0 0 14 12 57 (Route.bc (Route.ab part395)) (Route.bc (Route.ab part416))))
private theorem part418 : Route 10 15 22 40 0 45 38 :=
  (Route.split 10 15 10 12 19 21 0 0 19 26 38 (Route.bc part354) (Route.bc part417))
private theorem part419 : Route 10 15 42 78 0 83 0 :=
  (Route.split 10 15 20 22 38 40 0 0 38 45 0 part356 part418)
private theorem part420 : Route 5 8 20 11 9 27 10 :=
  (Route.split 5 8 10 10 5 6 5 4 14 13 10 part352 part344)
private theorem part421 : Route 3 5 8 2 13 1 6 :=
  (Route.split 3 5 3 5 1 1 5 8 0 1 6 (Route.bc part32) part33)
private theorem part422 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part65) (Route.bc part29))
private theorem part423 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part19)))
private theorem part424 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part422)) (Route.bc part423))
private theorem part425 : Route 4 5 5 1 12 2 6 :=
  (Route.bc (Route.split 4 5 2 3 1 0 3 9 3 3 2 (Route.bc (Route.ab part321)) (Route.bc (Route.ab part424))))
private theorem part426 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part72) (Route.bc part72)))
private theorem part427 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part191)) (Route.bc part51))
private theorem part428 : Route 4 5 5 1 12 1 7 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 8 4 3 1 (Route.bc (Route.ab part426)) (Route.bc (Route.ab part427))))
private theorem part429 : Route 5 5 8 2 3 13 11 :=
  (Route.split 5 5 4 4 1 1 2 1 6 7 11 (Route.bc (Route.ab part425)) (Route.bc (Route.ab part428)))
private theorem part430 : Route 5 8 8 4 4 11 17 :=
  (Route.bc (Route.split 5 8 3 5 2 2 1 3 6 11 11 (Route.bc (Route.ab part421)) (Route.bc part429)))
private theorem part431 : Route 5 8 12 5 6 18 16 :=
  (Route.split 5 8 6 6 2 3 4 2 9 9 16 (Route.bc part398) (Route.bc part374))
private theorem part432 : Route 5 8 20 9 10 29 12 :=
  (Route.split 5 8 8 12 4 5 4 6 11 18 12 part430 part431)
private theorem part433 : Route 5 16 20 20 19 18 22 :=
  (Route.bc (Route.split 5 20 8 8 11 9 9 10 10 12 18 (Route.bc part420) (Route.bc part432)))
private theorem part434 : Route 5 5 8 0 2 22 10 :=
  (Route.split 5 5 4 4 0 0 1 1 11 11 10 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part197)))
private theorem part435 : Route 2 2 8 1 2 5 1 :=
  (Route.split 2 2 4 4 0 1 1 1 3 2 1 part37 part222)
private theorem part436 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 4 4 1 0 0 3 3 2 2 part66 part422)
private theorem part437 : Route 2 5 8 2 5 4 3 :=
  (Route.bc (Route.split 2 8 2 3 1 1 2 3 1 2 4 (Route.bc part435) (Route.bc part436)))
private theorem part438 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part134)))))
private theorem part439 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part40) part30)
private theorem part440 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 2 0 1 4 1 3 (Route.bc (Route.ab part438)) (Route.bc (Route.ab part439))))
private theorem part441 : Route 3 5 8 3 4 10 2 :=
  (Route.split 3 5 4 4 2 1 1 3 5 5 2 (Route.bc part440) (Route.bc part362))
private theorem part442 : Route 5 5 8 5 2 14 5 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 2 3 4 10 3 2 2 (Route.bc (Route.ab part437)) (Route.bc (Route.ab part441)))))
private theorem part443 : Route 5 5 16 5 4 36 5 :=
  (Route.split 5 5 8 8 0 5 2 2 22 14 5 part434 part442)
private theorem part444 : Route 5 10 16 10 8 31 10 :=
  (Route.bc (Route.split 5 16 5 5 5 5 4 4 5 5 31 (Route.bc part443) (Route.bc part443)))
private theorem part445 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part36 part69)
private theorem part446 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 1 0 0 1 3 4 1 part445 part72)
private theorem part447 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part93)) part102)
private theorem part448 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part260 part447)
private theorem part449 : Route 2 5 9 1 22 1 3 :=
  (Route.bc (Route.split 2 9 2 3 1 0 7 15 1 2 1 (Route.bc (Route.ab part446)) (Route.bc part448)))
private theorem part450 : Route 2 3 9 1 2 7 2 :=
  (Route.split 2 3 4 5 1 0 0 2 3 4 2 part66 part156)
private theorem part451 : Route 3 3 9 0 3 15 3 :=
  (Route.split 3 3 4 5 0 0 1 2 7 8 3 part118 part331)
private theorem part452 : Route 3 5 9 1 22 2 5 :=
  (Route.bc (Route.split 3 9 2 3 1 0 7 15 2 3 2 (Route.bc (Route.ab part450)) (Route.bc (Route.ab part451))))
private theorem part453 : Route 5 5 9 2 3 21 8 :=
  (Route.bc (Route.split 5 9 2 3 1 1 1 2 3 5 21 (Route.bc (Route.ab part449)) (Route.bc (Route.ab part452))))
private theorem part454 : Route 3 5 9 2 21 3 3 :=
  (Route.split 3 5 4 5 1 1 8 13 2 1 3 (Route.bc part105) part200)
private theorem part455 : Route 5 5 9 3 4 20 6 :=
  (Route.bc (Route.split 5 9 2 3 1 2 1 3 3 3 20 (Route.bc (Route.ab part449)) (Route.bc (Route.ab part454))))
private theorem part456 : Route 5 9 10 5 7 14 18 :=
  (Route.split 5 9 5 5 2 3 3 4 8 6 18 (Route.bc part453) (Route.bc part455))
private theorem part457 : Route 5 10 16 9 12 32 10 :=
  (Route.split 5 10 7 9 4 5 5 7 14 18 10 (Route.bc part181) (Route.bc part456))
private theorem part458 : Route 5 16 20 19 20 20 22 :=
  (Route.split 5 16 10 10 10 9 8 12 10 10 22 (Route.bc part444) (Route.bc part457))
private theorem part459 : Route 10 16 20 39 0 38 44 :=
  (Route.ab (Route.bc (Route.split 16 20 5 5 20 19 18 20 22 22 0 (Route.bc (Route.ab part433)) (Route.bc (Route.ab part458)))))
private theorem part460 : Route 2 5 8 1 4 7 3 :=
  (Route.split 2 5 4 4 1 0 2 2 3 4 3 (Route.bc part321) (Route.bc part426))
private theorem part461 : Route 2 5 16 2 8 14 2 :=
  (Route.split 2 5 8 8 1 1 4 4 7 7 2 part460 part460)
private theorem part462 : Route 3 5 8 0 4 12 6 :=
  (Route.split 3 5 4 4 0 0 2 2 6 6 6 (Route.bc part255) (Route.bc part255))
private theorem part463 : Route 3 5 8 3 3 9 3 :=
  (Route.split 3 5 4 4 0 3 2 1 6 3 3 (Route.bc part255) (Route.bc part253))
private theorem part464 : Route 3 5 16 3 7 21 3 :=
  (Route.split 3 5 8 8 0 3 4 3 12 9 3 part462 part463)
private theorem part465 : Route 5 5 16 5 5 35 5 :=
  (Route.ab (Route.bc (Route.split 5 16 2 3 2 3 14 21 2 3 5 (Route.bc (Route.ab part461)) (Route.bc (Route.ab part464)))))
private theorem part466 : Route 5 6 16 6 6 34 6 :=
  (Route.split 5 6 8 8 3 3 3 3 17 17 6 part414 part414)
private theorem part467 : Route 5 11 16 11 11 29 11 :=
  (Route.bc (Route.split 5 16 5 6 5 6 5 6 5 6 29 (Route.bc part465) (Route.bc part466)))
private theorem part468 : Route 4 5 7 2 11 1 9 :=
  (Route.split 4 5 3 4 1 1 5 6 0 1 9 (Route.bc (Route.ab part203)) (Route.bc part193))
private theorem part469 : Route 4 5 11 3 17 2 8 :=
  (Route.split 4 5 4 7 1 2 6 11 1 1 8 (Route.bc part193) part468)
private theorem part470 : Route 5 8 11 6 4 14 16 :=
  (Route.bc (Route.split 5 11 4 4 3 3 2 2 8 8 14 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part469))))
private theorem part471 : Route 5 8 11 5 7 15 16 :=
  (Route.split 5 8 5 6 3 2 3 4 6 9 16 (Route.bc part334) (Route.bc part398))
private theorem part472 : Route 5 11 16 11 11 32 9 :=
  (Route.split 5 11 8 8 6 5 4 7 16 16 9 (Route.bc part470) (Route.bc part471))
private theorem part473 : Route 10 11 16 22 0 61 20 :=
  (Route.ab (Route.bc (Route.split 11 16 5 5 11 11 29 32 11 9 0 (Route.bc (Route.ab part467)) (Route.bc (Route.ab part472)))))
private theorem part474 : Route 10 16 22 44 0 40 39 :=
  (Route.split 10 16 11 11 22 22 0 0 20 20 39 (Route.bc part473) (Route.bc part473))
private theorem part475 : Route 10 16 42 83 0 78 0 :=
  (Route.split 10 16 20 22 39 44 0 0 38 40 0 part459 part474)
private theorem part476 : Route 10 31 42 161 0 0 0 :=
  (Route.bc (Route.split 10 42 15 16 78 83 0 0 0 0 0 (Route.bc part419) (Route.bc part475)))
theorem route_10_31_42 : Route 10 31 42 161 0 0 0 := part476

end RectangularH3.SplitRoute26
