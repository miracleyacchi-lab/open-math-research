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
private theorem part3 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part4 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part3) (Route.bc part3))
private theorem part5 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part6 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part5) (Route.bc part5)))
private theorem part7 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part5) (Route.bc part6))
private theorem part8 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part3) (Route.bc part7))
private theorem part9 : Route 1 3 9 0 12 5 0 :=
  (Route.split 1 3 4 5 0 0 6 6 2 3 0 part4 part8)
private theorem part10 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part11 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part5)
private theorem part12 : Route 1 1 9 0 4 5 0 :=
  (Route.split 1 1 4 5 0 0 2 2 2 3 0 part10 part11)
private theorem part13 : Route 1 2 9 0 8 5 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 4 4 0 0 5 (Route.bc part12) (Route.bc part12)))
private theorem part14 : Route 1 4 9 0 16 5 0 :=
  (Route.bc (Route.split 1 9 2 2 0 0 8 8 0 0 5 (Route.bc part13) (Route.bc part13)))
private theorem part15 : Route 1 7 9 0 28 5 0 :=
  (Route.bc (Route.split 1 9 3 4 0 0 12 16 0 0 5 (Route.bc part9) (Route.bc part14)))
private theorem part16 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part17 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part18 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part19 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part17 part18)
private theorem part20 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part16 part19)
private theorem part21 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part18)
private theorem part23 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part24 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part23)
private theorem part25 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part24) (Route.bc part1))
private theorem part26 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part25)
private theorem part27 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part28 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part26)) (Route.bc part27))
private theorem part29 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part22)) (Route.bc part28))
private theorem part30 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part17)) part27)
private theorem part31 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part30) (Route.bc part30)))
private theorem part32 : Route 2 5 7 1 15 0 4 :=
  (Route.split 2 5 3 4 1 0 5 10 0 0 4 (Route.bc part29) (Route.bc part31))
private theorem part33 : Route 2 7 9 1 27 8 0 :=
  (Route.split 2 7 4 5 0 1 12 15 4 4 0 (Route.bc part21) (Route.bc part32))
private theorem part34 : Route 3 7 9 1 27 13 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 2 0 1 5 8 0 0 27 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part33)))))
private theorem part35 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part2) (Route.bc part2))
private theorem part36 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part35) (Route.bc part35))
private theorem part37 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part18) (Route.ab (Route.bc part18)))
private theorem part38 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part39 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part38) (Route.bc part38))
private theorem part40 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part39)) part27)
private theorem part41 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part37) (Route.bc (Route.ab part40)))
private theorem part42 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part41)))))
private theorem part43 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part44 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part5)) (Route.bc part26))
private theorem part45 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part43) part44)
private theorem part46 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part5)) (Route.bc part43))
private theorem part47 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part3) (Route.bc part46))
private theorem part48 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part47)))))
private theorem part49 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part47)))))
private theorem part50 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part49))))
private theorem part51 : Route 3 4 9 1 14 13 0 :=
  (Route.split 3 4 4 5 0 1 8 6 5 8 0 (Route.bc part42) part50)
private theorem part52 : Route 3 8 9 2 28 12 0 :=
  (Route.bc (Route.split 3 9 4 4 1 1 14 14 0 0 12 (Route.bc part51) (Route.bc part51)))
private theorem part53 : Route 3 9 15 3 55 0 11 :=
  (Route.split 3 9 7 8 1 2 27 28 0 0 11 (Route.bc part34) (Route.bc part52))
private theorem part54 : Route 6 9 15 6 52 0 22 :=
  (Route.ab (Route.bc (Route.split 9 15 3 3 3 3 0 0 11 11 52 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part53)))))
private theorem part55 : Route 9 12 15 12 0 46 44 :=
  (Route.bc (Route.split 9 15 6 6 6 6 0 0 22 22 46 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part54))))
private theorem part56 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part38)
private theorem part57 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part56) (Route.bc part56)))
private theorem part58 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part56) (Route.bc part57))
private theorem part59 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part58)) (Route.bc (Route.ab (Route.bc part58))))))
private theorem part60 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part59)))
private theorem part61 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43))))
private theorem part62 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part2)))
private theorem part63 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part62))
private theorem part64 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part61)) (Route.bc part63))
private theorem part65 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))
private theorem part66 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 1 0 1 4 1 0 5 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part65)))
private theorem part67 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 3 4 0 1 6 5 0 1 5 (Route.bc part60) part66)
private theorem part68 : Route 4 5 7 1 2 11 9 :=
  (Route.bc (Route.split 4 7 2 3 0 1 1 1 4 5 11 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part67))))
private theorem part69 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part26))))
private theorem part70 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part3)) (Route.bc part69))
private theorem part71 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part16) part70)
private theorem part72 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part73 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part72)
private theorem part74 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part73)
private theorem part75 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part74) (Route.bc (Route.ab part5))))
private theorem part76 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part5)) (Route.bc part75))
private theorem part77 : Route 1 3 5 0 8 1 1 :=
  (Route.split 1 3 2 3 0 0 4 4 0 1 1 (Route.bc part43) part76)
private theorem part78 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part72)) part1)
private theorem part79 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part78) (Route.bc part5)))
private theorem part80 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part79)) (Route.bc part27))
private theorem part81 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part27) part80)
private theorem part82 : Route 3 3 5 0 1 8 4 :=
  (Route.bc (Route.split 3 5 1 2 0 0 1 0 1 3 8 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part81))))
private theorem part83 : Route 3 5 5 1 12 0 6 :=
  (Route.bc (Route.split 3 5 2 3 1 0 4 8 2 4 0 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part82))))
private theorem part84 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part17 part22)
private theorem part85 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part84) (Route.bc part84)))
private theorem part86 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part6) (Route.bc part6))
private theorem part87 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part86)))))
private theorem part88 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part27) (Route.bc part69))
private theorem part89 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part88))))
private theorem part90 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part87)) (Route.bc part89))
private theorem part91 : Route 4 5 5 1 12 1 7 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 8 4 3 1 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part90))))
private theorem part92 : Route 5 5 7 2 1 13 11 :=
  (Route.split 5 5 3 4 1 1 0 1 6 7 11 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part91)))
private theorem part93 : Route 5 7 9 3 24 20 0 :=
  (Route.split 5 7 4 5 1 2 11 13 9 11 0 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part92)))
private theorem part94 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part38 part1)
private theorem part95 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part56 part94)
private theorem part96 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part95) (Route.bc part95)))
private theorem part97 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part95) (Route.bc part96)))
private theorem part98 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part3)) (Route.bc part27))
private theorem part99 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part98))))
private theorem part100 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part99 part89)
private theorem part101 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part100))))
private theorem part102 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part65)))
private theorem part103 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part104 : Route 2 2 4 0 0 4 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103))))
private theorem part105 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part104))))
private theorem part106 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part41)))
private theorem part107 : Route 4 4 7 0 1 13 8 :=
  (Route.split 4 4 3 4 0 0 0 1 6 7 8 (Route.bc (Route.ab part102)) part106)
private theorem part108 : Route 4 7 7 1 3 12 12 :=
  (Route.split 4 7 3 4 1 0 2 1 4 8 12 (Route.bc (Route.ab part101)) (Route.bc part107))
private theorem part109 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part29)))))
private theorem part110 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8)))))
private theorem part111 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part110))))
private theorem part112 : Route 3 5 7 2 17 0 4 :=
  (Route.split 3 5 3 4 1 1 7 10 0 0 4 (Route.bc (Route.ab part109)) (Route.bc part111))
private theorem part113 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part20) (Route.bc part20)))
private theorem part114 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46)))))
private theorem part115 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part114)))
private theorem part116 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part87))))
private theorem part117 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 0 1 0 1 6 6 3 (Route.bc part115) (Route.bc part116))
private theorem part118 : Route 4 5 7 1 18 1 7 :=
  (Route.bc (Route.split 4 7 2 3 0 1 6 12 4 3 1 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part117))))
private theorem part119 : Route 5 7 7 3 1 11 16 :=
  (Route.split 5 7 3 4 2 1 0 1 4 7 16 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part118)))
private theorem part120 : Route 7 7 9 4 23 28 0 :=
  (Route.split 7 7 4 5 1 3 12 11 12 16 0 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part119)))
private theorem part121 : Route 7 9 12 7 48 0 20 :=
  (Route.split 7 9 5 7 3 4 20 28 0 0 20 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part120)))
private theorem part122 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part104 part19)
private theorem part123 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part17 part62)
private theorem part124 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part19 part123)
private theorem part125 : Route 2 4 8 1 2 6 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 1 1 1 2 6 (Route.bc part124) (Route.bc part122)))
private theorem part126 : Route 2 6 8 1 3 6 5 :=
  (Route.bc (Route.split 2 8 2 4 0 1 1 2 2 3 6 (Route.bc part122) (Route.bc part125)))
private theorem part127 : Route 2 8 12 2 6 10 5 :=
  (Route.split 2 8 6 6 1 1 3 3 5 5 5 (Route.bc part126) (Route.bc part126))
private theorem part128 : Route 4 8 12 4 4 20 10 :=
  (Route.ab (Route.bc (Route.split 8 12 2 2 2 2 10 10 5 5 4 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part127)))))
private theorem part129 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part27) (Route.bc part27))
private theorem part130 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part27) part129)
private theorem part131 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part7)) (Route.bc (Route.ab (Route.bc part7))))))
private theorem part132 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part131 part114)
private theorem part133 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part132))))
private theorem part134 : Route 2 3 6 0 10 0 3 :=
  (Route.split 2 3 3 3 0 0 5 5 0 0 3 part80 part80)
private theorem part135 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part6)) (Route.bc part63))
private theorem part136 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part114 part135)
private theorem part137 : Route 3 4 6 1 1 9 4 :=
  (Route.bc (Route.split 3 6 2 2 0 1 0 1 3 1 9 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part136))))
private theorem part138 : Route 3 4 12 1 3 18 4 :=
  (Route.split 3 4 6 6 0 1 2 1 9 9 4 part133 part137)
private theorem part139 : Route 3 8 12 2 6 17 8 :=
  (Route.bc (Route.split 3 12 4 4 1 1 3 3 4 4 17 (Route.bc part138) (Route.bc part138)))
private theorem part140 : Route 5 8 12 4 4 27 13 :=
  (Route.ab (Route.bc (Route.split 8 12 2 3 2 2 10 17 5 8 4 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part139)))))
private theorem part141 : Route 8 9 12 8 47 0 23 :=
  (Route.bc (Route.split 8 12 4 5 4 4 20 27 10 13 0 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part140))))
private theorem part142 : Route 9 12 15 15 0 43 40 :=
  (Route.split 9 12 7 8 7 8 0 0 20 23 40 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part141)))
private theorem part143 : Route 9 15 24 27 0 84 31 :=
  (Route.split 9 15 12 12 12 15 0 0 44 40 31 (Route.bc part55) (Route.bc part142))
private theorem part144 : Route 9 24 30 54 0 62 57 :=
  (Route.split 9 24 15 15 27 27 0 0 31 31 57 (Route.bc part143) (Route.bc part143))
private theorem part145 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part69 part19)
private theorem part146 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part22 part19)
private theorem part147 : Route 2 4 7 1 10 1 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 5 5 1 2 1 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part146))))
private theorem part148 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part22) (Route.bc (Route.ab part61)))
private theorem part149 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part114 part148)
private theorem part150 : Route 2 5 7 1 16 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 0 5 11 1 2 1 (Route.bc (Route.ab part145)) (Route.bc part149)))
private theorem part151 : Route 2 7 9 2 26 6 0 :=
  (Route.split 2 7 4 5 1 1 10 16 3 3 0 (Route.bc part147) (Route.bc part150))
private theorem part152 : Route 3 7 9 2 26 11 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 2 0 2 5 6 0 0 26 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part151)))))
private theorem part153 : Route 6 7 9 3 25 24 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 1 11 13 0 0 25 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part34)))))
private theorem part154 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part19 part19)
private theorem part155 : Route 2 4 8 1 12 1 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 6 6 1 2 1 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part154))))
private theorem part156 : Route 4 4 8 2 2 11 6 :=
  (Route.bc (Route.split 4 8 2 2 1 1 1 1 3 3 11 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part155))))
private theorem part157 : Route 4 6 8 3 3 10 9 :=
  (Route.bc (Route.split 4 8 2 4 1 2 1 2 3 6 10 (Route.bc (Route.ab part155)) (Route.bc part156)))
private theorem part158 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part22) (Route.bc part22))
private theorem part159 : Route 3 4 5 1 7 6 1 :=
  (Route.split 3 4 2 3 0 1 4 3 2 4 1 (Route.bc (Route.ab part158)) (Route.bc (Route.ab part89)))
private theorem part160 : Route 3 5 8 2 14 2 5 :=
  (Route.split 3 5 4 4 1 1 7 7 1 1 5 (Route.bc part159) (Route.bc part159))
private theorem part161 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part11) (Route.bc part11)))
private theorem part162 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part161) (Route.bc part8))
private theorem part163 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part27) part98)
private theorem part164 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part84)) (Route.bc part163)))
private theorem part165 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part164)))))
private theorem part166 : Route 3 5 8 1 15 1 7 :=
  (Route.split 3 5 3 5 1 0 5 10 0 1 7 (Route.bc part109) part165)
private theorem part167 : Route 5 6 8 3 3 13 12 :=
  (Route.bc (Route.split 5 8 3 3 2 1 2 1 5 7 13 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part166))))
private theorem part168 : Route 6 8 9 6 23 21 0 :=
  (Route.split 6 8 4 5 3 3 10 13 9 12 0 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part167)))
private theorem part169 : Route 6 9 15 9 48 0 18 :=
  (Route.split 6 9 7 8 3 6 25 23 0 0 18 (Route.bc part153) (Route.bc part168))
private theorem part170 : Route 3 3 5 0 6 9 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 0 3 6 0 0 6 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part110)))))
private theorem part171 : Route 3 3 9 0 12 15 0 :=
  (Route.split 3 3 4 5 0 0 6 6 6 9 0 part60 part170)
private theorem part172 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part72)))
private theorem part173 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part172)))
private theorem part174 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part173)
private theorem part175 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part174))))
private theorem part176 : Route 2 3 4 0 6 3 1 :=
  (Route.split 2 3 2 2 0 0 4 2 1 2 1 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part22)))
private theorem part177 : Route 3 3 4 0 5 6 1 :=
  (Route.bc (Route.split 3 4 1 2 0 0 2 3 0 1 6 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part176))))
private theorem part178 : Route 3 3 9 1 11 12 0 :=
  (Route.split 3 3 4 5 0 1 6 5 5 7 0 (Route.ab part177) part109)
private theorem part179 : Route 3 6 9 1 27 11 0 :=
  (Route.bc (Route.split 3 9 3 3 0 1 15 12 0 0 11 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part178))))
private theorem part180 : Route 4 6 9 2 26 13 0 :=
  (Route.bc (Route.split 4 9 3 3 1 1 13 13 0 0 13 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part51))))
private theorem part181 : Route 6 7 9 3 24 25 0 :=
  (Route.bc (Route.split 6 9 3 4 1 2 11 13 0 0 25 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part180))))
private theorem part182 : Route 6 8 9 4 26 24 0 :=
  (Route.ab (Route.bc (Route.split 8 9 3 3 2 2 12 12 0 0 26 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part52)))))
private theorem part183 : Route 6 9 15 7 50 0 21 :=
  (Route.split 6 9 7 8 3 4 24 26 0 0 21 (Route.bc part181) (Route.bc part182))
private theorem part184 : Route 9 12 15 16 0 41 39 :=
  (Route.bc (Route.split 9 15 6 6 9 7 0 0 18 21 41 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part183))))
private theorem part185 : Route 9 12 15 14 0 43 42 :=
  (Route.bc (Route.split 9 15 6 6 7 7 0 0 21 21 43 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part183))))
private theorem part186 : Route 9 15 24 30 0 81 27 :=
  (Route.split 9 15 12 12 16 14 0 0 39 42 27 (Route.bc part184) (Route.bc part185))
private theorem part187 : Route 9 24 30 57 0 58 54 :=
  (Route.split 9 24 15 15 27 30 0 0 31 27 54 (Route.bc part143) (Route.bc part186))
private theorem part188 : Route 9 24 60 111 0 120 0 :=
  (Route.split 9 24 30 30 54 57 0 0 62 58 0 part144 part187)
private theorem part189 : Route 7 9 13 7 53 0 20 :=
  (Route.split 7 9 6 7 3 4 25 28 0 0 20 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part120)))
private theorem part190 : Route 9 13 14 14 0 40 46 :=
  (Route.split 9 13 7 7 7 7 0 0 20 20 46 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part189)))
private theorem part191 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part40) (Route.bc part40))
private theorem part192 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19))))
private theorem part193 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part191)) (Route.bc (Route.ab part192))))
private theorem part194 : Route 4 4 6 0 1 14 6 :=
  (Route.split 4 4 2 4 0 0 0 1 5 9 6 (Route.bc (Route.ab part191)) (Route.bc part193))
private theorem part195 : Route 4 4 7 1 2 14 5 :=
  (Route.split 4 4 3 4 1 0 1 1 5 9 5 (Route.bc (Route.ab part66)) (Route.bc part193))
private theorem part196 : Route 4 4 13 1 3 28 5 :=
  (Route.split 4 4 6 7 0 1 1 2 14 14 5 part194 part195)
private theorem part197 : Route 4 8 13 2 6 27 10 :=
  (Route.bc (Route.split 4 13 4 4 1 1 3 3 5 5 27 (Route.bc part196) (Route.bc part196)))
private theorem part198 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part40)) part41)
private theorem part199 : Route 4 4 6 0 2 13 6 :=
  (Route.bc (Route.split 4 6 2 2 0 0 1 1 3 3 13 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part198))))
private theorem part200 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part18) (Route.bc (Route.ab part62)))
private theorem part201 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part200)))
private theorem part202 : Route 2 4 6 2 11 0 1 :=
  (Route.split 2 4 2 4 1 1 3 8 0 0 1 (Route.bc (Route.ab part200)) part201)
private theorem part203 : Route 4 4 6 2 1 11 4 :=
  (Route.bc (Route.split 4 6 2 2 2 0 0 1 1 3 11 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part198))))
private theorem part204 : Route 4 6 8 2 3 10 11 :=
  (Route.split 4 6 4 4 0 2 2 1 6 4 11 (Route.bc part199) (Route.bc part203))
private theorem part205 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part191)) (Route.bc (Route.ab part66)))
private theorem part206 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part191)) part205)
private theorem part207 : Route 4 7 8 2 2 10 14 :=
  (Route.split 4 7 4 4 1 1 1 1 5 5 14 (Route.bc part206) (Route.bc part206))
private theorem part208 : Route 4 8 13 4 5 25 8 :=
  (Route.split 4 8 6 7 2 2 3 2 11 14 8 (Route.bc part204) (Route.bc part207))
private theorem part209 : Route 4 13 16 6 11 18 23 :=
  (Route.split 4 13 8 8 2 4 6 5 10 8 23 (Route.bc part197) (Route.bc part208))
private theorem part210 : Route 2 6 16 2 6 12 4 :=
  (Route.split 2 6 8 8 1 1 3 3 6 6 4 part126 part126)
private theorem part211 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part16) (Route.bc part69))
private theorem part212 : Route 2 3 7 1 0 6 2 :=
  (Route.split 2 3 3 4 0 1 0 0 3 3 2 part59 part211)
private theorem part213 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part16) (Route.bc part16))
private theorem part214 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part16) part98)
private theorem part215 : Route 2 3 9 0 3 7 3 :=
  (Route.split 2 3 4 5 0 0 0 3 4 3 3 part213 part214)
private theorem part216 : Route 2 3 16 1 3 13 2 :=
  (Route.split 2 3 7 9 1 0 0 3 6 7 2 part212 part215)
private theorem part217 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part122) (Route.bc part122)))
private theorem part218 : Route 2 4 16 1 4 13 3 :=
  (Route.split 2 4 8 8 1 0 2 2 6 7 3 part125 part217)
private theorem part219 : Route 2 7 16 2 7 12 5 :=
  (Route.bc (Route.split 2 16 3 4 1 1 3 4 2 3 12 (Route.bc part216) (Route.bc part218)))
private theorem part220 : Route 2 13 16 4 13 10 9 :=
  (Route.bc (Route.split 2 16 6 7 2 2 6 7 4 5 10 (Route.bc part210) (Route.bc part219)))
private theorem part221 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part129)))
private theorem part222 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part64)))
private theorem part223 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part221 part222)
private theorem part224 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part131))))
private theorem part225 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part28)) part224)
private theorem part226 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part163)) (Route.bc part225)))
private theorem part227 : Route 3 5 8 2 5 9 4 :=
  (Route.split 3 5 3 5 1 1 2 3 3 6 4 (Route.bc part225) (Route.bc part226))
private theorem part228 : Route 3 8 9 3 6 9 8 :=
  (Route.split 3 8 4 5 1 2 1 5 5 4 8 (Route.bc part223) (Route.bc part227))
private theorem part229 : Route 3 8 13 4 7 14 7 :=
  (Route.split 3 8 4 9 1 3 1 6 5 9 7 (Route.bc part223) part228)
private theorem part230 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part129)) part222)
private theorem part231 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part28 part129)
private theorem part232 : Route 3 4 7 2 0 8 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 0 0 2 2 8 (Route.bc (Route.ab part231)) (Route.bc (Route.ab part231))))
private theorem part233 : Route 3 4 13 3 1 15 3 :=
  (Route.split 3 4 6 7 1 2 1 0 7 8 3 part230 part232)
private theorem part234 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part98 part129)
private theorem part235 : Route 2 3 13 0 18 1 3 :=
  (Route.split 2 3 6 7 0 0 9 9 0 1 3 part130 part234)
private theorem part236 : Route 3 4 13 0 2 18 6 :=
  (Route.bc (Route.split 3 13 2 2 0 0 1 1 3 3 18 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part235))))
private theorem part237 : Route 3 8 13 3 3 15 9 :=
  (Route.bc (Route.split 3 13 4 4 3 0 1 2 3 6 15 (Route.bc part233) (Route.bc part236)))
private theorem part238 : Route 3 13 16 7 10 16 11 :=
  (Route.split 3 13 8 8 4 3 7 3 7 9 11 (Route.bc part229) (Route.bc part237))
private theorem part239 : Route 5 13 16 11 6 26 20 :=
  (Route.ab (Route.bc (Route.split 13 16 2 3 4 7 10 16 9 11 6 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part238)))))
private theorem part240 : Route 9 13 16 17 0 44 43 :=
  (Route.ab (Route.bc (Route.split 13 16 4 5 6 11 18 26 23 20 0 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part239)))))
private theorem part241 : Route 9 13 30 31 0 84 29 :=
  (Route.split 9 13 14 16 14 17 0 0 40 44 29 part190 part240)
private theorem part242 : Route 6 7 9 2 26 26 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 1 13 13 0 0 26 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34)))))
private theorem part243 : Route 4 7 9 2 26 16 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 1 8 8 0 0 26 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))))
private theorem part244 : Route 7 7 9 3 25 29 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 1 2 13 16 0 0 25 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part243)))))
private theorem part245 : Route 7 9 13 5 55 0 23 :=
  (Route.split 7 9 6 7 2 3 26 29 0 0 23 (Route.bc (Route.ab part242)) (Route.bc (Route.ab part244)))
private theorem part246 : Route 9 13 14 12 0 43 48 :=
  (Route.split 9 13 7 7 7 5 0 0 20 23 48 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part245)))
private theorem part247 : Route 9 13 30 29 0 87 31 :=
  (Route.split 9 13 14 16 12 17 0 0 43 44 31 part246 part240)
private theorem part248 : Route 9 13 60 60 0 171 0 :=
  (Route.split 9 13 30 30 31 29 0 0 84 87 0 part241 part247)
private theorem part249 : Route 9 26 60 120 0 111 0 :=
  (Route.bc (Route.split 9 60 13 13 60 60 0 0 0 0 111 (Route.bc part248) (Route.bc part248)))
private theorem part250 : Route 9 50 60 231 0 0 0 :=
  (Route.bc (Route.split 9 60 24 26 111 120 0 0 0 0 0 (Route.bc part188) (Route.bc part249)))
theorem route_9_50_60 : Route 9 50 60 231 0 0 0 := part250
private theorem part251 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part114)))
private theorem part252 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part7)))))
private theorem part253 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part98)))
private theorem part254 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 0 1 6 7 3 (Route.bc part251) part253)
private theorem part255 : Route 3 7 7 1 2 6 12 :=
  (Route.split 3 7 3 4 0 1 1 1 3 3 12 (Route.bc part254) (Route.bc part117))
private theorem part256 : Route 6 7 7 2 1 18 18 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 1 1 6 12 12 6 1 (Route.bc (Route.ab part255)) (Route.bc (Route.ab (Route.bc part255))))))
private theorem part257 : Route 7 7 9 3 24 30 0 :=
  (Route.split 7 7 3 6 1 2 6 18 12 18 0 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part256)))
private theorem part258 : Route 7 9 13 6 55 0 21 :=
  (Route.split 7 9 6 7 3 3 25 30 0 0 21 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part257)))
private theorem part259 : Route 7 9 25 13 103 0 14 :=
  (Route.split 7 9 12 13 7 6 48 55 0 0 14 part121 part258)
private theorem part260 : Route 2 4 6 0 12 0 4 :=
  (Route.split 2 4 3 3 0 0 6 6 0 0 4 (Route.bc part65) (Route.bc part65))
private theorem part261 : Route 4 4 6 0 0 12 8 :=
  (Route.bc (Route.split 4 6 2 2 0 0 0 0 4 4 12 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part260))))
private theorem part262 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part18) (Route.bc part18))
private theorem part263 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part18 part62)
private theorem part264 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part263))))
private theorem part265 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part40)) part264)
private theorem part266 : Route 4 4 6 1 1 11 6 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 2 4 11 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part260))))
private theorem part267 : Route 4 6 8 1 1 14 11 :=
  (Route.split 4 6 4 4 0 1 0 1 8 6 11 (Route.bc part261) (Route.bc part266))
private theorem part268 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part73))
private theorem part269 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part268 part2)
private theorem part270 : Route 2 3 4 0 2 3 3 :=
  (Route.bc (Route.split 2 4 1 2 0 0 1 1 1 2 3 (Route.bc (Route.ab part269)) (Route.bc part19)))
private theorem part271 : Route 2 3 8 0 2 7 3 :=
  (Route.split 2 3 4 4 0 0 0 2 4 3 3 part213 part270)
private theorem part272 : Route 2 7 8 1 4 6 6 :=
  (Route.bc (Route.split 2 8 3 4 0 1 2 2 3 3 6 (Route.bc part271) (Route.bc part125)))
private theorem part273 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 1 1 1 2 5 (Route.bc part145) (Route.bc part20)))
private theorem part274 : Route 2 7 8 1 4 7 5 :=
  (Route.split 2 7 4 4 0 1 2 2 4 3 5 (Route.bc part113) (Route.bc part273))
private theorem part275 : Route 4 7 8 2 3 13 11 :=
  (Route.ab (Route.bc (Route.split 7 8 2 2 1 1 6 7 6 5 3 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part274)))))
private theorem part276 : Route 4 8 13 3 4 22 12 :=
  (Route.split 4 8 6 7 1 2 1 3 11 11 12 (Route.bc part267) (Route.bc part275))
private theorem part277 : Route 3 4 5 0 8 9 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 4 0 0 9 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part49))))
private theorem part278 : Route 4 5 6 1 15 1 7 :=
  (Route.split 4 5 3 3 0 1 9 6 0 1 7 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part159)))
private theorem part279 : Route 5 6 8 2 2 14 14 :=
  (Route.split 5 6 4 4 1 1 1 1 7 7 14 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part278)))
private theorem part280 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part11))))
private theorem part281 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part280))))
private theorem part282 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part23 part72)
private theorem part283 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part72 (Route.ab part282))
private theorem part284 : Route 1 1 5 1 1 2 0 :=
  (Route.split 1 1 2 3 0 1 0 1 1 1 0 part73 part283)
private theorem part285 : Route 1 2 5 1 3 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 1 2 1 0 0 2 (Route.bc part11) (Route.bc part284)))
private theorem part286 : Route 2 2 5 1 3 5 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 1 0 2 3 0 0 3 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part161)))))
private theorem part287 : Route 2 4 5 1 7 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 1 4 3 0 0 5 (Route.bc part281) (Route.bc part286)))
private theorem part288 : Route 2 4 5 0 8 6 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 0 0 6 (Route.bc part281) (Route.bc part281)))
private theorem part289 : Route 2 5 8 1 15 0 5 :=
  (Route.split 2 5 4 4 1 0 7 8 0 0 5 (Route.bc part287) (Route.bc part288))
private theorem part290 : Route 2 5 8 0 16 0 6 :=
  (Route.split 2 5 4 4 0 0 8 8 0 0 6 (Route.bc part288) (Route.bc part288))
private theorem part291 : Route 4 5 8 1 15 0 11 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 0 0 0 5 6 15 (Route.bc (Route.ab part289)) (Route.bc (Route.ab part290)))))
private theorem part292 : Route 5 7 8 2 1 14 18 :=
  (Route.bc (Route.split 5 8 3 4 1 1 1 0 7 11 14 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part291))))
private theorem part293 : Route 5 8 13 4 3 32 12 :=
  (Route.split 5 8 6 7 2 2 2 1 14 18 12 (Route.bc part279) (Route.bc part292))
private theorem part294 : Route 8 9 13 7 54 0 24 :=
  (Route.bc (Route.split 8 13 4 5 3 4 22 32 12 12 0 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part293))))
private theorem part295 : Route 8 9 25 15 101 0 16 :=
  (Route.split 8 9 12 13 8 7 47 54 0 0 16 part141 part294)
private theorem part296 : Route 9 15 25 28 0 88 30 :=
  (Route.bc (Route.split 9 25 7 8 13 15 0 0 14 16 88 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part295))))
private theorem part297 : Route 4 4 13 1 2 29 5 :=
  (Route.split 4 4 6 7 0 1 1 1 14 15 5 part194 part206)
private theorem part298 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part16 part16)
private theorem part299 : Route 2 2 13 0 1 12 2 :=
  (Route.split 2 2 6 7 0 0 0 1 6 6 2 part298 part20)
private theorem part300 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part22 part16)
private theorem part301 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 part16 part123)
private theorem part302 : Route 2 2 13 1 1 11 1 :=
  (Route.split 2 2 6 7 0 1 1 0 5 6 1 part300 part301)
private theorem part303 : Route 2 4 13 1 2 11 3 :=
  (Route.bc (Route.split 2 13 2 2 0 1 1 1 2 1 11 (Route.bc part299) (Route.bc part302)))
private theorem part304 : Route 2 3 6 0 8 1 3 :=
  (Route.split 2 3 3 3 0 0 5 3 0 1 3 part80 part98)
private theorem part305 : Route 2 3 13 1 17 1 2 :=
  (Route.split 2 3 6 7 0 1 8 9 1 0 2 part304 part231)
private theorem part306 : Route 3 4 13 1 2 17 5 :=
  (Route.bc (Route.split 3 13 2 2 0 1 1 1 3 2 17 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part305))))
private theorem part307 : Route 4 5 13 2 28 1 8 :=
  (Route.bc (Route.split 4 13 2 3 1 1 11 17 3 5 1 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part306))))
private theorem part308 : Route 4 9 13 3 57 0 13 :=
  (Route.bc (Route.split 4 13 4 5 1 2 29 28 5 8 0 (Route.bc (Route.ab part297)) (Route.bc part307)))
private theorem part309 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part310 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part282)
private theorem part311 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 0 1 0 part309 part310)
private theorem part312 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 0 3 0 0 1 (Route.bc part311) (Route.bc (Route.ab part11))))
private theorem part313 : Route 2 2 5 1 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 1 3 1 0 0 3 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part312)))))
private theorem part314 : Route 2 4 5 1 8 4 0 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 5 0 0 4 (Route.bc part313) (Route.bc part30)))
private theorem part315 : Route 2 4 9 1 14 8 0 :=
  (Route.split 2 4 4 5 0 1 6 8 4 4 0 (Route.bc part192) part314)
private theorem part316 : Route 4 4 9 2 13 16 0 :=
  (Route.ab (Route.bc (Route.split 4 9 2 2 1 1 8 8 0 0 13 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part315)))))
private theorem part317 : Route 4 7 9 3 29 12 0 :=
  (Route.bc (Route.split 4 9 3 4 1 2 13 16 0 0 12 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part316))))
private theorem part318 : Route 4 9 13 5 55 0 10 :=
  (Route.split 4 9 6 7 2 3 26 29 0 0 10 (Route.bc part180) (Route.bc part317))
private theorem part319 : Route 8 9 13 8 52 0 23 :=
  (Route.ab (Route.bc (Route.split 9 13 4 4 3 5 0 0 13 10 52 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part318)))))
private theorem part320 : Route 9 13 15 15 0 43 45 :=
  (Route.split 9 13 7 8 7 8 0 0 20 23 45 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part319)))
private theorem part321 : Route 9 15 26 30 0 90 28 :=
  (Route.split 9 15 13 13 15 15 0 0 45 45 28 (Route.bc part320) (Route.bc part320))
private theorem part322 : Route 9 15 51 58 0 178 0 :=
  (Route.split 9 15 25 26 28 30 0 0 88 90 0 part296 part321)
private theorem part323 : Route 9 30 51 116 0 120 0 :=
  (Route.bc (Route.split 9 51 15 15 58 58 0 0 0 0 120 (Route.bc part322) (Route.bc part322)))
private theorem part324 : Route 8 9 26 16 104 0 15 :=
  (Route.split 8 9 13 13 8 8 52 52 0 0 15 part319 part319)
private theorem part325 : Route 8 9 51 31 205 0 0 :=
  (Route.split 8 9 25 26 15 16 101 104 0 0 0 part295 part324)
private theorem part326 : Route 9 16 51 62 0 174 0 :=
  (Route.bc (Route.split 9 51 8 8 31 31 0 0 0 0 174 (Route.bc (Route.ab part325)) (Route.bc (Route.ab part325))))
private theorem part327 : Route 9 31 51 120 0 116 0 :=
  (Route.bc (Route.split 9 51 15 16 58 62 0 0 0 0 116 (Route.bc part322) (Route.bc part326)))
private theorem part328 : Route 9 51 61 236 0 0 0 :=
  (Route.split 9 51 30 31 116 120 0 0 0 0 0 (Route.bc part323) (Route.bc part327))
theorem route_9_51_61 : Route 9 51 61 236 0 0 0 := part328
private theorem part329 : Route 9 13 15 13 0 46 47 :=
  (Route.split 9 13 7 8 5 8 0 0 23 23 47 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part319)))
private theorem part330 : Route 9 13 31 30 0 90 30 :=
  (Route.split 9 13 15 16 13 17 0 0 46 44 30 part329 part240)
private theorem part331 : Route 9 13 62 60 0 180 0 :=
  (Route.split 9 13 31 31 30 30 0 0 90 90 0 part330 part330)
private theorem part332 : Route 9 26 62 120 0 120 0 :=
  (Route.bc (Route.split 9 62 13 13 60 60 0 0 0 0 120 (Route.bc part331) (Route.bc part331)))
private theorem part333 : Route 9 52 62 240 0 0 0 :=
  (Route.bc (Route.split 9 62 26 26 120 120 0 0 0 0 0 (Route.bc part332) (Route.bc part332)))
theorem route_9_52_62 : Route 9 52 62 240 0 0 0 := part333
private theorem part334 : Route 1 3 5 1 6 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 1 3 3 0 0 1 (Route.bc (Route.ab part11)) (Route.bc part312)))
private theorem part335 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part5) (Route.bc part79))
private theorem part336 : Route 1 3 5 0 7 3 0 :=
  (Route.split 1 3 2 3 0 0 3 4 1 2 0 (Route.bc part3) (Route.bc part335))
private theorem part337 : Route 2 3 5 1 6 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 1 3 0 0 6 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part336)))))
private theorem part338 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part16)) (Route.bc part80))
private theorem part339 : Route 2 5 6 1 14 0 4 :=
  (Route.split 2 5 3 3 1 0 6 8 0 0 4 (Route.bc part337) (Route.bc part338))
private theorem part340 : Route 2 6 9 1 27 7 0 :=
  (Route.split 2 6 4 5 0 1 13 14 3 4 0 (Route.bc part198) (Route.bc part339))
private theorem part341 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part40)))
private theorem part342 : Route 2 4 7 0 16 1 3 :=
  (Route.split 2 4 3 4 0 0 6 10 1 0 3 (Route.bc part176) part341)
private theorem part343 : Route 2 7 9 1 31 7 0 :=
  (Route.split 2 7 4 5 0 1 16 15 3 4 0 (Route.bc part342) (Route.bc part32))
private theorem part344 : Route 2 9 13 2 58 0 6 :=
  (Route.split 2 9 6 7 1 1 27 31 0 0 6 (Route.bc part340) (Route.bc part343))
private theorem part345 : Route 4 9 13 4 56 0 12 :=
  (Route.ab (Route.bc (Route.split 9 13 2 2 2 2 0 0 6 6 56 (Route.bc (Route.ab part344)) (Route.bc (Route.ab part344)))))
private theorem part346 : Route 8 9 13 7 53 0 25 :=
  (Route.ab (Route.bc (Route.split 9 13 4 4 4 3 0 0 12 13 53 (Route.bc (Route.ab part345)) (Route.bc (Route.ab part308)))))
private theorem part347 : Route 8 9 13 6 54 0 26 :=
  (Route.ab (Route.bc (Route.split 9 13 4 4 3 3 0 0 13 13 54 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part308)))))
private theorem part348 : Route 8 9 26 13 107 0 19 :=
  (Route.split 8 9 13 13 7 6 53 54 0 0 19 part346 part347)
private theorem part349 : Route 9 16 26 29 0 91 34 :=
  (Route.bc (Route.split 9 26 8 8 16 13 0 0 15 19 91 (Route.bc (Route.ab part324)) (Route.bc (Route.ab part348))))
private theorem part350 : Route 9 26 31 59 0 62 61 :=
  (Route.split 9 26 15 16 30 29 0 0 28 34 61 (Route.bc part321) (Route.bc part349))
private theorem part351 : Route 4 7 9 2 30 14 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 1 7 7 0 0 30 (Route.bc (Route.ab part343)) (Route.bc (Route.ab part343)))))
private theorem part352 : Route 7 8 9 4 28 28 0 :=
  (Route.bc (Route.split 7 9 4 4 2 2 14 14 0 0 28 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part351))))
private theorem part353 : Route 7 9 15 8 51 0 24 :=
  (Route.split 7 9 7 8 4 4 23 28 0 0 24 (Route.bc part120) (Route.bc part352))
private theorem part354 : Route 4 4 7 0 2 12 8 :=
  (Route.bc (Route.split 4 7 2 2 0 0 1 1 4 4 12 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21))))
private theorem part355 : Route 4 7 7 1 3 11 13 :=
  (Route.bc (Route.split 4 7 3 4 1 0 1 2 5 8 11 (Route.bc (Route.ab part67)) (Route.bc part354)))
private theorem part356 : Route 7 7 9 4 22 29 0 :=
  (Route.split 7 7 4 5 1 3 11 11 13 16 0 (Route.bc (Route.ab part355)) (Route.bc (Route.ab part119)))
private theorem part357 : Route 2 5 7 1 16 0 4 :=
  (Route.split 2 5 3 4 0 1 8 8 0 0 4 (Route.bc part338) (Route.bc part314))
private theorem part358 : Route 2 7 9 1 32 7 0 :=
  (Route.split 2 7 4 5 0 1 16 16 3 4 0 (Route.bc part342) (Route.bc part357))
private theorem part359 : Route 4 7 9 2 31 14 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 1 7 7 0 0 31 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part358)))))
private theorem part360 : Route 1 3 9 0 15 4 0 :=
  (Route.split 1 3 4 5 0 0 6 9 2 2 0 part4 part47)
private theorem part361 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part72 (Route.ab part72))
private theorem part362 : Route 1 1 5 1 2 2 0 :=
  (Route.split 1 1 2 3 0 1 1 1 1 1 0 part361 part283)
private theorem part363 : Route 1 2 5 1 4 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 1 2 2 0 0 2 (Route.bc part11) (Route.bc part362)))
private theorem part364 : Route 1 2 9 1 7 3 0 :=
  (Route.split 1 2 4 5 0 1 3 4 1 2 0 part269 part363)
private theorem part365 : Route 1 2 9 0 10 4 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 5 5 0 0 4 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12))))
private theorem part366 : Route 1 4 9 1 17 3 0 :=
  (Route.bc (Route.split 1 9 2 2 1 0 7 10 0 0 3 (Route.bc part364) (Route.bc part365)))
private theorem part367 : Route 1 7 9 1 32 3 0 :=
  (Route.bc (Route.split 1 9 3 4 0 1 15 17 0 0 3 (Route.bc part360) (Route.bc part366)))
private theorem part368 : Route 1 2 2 0 2 1 1 :=
  (Route.split 1 2 1 1 0 0 1 1 1 0 1 (Route.bc part361) (Route.bc part1))
private theorem part369 : Route 1 2 2 0 3 1 1 :=
  (Route.split 1 2 1 1 0 0 2 1 0 1 1 (Route.bc (Route.ab part172)) (Route.bc part361))
private theorem part370 : Route 1 2 4 0 5 2 1 :=
  (Route.split 1 2 2 2 0 0 2 3 1 1 1 part368 part369)
private theorem part371 : Route 1 1 3 0 2 3 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 2 0 (Route.bc (Route.ab part72)) part172)
private theorem part372 : Route 1 1 5 0 3 5 0 :=
  (Route.split 1 1 2 3 0 0 1 2 2 3 0 part172 part371)
private theorem part373 : Route 1 2 5 1 7 2 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 2 5 0 0 2 (Route.bc part362) (Route.bc (Route.ab part372))))
private theorem part374 : Route 1 2 9 1 12 4 0 :=
  (Route.split 1 2 4 5 0 1 5 7 2 2 0 part370 part373)
private theorem part375 : Route 1 4 9 1 20 4 0 :=
  (Route.bc (Route.split 1 9 2 2 1 0 12 8 0 0 4 (Route.bc part374) (Route.bc part13)))
private theorem part376 : Route 1 7 9 1 32 4 0 :=
  (Route.bc (Route.split 1 9 3 4 0 1 12 20 0 0 4 (Route.bc part9) (Route.bc part375)))
private theorem part377 : Route 2 7 9 2 31 7 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 1 1 1 3 4 0 0 31 (Route.bc (Route.ab part367)) (Route.bc (Route.ab part376)))))
private theorem part378 : Route 4 7 9 3 30 14 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 2 1 7 7 0 0 30 (Route.bc (Route.ab part377)) (Route.bc (Route.ab part358)))))
private theorem part379 : Route 7 8 9 5 28 28 0 :=
  (Route.bc (Route.split 7 9 4 4 2 3 14 14 0 0 28 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part378))))
private theorem part380 : Route 7 9 15 9 50 0 24 :=
  (Route.split 7 9 7 8 4 5 22 28 0 0 24 (Route.bc part356) (Route.bc part379))
private theorem part381 : Route 9 14 15 17 0 42 48 :=
  (Route.bc (Route.split 9 15 7 7 8 9 0 0 24 24 42 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part380))))
private theorem part382 : Route 9 15 27 30 0 95 29 :=
  (Route.split 9 15 13 14 13 17 0 0 47 48 29 (Route.bc part329) (Route.bc part381))
private theorem part383 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 part3 part103)
private theorem part384 : Route 2 2 7 0 0 7 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 0 0 1 1 7 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part383))))
private theorem part385 : Route 2 2 14 0 1 13 2 :=
  (Route.split 2 2 7 7 0 0 1 0 6 7 2 part20 part384)
private theorem part386 : Route 2 2 14 1 1 12 1 :=
  (Route.split 2 2 7 7 0 1 0 1 7 5 1 part384 part145)
private theorem part387 : Route 2 4 14 1 2 12 3 :=
  (Route.bc (Route.split 2 14 2 2 0 1 1 1 2 1 12 (Route.bc part385) (Route.bc part386)))
private theorem part388 : Route 4 4 14 2 1 24 6 :=
  (Route.ab (Route.bc (Route.split 4 14 2 2 1 1 12 12 3 3 1 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part387)))))
private theorem part389 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part268)) (Route.bc part18))
private theorem part390 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part389) (Route.bc part27))
private theorem part391 : Route 2 4 5 0 8 5 1 :=
  (Route.split 2 4 2 3 0 0 3 5 2 3 1 (Route.bc (Route.ab part19)) (Route.bc part390))
private theorem part392 : Route 4 4 5 0 8 11 1 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 0 6 5 0 1 8 (Route.bc (Route.ab part288)) (Route.bc (Route.ab part391)))))
private theorem part393 : Route 4 5 7 0 20 1 8 :=
  (Route.split 4 5 3 4 0 0 9 11 0 1 8 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part392)))
private theorem part394 : Route 4 5 14 1 38 2 7 :=
  (Route.split 4 5 7 7 0 1 20 18 1 1 7 part393 part118)
private theorem part395 : Route 4 9 14 3 62 0 13 :=
  (Route.bc (Route.split 4 14 4 5 2 1 24 38 6 7 0 (Route.bc (Route.ab part388)) (Route.bc part394)))
private theorem part396 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part3)
private theorem part397 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part396)) (Route.bc (Route.ab part396))))
private theorem part398 : Route 2 4 5 0 10 0 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 2 2 0 (Route.bc (Route.ab part397)) (Route.bc (Route.ab part397))))
private theorem part399 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part62 part22)
private theorem part400 : Route 2 2 5 0 2 6 1 :=
  (Route.split 2 2 2 3 0 0 1 1 2 4 1 (Route.bc part18) part175)
private theorem part401 : Route 2 4 5 1 9 1 2 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 6 1 1 1 (Route.bc (Route.ab part399)) (Route.bc (Route.ab part400))))
private theorem part402 : Route 4 4 5 1 1 9 6 :=
  (Route.bc (Route.split 4 5 2 2 0 1 0 1 4 2 9 (Route.bc (Route.ab part398)) (Route.bc (Route.ab part401))))
private theorem part403 : Route 4 5 9 2 21 13 0 :=
  (Route.split 4 5 4 5 1 1 9 12 6 7 0 (Route.bc (Route.ab part402)) (Route.bc part91))
private theorem part404 : Route 4 8 9 3 34 12 0 :=
  (Route.bc (Route.split 4 9 3 5 1 2 13 21 0 0 12 (Route.bc (Route.ab part51)) (Route.bc part403)))
private theorem part405 : Route 4 9 14 5 60 0 10 :=
  (Route.split 4 9 6 8 2 3 26 34 0 0 10 (Route.bc part180) (Route.bc part404))
private theorem part406 : Route 8 9 14 8 57 0 23 :=
  (Route.ab (Route.bc (Route.split 9 14 4 4 3 5 0 0 13 10 57 (Route.bc (Route.ab part395)) (Route.bc (Route.ab part405)))))
private theorem part407 : Route 8 9 27 16 109 0 15 :=
  (Route.split 8 9 13 14 8 8 52 57 0 0 15 part319 part406)
private theorem part408 : Route 9 16 27 32 0 93 30 :=
  (Route.bc (Route.split 9 27 8 8 16 16 0 0 15 15 93 (Route.bc (Route.ab part407)) (Route.bc (Route.ab part407))))
private theorem part409 : Route 9 27 31 62 0 59 63 :=
  (Route.split 9 27 15 16 30 32 0 0 29 30 63 (Route.bc part382) (Route.bc part408))
private theorem part410 : Route 9 31 53 121 0 124 0 :=
  (Route.split 9 31 26 27 59 62 0 0 61 63 0 (Route.bc part350) (Route.bc part409))
private theorem part411 : Route 2 6 8 0 3 7 6 :=
  (Route.bc (Route.split 2 8 2 4 0 0 1 2 2 4 7 (Route.bc part122) (Route.bc part217)))
private theorem part412 : Route 2 8 12 1 6 11 6 :=
  (Route.split 2 8 6 6 1 0 3 3 5 6 6 (Route.bc part126) (Route.bc part411))
private theorem part413 : Route 2 2 12 0 1 11 2 :=
  (Route.split 2 2 6 6 0 0 1 0 5 6 2 part300 part298)
private theorem part414 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 1 0 0 1 2 2 1 part69 part22)
private theorem part415 : Route 2 2 12 1 1 10 1 :=
  (Route.split 2 2 6 6 1 0 1 0 4 6 1 part414 part298)
private theorem part416 : Route 2 4 12 1 2 10 3 :=
  (Route.bc (Route.split 2 12 2 2 0 1 1 1 2 1 10 (Route.bc part413) (Route.bc part415)))
private theorem part417 : Route 2 4 12 2 2 9 2 :=
  (Route.bc (Route.split 2 12 2 2 1 1 1 1 1 1 9 (Route.bc part415) (Route.bc part415)))
private theorem part418 : Route 2 8 12 3 4 8 5 :=
  (Route.bc (Route.split 2 12 4 4 1 2 2 2 3 2 8 (Route.bc part416) (Route.bc part417)))
private theorem part419 : Route 4 8 12 4 3 19 11 :=
  (Route.ab (Route.bc (Route.split 8 12 2 2 1 3 11 8 6 5 3 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part418)))))
private theorem part420 : Route 2 8 8 1 4 6 7 :=
  (Route.bc (Route.split 2 8 4 4 0 1 2 2 4 3 6 (Route.bc part217) (Route.bc part125)))
private theorem part421 : Route 4 8 8 2 3 13 13 :=
  (Route.ab (Route.bc (Route.split 8 8 2 2 1 1 6 7 7 6 3 (Route.bc (Route.ab part420)) (Route.bc (Route.ab (Route.bc part420))))))
private theorem part422 : Route 4 8 14 3 4 24 12 :=
  (Route.split 4 8 6 8 1 2 1 3 11 13 12 (Route.bc part267) part421)
private theorem part423 : Route 4 8 26 7 7 43 8 :=
  (Route.split 4 8 12 14 4 3 3 4 19 24 8 part419 part422)
private theorem part424 : Route 5 5 8 1 1 15 13 :=
  (Route.bc (Route.split 5 8 2 3 0 1 0 1 6 7 15 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part166))))
private theorem part425 : Route 5 8 11 3 3 27 13 :=
  (Route.split 5 8 5 6 1 2 1 2 13 14 13 (Route.bc part424) (Route.bc part279))
private theorem part426 : Route 2 5 6 0 18 0 4 :=
  (Route.split 2 5 3 3 0 0 9 9 0 0 4 (Route.bc part49) (Route.bc part49))
private theorem part427 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 1 0 0 1 3 4 1 part123 part84)
private theorem part428 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part61)))
private theorem part429 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part61)) part131)
private theorem part430 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part428 part429)
private theorem part431 : Route 2 5 9 1 22 1 3 :=
  (Route.bc (Route.split 2 9 2 3 1 0 7 15 1 2 1 (Route.bc (Route.ab part427)) (Route.bc part430)))
private theorem part432 : Route 2 5 15 1 40 1 3 :=
  (Route.split 2 5 6 9 0 1 18 22 0 1 3 part426 part431)
private theorem part433 : Route 4 5 15 2 39 2 6 :=
  (Route.ab (Route.bc (Route.split 5 15 2 2 1 1 1 1 3 3 39 (Route.bc (Route.ab part432)) (Route.bc (Route.ab part432)))))
private theorem part434 : Route 5 8 15 4 4 37 12 :=
  (Route.bc (Route.split 5 15 4 4 2 2 2 2 6 6 37 (Route.bc (Route.ab part433)) (Route.bc (Route.ab part433))))
private theorem part435 : Route 5 8 26 7 7 64 9 :=
  (Route.split 5 8 11 15 3 4 3 4 27 37 9 part425 part434)
private theorem part436 : Route 8 9 26 14 107 0 17 :=
  (Route.bc (Route.split 8 26 4 5 7 7 43 64 8 9 0 (Route.bc (Route.ab part423)) (Route.bc (Route.ab part435))))
private theorem part437 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part17 part69)
private theorem part438 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part437)) (Route.bc (Route.ab part84))))
private theorem part439 : Route 4 4 5 2 0 7 6 :=
  (Route.bc (Route.split 4 5 2 2 1 1 0 0 3 3 7 (Route.bc (Route.ab part438)) (Route.bc (Route.ab part438))))
private theorem part440 : Route 4 4 5 0 1 9 8 :=
  (Route.split 4 4 2 3 0 0 0 1 4 5 8 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part42)))
private theorem part441 : Route 4 5 8 2 1 14 7 :=
  (Route.split 4 5 4 4 2 0 0 1 6 8 7 (Route.bc part439) (Route.bc part440))
private theorem part442 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part22)) (Route.bc part98))
private theorem part443 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part48))))
private theorem part444 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part442)) (Route.bc (Route.ab part443)))
private theorem part445 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part162)))))
private theorem part446 : Route 5 5 5 0 1 10 14 :=
  (Route.bc (Route.split 5 5 2 3 0 0 0 1 6 8 10 (Route.bc (Route.ab part445)) (Route.bc (Route.ab part165))))
private theorem part447 : Route 5 5 8 1 2 14 13 :=
  (Route.split 5 5 3 5 1 0 1 1 4 10 13 (Route.bc (Route.ab part444)) part446)
private theorem part448 : Route 5 8 9 3 28 20 0 :=
  (Route.split 5 8 4 5 2 1 14 14 7 13 0 (Route.bc (Route.ab part441)) (Route.bc (Route.ab part447)))
private theorem part449 : Route 4 4 8 2 1 12 6 :=
  (Route.ab (Route.bc (Route.split 4 8 2 2 1 1 6 6 3 3 1 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part125)))))
private theorem part450 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part19) (Route.bc part19)))
private theorem part451 : Route 4 4 5 1 7 9 1 :=
  (Route.split 4 4 2 3 0 1 3 4 4 5 1 (Route.bc (Route.ab part450)) (Route.bc (Route.ab part222)))
private theorem part452 : Route 2 2 5 0 4 4 1 :=
  (Route.split 2 2 2 3 0 0 1 3 2 2 1 (Route.bc part18) (Route.ab part389))
private theorem part453 : Route 2 4 5 0 10 4 1 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 4 0 1 4 (Route.bc (Route.ab part281)) (Route.bc part452)))
private theorem part454 : Route 4 4 5 0 9 10 1 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 5 1 0 10 (Route.bc (Route.ab part453)) (Route.bc (Route.ab part31))))
private theorem part455 : Route 4 5 8 1 16 2 9 :=
  (Route.split 4 5 4 4 1 0 7 9 1 1 9 (Route.bc part451) (Route.bc part454))
private theorem part456 : Route 4 8 9 3 28 15 0 :=
  (Route.split 4 8 4 5 2 1 12 16 6 9 0 (Route.bc (Route.ab part449)) (Route.bc part455))
private theorem part457 : Route 8 9 9 6 35 0 25 :=
  (Route.split 8 9 4 5 3 3 15 20 0 0 25 (Route.bc (Route.ab part456)) (Route.bc (Route.ab part448)))
private theorem part458 : Route 8 9 14 9 55 0 22 :=
  (Route.split 8 9 5 9 3 6 20 35 0 0 22 (Route.bc (Route.ab part448)) part457)
private theorem part459 : Route 8 9 27 17 107 0 14 :=
  (Route.split 8 9 13 14 8 9 52 55 0 0 14 part319 part458)
private theorem part460 : Route 8 9 53 31 214 0 0 :=
  (Route.split 8 9 26 27 14 17 107 107 0 0 0 part436 part459)
private theorem part461 : Route 9 16 53 62 0 183 0 :=
  (Route.bc (Route.split 9 53 8 8 31 31 0 0 0 0 183 (Route.bc (Route.ab part460)) (Route.bc (Route.ab part460))))
private theorem part462 : Route 9 32 53 124 0 121 0 :=
  (Route.bc (Route.split 9 53 16 16 62 62 0 0 0 0 121 (Route.bc part461) (Route.bc part461)))
private theorem part463 : Route 9 53 63 245 0 0 0 :=
  (Route.split 9 53 31 32 121 124 0 0 0 0 0 (Route.bc part410) (Route.bc part462))
theorem route_9_53_63 : Route 9 53 63 245 0 0 0 := part463
private theorem part464 : Route 2 4 6 0 15 0 3 :=
  (Route.split 2 4 2 4 0 0 5 10 0 0 3 (Route.bc (Route.ab part40)) part341)
private theorem part465 : Route 4 4 6 0 0 15 6 :=
  (Route.bc (Route.split 4 6 2 2 0 0 0 0 3 3 15 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part464))))
private theorem part466 : Route 1 1 6 0 1 5 0 :=
  (Route.split 1 1 3 3 0 0 0 1 3 2 0 part56 part5)
private theorem part467 : Route 1 2 6 0 10 1 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 5 5 0 0 1 (Route.bc (Route.ab part466)) (Route.bc (Route.ab part466))))
private theorem part468 : Route 2 2 6 0 2 10 0 :=
  (Route.bc (Route.split 2 6 1 1 0 0 1 1 0 0 10 (Route.bc (Route.ab part467)) (Route.bc (Route.ab part467))))
private theorem part469 : Route 2 4 6 1 14 1 1 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 10 1 0 1 (Route.bc (Route.ab part414)) (Route.bc (Route.ab part468))))
private theorem part470 : Route 4 4 6 1 1 14 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 0 1 3 1 14 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part469))))
private theorem part471 : Route 4 6 6 1 1 7 14 :=
  (Route.split 4 6 2 4 0 1 0 1 3 4 14 (Route.bc (Route.ab part464)) (Route.bc part470))
private theorem part472 : Route 4 6 10 1 1 13 14 :=
  (Route.split 4 6 4 6 0 1 0 1 6 7 14 (Route.bc part465) part471)
private theorem part473 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part98 part70)
private theorem part474 : Route 3 4 6 2 6 2 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 3 2 2 2 (Route.bc (Route.ab part473)) (Route.bc (Route.ab part473))))
private theorem part475 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part94) (Route.bc part94)))
private theorem part476 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part475)) (Route.bc (Route.ab part475)))))
private theorem part477 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part476)))
private theorem part478 : Route 4 4 4 0 1 5 10 :=
  (Route.split 4 4 2 2 0 0 0 1 3 2 10 (Route.bc (Route.ab part341)) (Route.bc (Route.ab part477)))
private theorem part479 : Route 4 4 6 0 1 8 10 :=
  (Route.split 4 4 2 4 0 0 0 1 3 5 10 (Route.bc (Route.ab part341)) part478)
private theorem part480 : Route 4 6 7 2 3 14 6 :=
  (Route.split 4 6 3 4 2 0 2 1 4 10 6 (Route.bc (Route.ab part474)) (Route.bc part479))
private theorem part481 : Route 4 7 10 3 4 11 13 :=
  (Route.split 4 7 4 6 1 2 1 3 5 6 13 (Route.bc part206) (Route.bc part480))
private theorem part482 : Route 4 10 13 4 5 27 10 :=
  (Route.split 4 10 6 7 1 3 1 4 14 13 10 (Route.bc part472) (Route.bc part481))
private theorem part483 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part300) (Route.bc part300)))
private theorem part484 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab part483)) (Route.bc (Route.ab part230))))
private theorem part485 : Route 4 5 7 2 14 0 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 0 0 4 4 14 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part32)))))
private theorem part486 : Route 4 5 13 3 26 1 7 :=
  (Route.split 4 5 6 7 1 2 12 14 1 0 7 part484 part485)
private theorem part487 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part300) (Route.bc part414)))
private theorem part488 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part300) (Route.bc part487)))
private theorem part489 : Route 2 3 7 0 0 7 3 :=
  (Route.split 2 3 3 4 0 0 0 0 3 4 3 part59 part213)
private theorem part490 : Route 2 6 7 1 0 6 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 0 0 3 2 6 (Route.bc part489) (Route.bc part212)))
private theorem part491 : Route 2 6 13 2 3 10 4 :=
  (Route.split 2 6 6 7 1 1 3 0 4 6 4 part488 part490)
private theorem part492 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part130)) (Route.bc part133))
private theorem part493 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part234))))
private theorem part494 : Route 3 6 7 0 3 9 9 :=
  (Route.bc (Route.split 3 7 2 4 0 0 1 2 3 6 9 (Route.bc (Route.ab part234)) (Route.bc part493)))
private theorem part495 : Route 3 6 13 0 5 17 9 :=
  (Route.split 3 6 6 7 0 0 2 3 8 9 9 part492 part494)
private theorem part496 : Route 5 6 13 2 3 27 13 :=
  (Route.ab (Route.bc (Route.split 6 13 2 3 2 0 10 17 4 9 3 (Route.bc (Route.ab part491)) (Route.bc (Route.ab part495)))))
private theorem part497 : Route 5 10 13 5 4 24 20 :=
  (Route.bc (Route.split 5 13 4 6 3 2 1 3 7 13 24 (Route.bc (Route.ab part486)) (Route.bc part496)))
private theorem part498 : Route 9 10 13 9 0 51 30 :=
  (Route.ab (Route.bc (Route.split 10 13 4 5 4 5 27 24 10 20 0 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part497)))))
private theorem part499 : Route 9 13 18 17 0 53 43 :=
  (Route.split 9 13 8 10 8 9 0 0 23 30 43 (Route.bc (Route.ab part319)) (Route.bc part498))
private theorem part500 : Route 9 13 33 30 0 99 30 :=
  (Route.split 9 13 15 18 13 17 0 0 46 53 30 part329 part499)
private theorem part501 : Route 9 13 64 60 0 189 0 :=
  (Route.split 9 13 31 33 30 30 0 0 90 99 0 part330 part500)
private theorem part502 : Route 9 26 64 120 0 129 0 :=
  (Route.bc (Route.split 9 64 13 13 60 60 0 0 0 0 129 (Route.bc part501) (Route.bc part501)))
private theorem part503 : Route 9 13 17 16 0 50 44 :=
  (Route.split 9 13 7 10 7 9 0 0 20 30 44 (Route.bc (Route.ab part189)) (Route.bc part498))
private theorem part504 : Route 9 13 31 28 0 93 32 :=
  (Route.split 9 13 14 17 12 16 0 0 43 50 32 part246 part503)
private theorem part505 : Route 2 7 9 0 28 10 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 1 0 0 5 5 0 0 28 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part15)))))
private theorem part506 : Route 4 7 9 1 27 18 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 0 1 10 8 0 0 27 (Route.bc (Route.ab part505)) (Route.bc (Route.ab part33)))))
private theorem part507 : Route 7 8 9 3 34 25 0 :=
  (Route.bc (Route.split 7 9 4 4 2 1 16 18 0 0 25 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part506))))
private theorem part508 : Route 7 9 15 6 63 0 22 :=
  (Route.split 7 9 7 8 3 3 29 34 0 0 22 (Route.bc (Route.ab part244)) (Route.bc part507))
private theorem part509 : Route 8 9 10 6 40 0 25 :=
  (Route.split 8 9 5 5 3 3 20 20 0 0 25 (Route.bc (Route.ab part448)) (Route.bc (Route.ab part448)))
private theorem part510 : Route 8 9 15 9 60 0 22 :=
  (Route.split 8 9 5 10 3 6 20 40 0 0 22 (Route.bc (Route.ab part448)) part509)
private theorem part511 : Route 9 15 15 15 0 44 54 :=
  (Route.split 9 15 7 8 6 9 0 0 22 22 54 (Route.bc (Route.ab part508)) (Route.bc (Route.ab part510)))
private theorem part512 : Route 9 15 16 18 0 44 51 :=
  (Route.split 9 15 8 8 9 9 0 0 22 22 51 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part510)))
private theorem part513 : Route 9 15 31 33 0 88 36 :=
  (Route.split 9 15 15 16 15 18 0 0 44 44 36 part511 part512)
private theorem part514 : Route 9 28 31 61 0 60 68 :=
  (Route.bc (Route.split 9 31 13 15 28 33 0 0 32 36 60 (Route.bc part504) (Route.bc part513)))
private theorem part515 : Route 9 13 17 14 0 53 46 :=
  (Route.split 9 13 7 10 5 9 0 0 23 30 46 (Route.bc (Route.ab part245)) (Route.bc part498))
private theorem part516 : Route 9 13 33 31 0 97 29 :=
  (Route.split 9 13 16 17 17 14 0 0 44 53 29 part240 part515)
private theorem part517 : Route 2 4 7 1 12 0 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 6 6 1 2 0 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part20))))
private theorem part518 : Route 4 5 7 2 2 11 7 :=
  (Route.bc (Route.split 4 7 2 3 1 1 0 2 3 4 11 (Route.bc (Route.ab part517)) (Route.bc (Route.ab part101))))
private theorem part519 : Route 4 7 9 2 3 15 11 :=
  (Route.split 4 7 4 5 0 2 1 2 8 7 11 (Route.bc part107) (Route.bc part518))
private theorem part520 : Route 2 3 5 1 7 3 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part313))))
private theorem part521 : Route 3 5 5 2 8 0 6 :=
  (Route.split 3 5 2 3 1 1 3 5 0 0 6 (Route.bc (Route.ab part520)) (Route.bc part109))
private theorem part522 : Route 4 5 5 0 10 1 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 6 5 10 (Route.bc (Route.ab part445)) (Route.bc (Route.ab part164)))))
private theorem part523 : Route 5 5 7 2 1 17 8 :=
  (Route.split 5 5 3 4 2 0 0 1 6 11 8 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part522)))
private theorem part524 : Route 5 7 9 3 2 15 16 :=
  (Route.split 5 7 4 5 1 2 1 1 7 8 16 (Route.bc (Route.ab part118)) (Route.bc part523))
private theorem part525 : Route 7 9 9 5 30 0 27 :=
  (Route.bc (Route.split 7 9 4 5 2 3 15 15 11 16 0 (Route.bc (Route.ab part519)) (Route.bc (Route.ab part524))))
private theorem part526 : Route 2 4 8 0 14 1 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 7 7 2 2 1 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part122))))
private theorem part527 : Route 4 4 8 0 2 14 8 :=
  (Route.bc (Route.split 4 8 2 2 0 0 1 1 4 4 14 (Route.bc (Route.ab part526)) (Route.bc (Route.ab part526))))
private theorem part528 : Route 3 4 8 1 13 1 5 :=
  (Route.split 3 4 4 4 0 1 8 5 0 1 5 part102 part66)
private theorem part529 : Route 4 5 8 1 2 13 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 1 1 4 5 13 (Route.bc (Route.ab part526)) (Route.bc (Route.ab part528))))
private theorem part530 : Route 4 8 9 1 4 17 13 :=
  (Route.split 4 8 4 5 0 1 2 2 8 9 13 (Route.bc part527) (Route.bc part529))
private theorem part531 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part104 part84)
private theorem part532 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part531) (Route.bc part531)))
private theorem part533 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 1 1 1 2 7 (Route.bc part427) (Route.bc part531)))
private theorem part534 : Route 2 8 9 1 4 7 7 :=
  (Route.bc (Route.split 2 9 4 4 0 1 2 2 4 3 7 (Route.bc part532) (Route.bc part533)))
private theorem part535 : Route 3 4 4 0 0 4 8 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 0 4 4 4 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part87))))
private theorem part536 : Route 3 4 8 1 1 14 3 :=
  (Route.split 3 4 4 4 0 1 0 1 8 6 3 (Route.bc part535) (Route.bc part116))
private theorem part537 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part6) part7)
private theorem part538 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part537)) (Route.bc (Route.ab part537)))))
private theorem part539 : Route 3 4 5 0 0 5 8 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 4 4 5 (Route.bc (Route.ab part538)) (Route.bc (Route.ab part538))))
private theorem part540 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part69) part28)
private theorem part541 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 2 0 1 4 1 3 (Route.bc (Route.ab part538)) (Route.bc (Route.ab part540))))
private theorem part542 : Route 3 5 8 2 1 13 3 :=
  (Route.split 3 5 4 4 0 2 0 1 8 5 3 (Route.bc part539) (Route.bc part541))
private theorem part543 : Route 3 8 9 3 2 6 12 :=
  (Route.split 3 8 4 5 1 2 1 1 3 3 12 (Route.bc part536) (Route.bc part542))
private theorem part544 : Route 5 8 9 4 1 13 19 :=
  (Route.ab (Route.bc (Route.split 8 9 2 3 1 3 7 6 7 12 1 (Route.bc (Route.ab part534)) (Route.bc (Route.ab part543)))))
private theorem part545 : Route 8 9 9 5 30 0 32 :=
  (Route.bc (Route.split 8 9 4 5 1 4 17 13 13 19 0 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part544))))
private theorem part546 : Route 9 9 15 10 0 59 25 :=
  (Route.split 9 9 7 8 5 5 0 0 27 32 25 (Route.bc (Route.ab part525)) (Route.bc (Route.ab part545)))
private theorem part547 : Route 9 15 17 19 0 47 50 :=
  (Route.split 9 15 8 9 9 10 0 0 22 25 50 (Route.bc (Route.ab part510)) (Route.bc part546))
private theorem part548 : Route 9 15 33 37 0 91 32 :=
  (Route.split 9 15 16 17 18 19 0 0 44 47 32 part512 part547)
private theorem part549 : Route 9 28 33 68 0 60 61 :=
  (Route.bc (Route.split 9 33 13 15 31 37 0 0 29 32 60 (Route.bc part516) (Route.bc part548)))
private theorem part550 : Route 9 28 64 129 0 120 0 :=
  (Route.split 9 28 31 33 61 68 0 0 60 60 0 part514 part549)
private theorem part551 : Route 9 54 64 249 0 0 0 :=
  (Route.bc (Route.split 9 64 26 28 120 129 0 0 0 0 0 (Route.bc part502) (Route.bc part550)))
theorem route_9_54_64 : Route 9 54 64 249 0 0 0 := part551
private theorem part552 : Route 4 9 27 7 118 0 9 :=
  (Route.split 4 9 13 14 4 3 56 62 0 0 9 part345 part395)
private theorem part553 : Route 8 9 27 14 111 0 18 :=
  (Route.ab (Route.bc (Route.split 9 27 4 4 7 7 0 0 9 9 111 (Route.bc (Route.ab part552)) (Route.bc (Route.ab part552)))))
private theorem part554 : Route 9 16 27 30 0 95 33 :=
  (Route.bc (Route.split 9 27 8 8 16 14 0 0 15 18 95 (Route.bc (Route.ab part407)) (Route.bc (Route.ab part553))))
private theorem part555 : Route 9 27 32 62 0 63 63 :=
  (Route.split 9 27 16 16 32 30 0 0 30 33 63 (Route.bc part408) (Route.bc part554))
private theorem part556 : Route 9 13 32 29 0 96 31 :=
  (Route.split 9 13 15 17 13 16 0 0 46 50 31 part329 part503)
private theorem part557 : Route 9 15 32 34 0 91 35 :=
  (Route.split 9 15 15 17 15 19 0 0 44 47 35 part511 part547)
private theorem part558 : Route 9 28 32 63 0 62 66 :=
  (Route.bc (Route.split 9 32 13 15 29 34 0 0 31 35 62 (Route.bc part556) (Route.bc part557)))
private theorem part559 : Route 9 32 55 125 0 129 0 :=
  (Route.split 9 32 27 28 62 63 0 0 63 66 0 (Route.bc part555) (Route.bc part558))
private theorem part560 : Route 2 9 14 2 63 0 6 :=
  (Route.split 2 9 7 7 1 1 31 32 0 0 6 (Route.bc part343) (Route.bc part358))
private theorem part561 : Route 4 9 14 4 61 0 12 :=
  (Route.ab (Route.bc (Route.split 9 14 2 2 2 2 0 0 6 6 61 (Route.bc (Route.ab part560)) (Route.bc (Route.ab part560)))))
private theorem part562 : Route 8 9 14 8 57 0 24 :=
  (Route.ab (Route.bc (Route.split 9 14 4 4 4 4 0 0 12 12 57 (Route.bc (Route.ab part561)) (Route.bc (Route.ab part561)))))
private theorem part563 : Route 9 14 16 16 0 47 49 :=
  (Route.split 9 14 8 8 8 8 0 0 23 24 49 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part562)))
private theorem part564 : Route 3 4 5 0 9 1 6 :=
  (Route.split 3 4 2 3 0 0 4 5 0 1 6 (Route.bc (Route.ab part65)) (Route.bc part177))
private theorem part565 : Route 3 5 5 1 10 0 7 :=
  (Route.split 3 5 2 3 0 1 5 5 0 0 7 (Route.bc (Route.ab part338)) (Route.bc part109))
private theorem part566 : Route 3 5 9 1 19 13 0 :=
  (Route.split 3 5 4 5 0 1 9 10 6 7 0 (Route.bc part564) (Route.bc part565))
private theorem part567 : Route 3 9 9 2 33 0 12 :=
  (Route.split 3 9 4 5 1 1 14 19 0 0 12 (Route.bc part51) (Route.bc part566))
private theorem part568 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part25)
private theorem part569 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94))))
private theorem part570 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part568) (Route.bc part569))
private theorem part571 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part341)))))
private theorem part572 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part341)) (Route.bc (Route.ab part571)))
private theorem part573 : Route 4 4 9 1 1 11 9 :=
  (Route.split 4 4 4 5 0 1 1 0 5 6 9 part478 part572)
private theorem part574 : Route 2 5 5 0 13 0 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 5 8 2 3 0 (Route.bc (Route.ab part397)) (Route.bc part81)))
private theorem part575 : Route 2 5 9 0 23 0 5 :=
  (Route.split 2 5 4 5 0 0 10 13 0 0 5 (Route.bc part31) part574)
private theorem part576 : Route 4 5 9 1 22 1 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 0 1 0 3 5 22 (Route.bc (Route.ab part431)) (Route.bc (Route.ab part575)))))
private theorem part577 : Route 4 9 9 2 33 0 17 :=
  (Route.bc (Route.split 4 9 4 5 1 1 11 22 9 8 0 (Route.bc (Route.ab part573)) (Route.bc part576)))
private theorem part578 : Route 7 9 9 4 31 0 29 :=
  (Route.ab (Route.bc (Route.split 9 9 3 4 2 2 0 0 12 17 31 (Route.bc (Route.ab part567)) (Route.bc (Route.ab part577)))))
private theorem part579 : Route 9 9 14 9 0 56 26 :=
  (Route.split 9 9 7 7 4 5 0 0 29 27 26 (Route.bc (Route.ab part578)) (Route.bc (Route.ab part525)))
private theorem part580 : Route 9 14 17 17 0 49 48 :=
  (Route.split 9 14 8 9 8 9 0 0 23 26 48 (Route.bc (Route.ab part406)) (Route.bc part579))
private theorem part581 : Route 9 14 33 33 0 96 32 :=
  (Route.split 9 14 16 17 16 17 0 0 47 49 32 part563 part580)
private theorem part582 : Route 9 27 33 63 0 66 62 :=
  (Route.bc (Route.split 9 33 13 14 30 33 0 0 30 32 66 (Route.bc part500) (Route.bc part581)))
private theorem part583 : Route 2 4 8 0 18 1 3 :=
  (Route.split 2 4 4 4 0 0 8 10 1 0 3 part41 part341)
private theorem part584 : Route 2 5 8 1 18 0 4 :=
  (Route.split 2 5 4 4 0 1 10 8 0 0 4 (Route.bc part31) (Route.bc part314))
private theorem part585 : Route 2 8 9 1 36 7 0 :=
  (Route.split 2 8 4 5 0 1 18 18 3 4 0 (Route.bc part583) (Route.bc part584))
private theorem part586 : Route 2 9 15 2 67 0 6 :=
  (Route.split 2 9 7 8 1 1 31 36 0 0 6 (Route.bc part343) (Route.bc part585))
private theorem part587 : Route 4 9 15 4 65 0 12 :=
  (Route.ab (Route.bc (Route.split 9 15 2 2 2 2 0 0 6 6 65 (Route.bc (Route.ab part586)) (Route.bc (Route.ab part586)))))
private theorem part588 : Route 8 9 15 8 61 0 24 :=
  (Route.ab (Route.bc (Route.split 9 15 4 4 4 4 0 0 12 12 61 (Route.bc (Route.ab part587)) (Route.bc (Route.ab part587)))))
private theorem part589 : Route 9 15 16 17 0 46 52 :=
  (Route.split 9 15 8 8 8 9 0 0 24 22 52 (Route.bc (Route.ab part588)) (Route.bc (Route.ab part510)))
private theorem part590 : Route 9 15 33 36 0 93 33 :=
  (Route.split 9 15 16 17 17 19 0 0 46 47 33 part589 part547)
private theorem part591 : Route 9 28 33 66 0 63 63 :=
  (Route.bc (Route.split 9 33 13 15 30 36 0 0 30 33 63 (Route.bc part500) (Route.bc part590)))
private theorem part592 : Route 9 33 55 129 0 125 0 :=
  (Route.split 9 33 27 28 63 66 0 0 62 63 0 (Route.bc part582) (Route.bc part591))
private theorem part593 : Route 9 55 65 254 0 0 0 :=
  (Route.split 9 55 32 33 125 129 0 0 0 0 0 (Route.bc part559) (Route.bc part592))
theorem route_9_55_65 : Route 9 55 65 254 0 0 0 := part593

end RectangularH3.SplitRoute26
