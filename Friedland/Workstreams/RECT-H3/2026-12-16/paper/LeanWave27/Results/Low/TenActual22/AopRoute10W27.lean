import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part2 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part1)
private theorem part3 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part4 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part2) (Route.bc part3))
private theorem part5 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part3) (Route.bc part3))
private theorem part6 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part5)))
private theorem part7 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab (Route.bc part5))))
private theorem part8 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 1 0 0 1 0 1 1 (Route.bc (Route.ab part4)) part7)
private theorem part9 : Route 2 2 5 2 1 2 0 :=
  (Route.split 2 2 2 3 1 1 0 1 1 1 0 part6 part8)
private theorem part10 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part3)
private theorem part11 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part10) (Route.bc part10)))
private theorem part12 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part11)) (Route.bc part8))
private theorem part13 : Route 2 3 5 2 4 2 0 :=
  (Route.split 2 3 2 3 1 1 1 3 1 1 0 (Route.bc part8) part12)
private theorem part14 : Route 2 5 5 4 5 0 0 :=
  (Route.split 2 5 2 3 2 2 1 4 0 0 0 (Route.bc part9) (Route.bc part13))
private theorem part15 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part10) (Route.bc part11))
private theorem part16 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part15)) (Route.bc (Route.ab (Route.bc part15))))))
private theorem part17 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part8) part16)
private theorem part18 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part3) part5)
private theorem part19 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part20 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part18)) (Route.bc part19))
private theorem part21 : Route 3 3 3 0 3 3 3 :=
  (Route.split 3 3 1 2 0 0 2 1 0 3 3 (Route.bc (Route.ab (Route.bc part15))) (Route.bc (Route.ab part20)))
private theorem part22 : Route 3 3 5 0 5 5 3 :=
  (Route.split 3 3 2 3 0 0 2 3 2 3 3 (Route.bc (Route.ab part16)) part21)
private theorem part23 : Route 3 5 5 1 8 4 4 :=
  (Route.split 3 5 2 3 1 0 3 5 1 3 4 (Route.bc (Route.ab part17)) (Route.bc part22))
private theorem part24 : Route 5 5 5 5 4 4 4 :=
  (Route.split 5 5 2 3 4 1 0 4 0 4 4 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part23)))
private theorem part25 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part3) part4)
private theorem part26 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part25))))
private theorem part27 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part26) part20)
private theorem part28 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part29 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part28)
private theorem part30 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part3) (Route.bc part29))
private theorem part31 : Route 1 2 3 0 2 1 1 :=
  (Route.split 1 2 1 2 0 0 1 1 0 1 1 (Route.bc part3) part30)
private theorem part32 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part10)) (Route.bc part31))
private theorem part33 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part25)) (Route.bc part19))
private theorem part34 : Route 3 3 3 1 1 3 3 :=
  (Route.split 3 3 1 2 0 1 1 0 1 2 3 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part33)))
private theorem part35 : Route 3 3 5 2 2 4 2 :=
  (Route.split 3 3 2 3 1 1 1 1 1 3 2 (Route.bc (Route.ab part12)) part34)
private theorem part36 : Route 3 5 5 3 6 1 4 :=
  (Route.bc (Route.split 3 5 2 3 1 2 2 4 2 2 1 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part35))))
private theorem part37 : Route 5 5 6 4 5 8 5 :=
  (Route.split 5 5 3 3 1 3 4 1 4 4 5 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part36)))
private theorem part38 : Route 5 5 11 9 9 12 0 :=
  (Route.split 5 5 5 6 5 4 4 5 4 8 0 part24 part37)
private theorem part39 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part5 part31)
private theorem part40 : Route 1 2 5 1 3 1 0 :=
  (Route.split 1 2 2 3 1 0 1 2 0 1 0 part4 part31)
private theorem part41 : Route 2 2 5 1 2 3 1 :=
  (Route.bc (Route.split 2 5 1 1 0 1 1 1 1 0 3 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part40))))
private theorem part42 : Route 2 5 5 2 6 2 2 :=
  (Route.split 2 5 2 3 1 1 2 4 1 1 2 (Route.bc part41) (Route.bc part17))
private theorem part43 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part16))))
private theorem part44 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part12)) part43)
private theorem part45 : Route 3 5 5 2 6 3 4 :=
  (Route.bc (Route.split 3 5 2 3 1 1 3 3 1 3 3 (Route.bc (Route.ab part17)) (Route.bc part44)))
private theorem part46 : Route 5 5 5 4 4 5 6 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 2 2 2 3 2 4 4 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part45)))))
private theorem part47 : Route 2 3 3 0 4 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 1 1 1 1 4 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part32)))))
private theorem part48 : Route 3 3 3 1 2 2 3 :=
  (Route.split 3 3 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part12)))
private theorem part49 : Route 3 3 5 1 4 4 3 :=
  (Route.split 3 3 2 3 0 1 2 2 2 2 3 (Route.bc (Route.ab part47)) part48)
private theorem part50 : Route 3 5 5 2 7 3 4 :=
  (Route.bc (Route.split 3 5 2 3 1 1 3 4 1 3 3 (Route.bc (Route.ab part17)) (Route.bc part49)))
private theorem part51 : Route 3 3 5 2 3 3 2 :=
  (Route.split 3 3 2 3 1 1 1 2 1 2 2 (Route.bc (Route.ab part12)) part48)
private theorem part52 : Route 3 5 5 3 6 2 3 :=
  (Route.bc (Route.split 3 5 2 3 1 2 3 3 1 2 2 (Route.bc (Route.ab part17)) (Route.bc part51)))
private theorem part53 : Route 5 5 6 5 5 7 4 :=
  (Route.split 5 5 3 3 2 3 3 2 4 3 4 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part52)))
private theorem part54 : Route 5 5 11 9 9 13 0 :=
  (Route.split 5 5 5 6 4 5 4 5 6 7 0 (Route.bc part46) part53)
private theorem part55 : Route 5 10 11 18 25 0 0 :=
  (Route.bc (Route.split 5 11 5 5 9 9 12 13 0 0 0 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part54))))
private theorem part56 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part5)) part7)
private theorem part57 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part6 part7)
private theorem part58 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part56 part57)
private theorem part59 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part26) (Route.bc part19))
private theorem part60 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part20 part59)
private theorem part61 : Route 2 5 7 2 10 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 1 4 6 1 2 1 (Route.bc (Route.ab part58)) (Route.bc part60)))
private theorem part62 : Route 3 4 5 2 6 3 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 3 3 1 1 3 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17))))
private theorem part63 : Route 3 5 7 3 9 5 2 :=
  (Route.split 3 5 3 4 1 2 3 6 3 2 2 (Route.bc part44) (Route.bc part62))
private theorem part64 : Route 5 5 7 5 6 7 5 :=
  (Route.bc (Route.split 5 7 2 3 2 3 1 5 3 2 7 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part63))))
private theorem part65 : Route 3 5 6 3 9 3 2 :=
  (Route.split 3 5 2 4 1 2 3 6 1 2 2 (Route.bc (Route.ab part17)) (Route.bc part62))
private theorem part66 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part31)) (Route.bc part8)))
private theorem part67 : Route 3 3 4 1 3 4 2 :=
  (Route.split 3 3 2 2 0 1 2 1 2 2 2 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part66)))
private theorem part68 : Route 3 4 5 2 5 4 2 :=
  (Route.split 3 4 2 3 1 1 1 4 2 2 2 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part67)))
private theorem part69 : Route 4 5 6 4 8 4 3 :=
  (Route.split 4 5 3 3 2 2 4 4 2 2 3 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part68)))
private theorem part70 : Route 5 6 7 7 7 5 5 :=
  (Route.split 5 6 3 4 3 4 3 4 2 3 5 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part69)))
private theorem part71 : Route 5 7 11 12 13 10 0 :=
  (Route.split 5 7 5 6 5 7 6 7 5 5 0 (Route.bc part64) (Route.bc part70))
private theorem part72 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10))))
private theorem part73 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part72))))
private theorem part74 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part56) (Route.bc (Route.ab part73)))
private theorem part75 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 1 0 2 5 1 2 1 (Route.bc (Route.ab part57)) (Route.bc part74))
private theorem part76 : Route 2 5 7 2 11 2 2 :=
  (Route.split 2 5 3 4 1 1 4 7 1 1 2 (Route.bc part17) (Route.bc part75))
private theorem part77 : Route 3 3 5 2 4 4 1 :=
  (Route.split 3 3 2 3 1 1 1 3 2 2 1 (Route.bc (Route.ab part66)) (Route.ab (Route.bc part48)))
private theorem part78 : Route 3 5 7 4 9 3 2 :=
  (Route.split 3 5 3 4 2 2 4 5 1 2 2 (Route.bc part77) (Route.bc part68))
private theorem part79 : Route 5 5 7 6 5 7 4 :=
  (Route.bc (Route.split 5 7 2 3 2 4 2 3 2 2 7 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part78))))
private theorem part80 : Route 3 5 7 4 9 4 1 :=
  (Route.split 3 5 3 4 2 2 3 6 2 2 1 (Route.bc part51) (Route.bc part62))
private theorem part81 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 1 0 1 1 1 2 1 (Route.bc part8) (Route.bc part56))
private theorem part82 : Route 2 3 7 1 5 5 1 :=
  (Route.split 2 3 3 4 0 1 3 2 2 3 1 part16 part81)
private theorem part83 : Route 3 3 7 2 4 5 2 :=
  (Route.split 3 3 2 5 1 1 1 3 1 4 2 (Route.bc (Route.ab part12)) part44)
private theorem part84 : Route 3 5 7 3 10 3 3 :=
  (Route.bc (Route.split 3 7 2 3 1 2 5 5 1 2 3 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part83))))
private theorem part85 : Route 5 6 7 7 7 6 4 :=
  (Route.bc (Route.split 5 7 3 3 4 3 4 3 1 3 6 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part84))))
private theorem part86 : Route 5 7 11 13 12 8 0 :=
  (Route.split 5 7 5 6 6 7 5 7 4 4 0 (Route.bc part79) (Route.bc part85))
private theorem part87 : Route 7 10 11 25 18 0 0 :=
  (Route.bc (Route.split 7 11 5 5 12 13 10 8 0 0 0 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part86))))
private theorem part88 : Route 10 11 12 43 0 0 0 :=
  (Route.split 10 11 5 7 18 25 0 0 0 0 0 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part87)))
theorem route_10_11_12 : Route 10 11 12 43 0 0 0 := part88
private theorem part89 : Route 3 5 10 5 15 5 0 :=
  (Route.split 3 5 4 6 2 3 6 9 2 3 0 (Route.bc part62) part65)
private theorem part90 : Route 3 3 5 0 4 6 3 :=
  (Route.split 3 3 2 3 0 0 2 2 2 4 3 (Route.bc (Route.ab part16)) (Route.bc part43))
private theorem part91 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part10)) (Route.bc part25))
private theorem part92 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part72) part91)
private theorem part93 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part10)) (Route.bc part72))
private theorem part94 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part18) (Route.bc part93))
private theorem part95 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part94)))))
private theorem part96 : Route 3 3 5 2 2 7 0 :=
  (Route.bc (Route.split 3 5 1 2 1 1 0 2 0 0 7 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part95))))
private theorem part97 : Route 3 5 6 2 13 3 2 :=
  (Route.split 3 5 3 3 0 2 6 7 3 0 2 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part96)))
private theorem part98 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part18) (Route.bc part15))
private theorem part99 : Route 3 3 5 2 4 5 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 2 3 2 0 0 4 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part13)))))
private theorem part100 : Route 3 3 5 1 4 5 2 :=
  (Route.split 3 3 2 3 0 1 2 2 2 3 2 (Route.bc (Route.ab part16)) (Route.bc part48))
private theorem part101 : Route 3 5 6 3 9 2 3 :=
  (Route.split 3 5 3 3 2 1 5 4 0 2 3 (Route.bc (Route.ab part99)) (Route.bc part100))
private theorem part102 : Route 3 6 10 5 22 5 0 :=
  (Route.split 3 6 5 5 2 3 13 9 2 3 0 (Route.bc part97) (Route.bc part101))
private theorem part103 : Route 3 10 11 10 37 0 0 :=
  (Route.split 3 10 5 6 5 5 15 22 0 0 0 (Route.bc part89) (Route.bc part102))
private theorem part104 : Route 6 10 11 20 27 0 0 :=
  (Route.ab (Route.bc (Route.split 10 11 3 3 10 10 0 0 0 0 27 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103)))))
private theorem part105 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part7 part8)
private theorem part106 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part93)) (Route.bc (Route.ab (Route.bc part93))))))
private theorem part107 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part56)) part106)
private theorem part108 : Route 2 5 5 1 10 2 2 :=
  (Route.split 2 5 2 3 1 0 2 8 1 1 2 (Route.bc part105) (Route.bc part107))
private theorem part109 : Route 2 5 6 2 11 2 1 :=
  (Route.split 2 5 3 3 1 1 3 8 2 0 1 (Route.bc part27) (Route.bc part95))
private theorem part110 : Route 2 5 11 3 21 4 0 :=
  (Route.split 2 5 5 6 1 2 10 11 2 2 0 part108 part109)
private theorem part111 : Route 4 5 11 6 18 8 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 3 3 4 4 0 0 18 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part110)))))
private theorem part112 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part30)) (Route.bc part7))
private theorem part113 : Route 2 3 5 1 6 2 1 :=
  (Route.split 2 3 2 3 0 1 3 3 1 1 1 (Route.bc (Route.ab part112)) part12)
private theorem part114 : Route 2 5 5 2 9 1 2 :=
  (Route.bc (Route.split 2 5 2 3 1 1 3 6 1 1 1 (Route.bc (Route.ab part41)) (Route.bc part113)))
private theorem part115 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part28)))
private theorem part116 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part3) (Route.bc (Route.ab part115)))
private theorem part117 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part3) part116)
private theorem part118 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 1 1 0 4 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part72))))
private theorem part119 : Route 2 3 5 1 7 3 0 :=
  (Route.split 2 3 2 3 0 1 4 3 1 2 0 (Route.bc (Route.ab part118)) (Route.bc part33))
private theorem part120 : Route 2 5 6 2 11 1 2 :=
  (Route.split 2 5 3 3 1 1 4 7 1 0 2 (Route.bc part17) (Route.bc part119))
private theorem part121 : Route 2 5 11 4 20 2 0 :=
  (Route.split 2 5 5 6 2 2 9 11 1 1 0 part114 part120)
private theorem part122 : Route 4 5 11 7 17 6 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 3 4 4 2 0 0 17 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part121)))))
private theorem part123 : Route 5 8 11 13 14 11 0 :=
  (Route.bc (Route.split 5 11 4 4 6 7 8 6 0 0 11 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part122))))
private theorem part124 : Route 4 5 5 3 8 3 4 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 2 2 1 2 2 8 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part114)))))
private theorem part125 : Route 4 5 11 7 16 7 0 :=
  (Route.split 4 5 5 6 3 4 8 8 3 4 0 part124 part69)
private theorem part126 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part6 part56)
private theorem part127 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part7 part56)
private theorem part128 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 3 1 2 1 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part127))))
private theorem part129 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18))))
private theorem part130 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part129) (Route.bc part19))
private theorem part131 : Route 3 3 4 2 1 3 2 :=
  (Route.split 3 3 2 2 1 1 0 1 2 1 2 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part12)))
private theorem part132 : Route 3 4 5 2 5 5 1 :=
  (Route.split 3 4 2 3 0 2 2 3 3 2 1 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part131)))
private theorem part133 : Route 4 5 5 3 6 4 4 :=
  (Route.split 4 5 2 3 1 2 1 5 3 1 4 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part132)))
private theorem part134 : Route 4 5 6 4 10 2 3 :=
  (Route.split 4 5 3 3 2 2 5 5 1 1 3 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part132)))
private theorem part135 : Route 4 5 11 7 16 6 0 :=
  (Route.split 4 5 5 6 3 4 6 10 4 2 0 part133 part134)
private theorem part136 : Route 5 8 11 14 13 9 0 :=
  (Route.bc (Route.split 5 11 4 4 7 7 7 6 0 0 9 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part135))))
private theorem part137 : Route 8 10 11 27 20 0 0 :=
  (Route.bc (Route.split 8 11 5 5 13 14 11 9 0 0 0 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part136))))
private theorem part138 : Route 10 11 14 47 0 0 0 :=
  (Route.split 10 11 6 8 20 27 0 0 0 0 0 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part137)))
theorem route_10_11_14 : Route 10 11 14 47 0 0 0 := part138
private theorem part139 : Route 2 2 5 0 4 4 1 :=
  (Route.split 2 2 2 3 0 0 1 3 2 2 1 (Route.bc part7) (Route.ab part112))
private theorem part140 : Route 2 4 5 1 5 3 2 :=
  (Route.bc (Route.split 2 5 2 2 0 1 4 1 1 1 3 (Route.bc part139) (Route.bc part126)))
private theorem part141 : Route 2 5 7 2 9 3 2 :=
  (Route.split 2 5 3 4 1 1 4 5 1 2 2 (Route.bc part17) (Route.bc part140))
private theorem part142 : Route 3 3 5 1 3 6 2 :=
  (Route.split 3 3 2 3 0 1 1 2 3 3 2 (Route.bc (Route.ab part20)) (Route.bc part48))
private theorem part143 : Route 3 5 7 3 8 3 4 :=
  (Route.split 3 5 3 4 1 2 3 5 2 1 4 (Route.bc part142) (Route.bc part132))
private theorem part144 : Route 5 5 7 5 6 6 6 :=
  (Route.bc (Route.split 5 7 2 3 2 3 3 3 2 4 6 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part143))))
private theorem part145 : Route 5 6 7 6 6 5 8 :=
  (Route.bc (Route.split 5 7 3 3 3 3 3 3 4 4 5 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part143))))
private theorem part146 : Route 5 7 11 11 12 14 0 :=
  (Route.split 5 7 5 6 5 6 6 6 6 8 0 (Route.bc part144) (Route.bc part145))
private theorem part147 : Route 2 3 5 1 3 4 1 :=
  (Route.split 2 3 2 3 0 1 1 2 2 2 1 (Route.bc part56) (Route.bc part66))
private theorem part148 : Route 3 5 5 2 10 2 3 :=
  (Route.bc (Route.split 3 5 2 3 1 1 4 6 1 2 2 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part142))))
private theorem part149 : Route 3 5 11 5 19 5 0 :=
  (Route.split 3 5 5 6 2 3 10 9 2 3 0 part148 part65)
private theorem part150 : Route 5 7 11 12 11 12 0 :=
  (Route.bc (Route.split 5 11 3 4 5 7 5 6 0 0 12 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part122))))
private theorem part151 : Route 7 10 11 23 26 0 0 :=
  (Route.bc (Route.split 7 11 5 5 11 12 14 12 0 0 0 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part150))))
private theorem part152 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part7 part7)
private theorem part153 : Route 2 4 5 1 5 4 1 :=
  (Route.split 2 4 2 3 0 1 2 3 2 2 1 (Route.bc part152) (Route.bc part59))
private theorem part154 : Route 3 4 5 2 4 5 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 2 1 1 5 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part113))))
private theorem part155 : Route 4 5 5 3 9 3 3 :=
  (Route.split 4 5 2 3 1 2 4 5 1 2 3 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part154)))
private theorem part156 : Route 2 4 6 1 6 5 1 :=
  (Route.split 2 4 3 3 0 1 3 3 3 2 1 (Route.bc part130) (Route.bc part59))
private theorem part157 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part11) (Route.bc part11))
private theorem part158 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part59))))
private theorem part159 : Route 3 4 6 2 5 6 2 :=
  (Route.split 3 4 3 3 1 1 1 4 4 2 2 (Route.bc part158) (Route.bc (Route.ab part67)))
private theorem part160 : Route 4 5 6 3 11 4 3 :=
  (Route.bc (Route.split 4 6 2 3 1 2 5 6 1 2 4 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part159))))
private theorem part161 : Route 4 5 11 6 20 7 0 :=
  (Route.split 4 5 5 6 3 3 9 11 3 4 0 part155 part160)
private theorem part162 : Route 4 10 11 13 36 0 0 :=
  (Route.bc (Route.split 4 11 5 5 7 6 16 20 0 0 0 (Route.bc part135) (Route.bc part161)))
private theorem part163 : Route 8 10 11 26 23 0 0 :=
  (Route.ab (Route.bc (Route.split 10 11 4 4 13 13 0 0 0 0 23 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part162)))))
private theorem part164 : Route 10 11 15 49 0 0 0 :=
  (Route.split 10 11 7 8 23 26 0 0 0 0 0 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part163)))
theorem route_10_11_15 : Route 10 11 15 49 0 0 0 := part164
private theorem part165 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 1 0 0 2 1 1 2 (Route.bc part26) (Route.bc part112))
private theorem part166 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part7) (Route.ab (Route.bc part7)))
private theorem part167 : Route 2 4 4 1 4 2 2 :=
  (Route.split 2 4 2 2 1 0 1 3 1 1 2 (Route.bc part57) (Route.bc part166))
private theorem part168 : Route 2 4 7 2 6 4 1 :=
  (Route.split 2 4 3 4 1 1 2 4 2 2 1 (Route.bc part165) part167)
private theorem part169 : Route 2 7 7 3 11 2 3 :=
  (Route.split 2 7 3 4 1 2 5 6 1 1 3 (Route.bc part82) (Route.bc part168))
private theorem part170 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 0 1 0 1 3 2 1 part129 part57)
private theorem part171 : Route 2 5 7 2 6 4 2 :=
  (Route.bc (Route.split 2 7 2 3 1 1 1 5 1 1 4 (Route.bc part170) (Route.bc part82)))
private theorem part172 : Route 2 7 8 3 11 3 3 :=
  (Route.split 2 7 3 5 1 2 5 6 1 2 3 (Route.bc part82) (Route.bc part171))
private theorem part173 : Route 2 7 15 6 22 5 0 :=
  (Route.split 2 7 7 8 3 3 11 11 2 3 0 part169 part172)
private theorem part174 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part28) part28)
private theorem part175 : Route 1 2 2 0 2 1 1 :=
  (Route.split 1 2 1 1 0 0 1 1 1 0 1 (Route.bc part174) (Route.bc part3))
private theorem part176 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 0 1 0 0 1 0 0 part28 part1)
private theorem part177 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 1 (Route.bc part115) (Route.bc part176))
private theorem part178 : Route 2 2 2 1 1 1 2 :=
  (Route.bc (Route.split 2 2 1 1 0 1 1 0 1 1 1 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part177))))
private theorem part179 : Route 2 2 4 1 2 3 1 :=
  (Route.split 2 2 2 2 0 1 1 1 1 2 1 part7 (Route.bc part178))
private theorem part180 : Route 2 2 7 1 3 5 1 :=
  (Route.split 2 2 3 4 0 1 1 2 2 3 1 part56 part179)
private theorem part181 : Route 2 4 7 2 6 4 2 :=
  (Route.bc (Route.split 2 7 2 2 1 1 3 3 1 1 4 (Route.bc part180) (Route.bc part180)))
private theorem part182 : Route 2 7 7 3 11 3 3 :=
  (Route.split 2 7 3 4 1 2 5 6 1 2 3 (Route.bc part82) (Route.bc part181))
private theorem part183 : Route 2 7 15 6 22 6 0 :=
  (Route.split 2 7 7 8 3 3 11 11 3 3 0 part182 part172)
private theorem part184 : Route 4 7 15 12 16 11 0 :=
  (Route.ab (Route.bc (Route.split 7 15 2 2 6 6 5 6 0 0 16 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part183)))))
private theorem part185 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part18)) (Route.bc part26))
private theorem part186 : Route 2 3 7 2 3 3 1 :=
  (Route.split 2 3 3 4 1 1 0 3 2 1 1 part185 part59)
private theorem part187 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part56) (Route.bc part56))
private theorem part188 : Route 2 3 7 0 5 6 2 :=
  (Route.split 2 3 3 4 0 0 3 2 2 4 2 part16 part187)
private theorem part189 : Route 3 4 7 2 9 3 3 :=
  (Route.bc (Route.split 3 7 2 2 2 0 3 6 1 2 3 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part188))))
private theorem part190 : Route 3 4 4 1 5 2 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 2 3 3 1 2 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part81))))
private theorem part191 : Route 4 4 4 2 3 4 4 :=
  (Route.ab (Route.bc (Route.split 4 4 2 2 1 1 2 2 2 2 3 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part167)))))
private theorem part192 : Route 4 4 7 3 5 8 3 :=
  (Route.split 4 4 3 4 1 2 2 3 4 4 3 (Route.bc (Route.ab part190)) part191)
private theorem part193 : Route 4 7 7 5 8 6 6 :=
  (Route.split 4 7 3 4 2 3 3 5 3 3 6 (Route.bc (Route.ab part189)) (Route.bc part192))
private theorem part194 : Route 4 7 8 6 10 6 5 :=
  (Route.split 4 7 4 4 3 3 5 5 3 3 5 (Route.bc part192) (Route.bc part192))
private theorem part195 : Route 4 7 15 11 18 12 0 :=
  (Route.split 4 7 7 8 5 6 8 10 6 6 0 part193 part194)
private theorem part196 : Route 4 14 15 23 34 0 0 :=
  (Route.bc (Route.split 4 15 7 7 12 11 16 18 0 0 0 (Route.bc part184) (Route.bc part195)))
private theorem part197 : Route 2 3 6 1 6 3 1 :=
  (Route.split 2 3 3 3 0 1 3 3 2 1 1 part16 part12)
private theorem part198 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 1 0 3 3 0 1 2 part33 part20)
private theorem part199 : Route 3 4 6 2 4 5 3 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 3 2 1 5 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part197))))
private theorem part200 : Route 3 6 6 3 7 4 4 :=
  (Route.split 3 6 2 4 1 2 3 4 1 3 4 (Route.bc (Route.ab part197)) (Route.bc part199))
private theorem part201 : Route 3 6 8 4 8 6 3 :=
  (Route.split 3 6 4 4 2 2 4 4 3 3 3 (Route.bc part199) (Route.bc part199))
private theorem part202 : Route 3 6 14 7 15 10 0 :=
  (Route.split 3 6 6 8 3 4 7 8 4 6 0 part200 part201)
private theorem part203 : Route 2 3 7 1 8 3 1 :=
  (Route.split 2 3 3 4 1 0 3 5 1 2 1 part12 part74)
private theorem part204 : Route 3 4 7 2 6 7 2 :=
  (Route.bc (Route.split 3 7 2 2 1 1 3 3 1 1 7 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part203))))
private theorem part205 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part33)) part43)
private theorem part206 : Route 3 4 5 2 3 4 3 :=
  (Route.split 3 4 2 3 0 2 2 1 2 2 3 (Route.bc (Route.ab part74)) (Route.bc part131))
private theorem part207 : Route 3 5 7 3 5 6 3 :=
  (Route.split 3 5 3 4 1 2 2 3 3 3 3 (Route.bc part205) (Route.bc part206))
private theorem part208 : Route 3 7 9 5 11 5 4 :=
  (Route.split 3 7 4 5 2 3 6 5 2 3 4 (Route.bc part204) (Route.bc part207))
private theorem part209 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part20)))
private theorem part210 : Route 2 2 3 2 0 1 0 :=
  (Route.bc (Route.split 2 3 1 1 1 1 0 0 0 0 1 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25))))
private theorem part211 : Route 2 3 4 2 3 0 1 :=
  (Route.split 2 3 2 2 0 2 3 0 0 0 1 (Route.bc part19) (Route.bc part210))
private theorem part212 : Route 3 4 4 2 2 3 3 :=
  (Route.split 3 4 2 2 2 0 0 2 1 2 3 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part74)))
private theorem part213 : Route 3 4 7 2 5 6 3 :=
  (Route.split 3 4 3 4 0 2 3 2 3 3 3 (Route.bc part209) part212)
private theorem part214 : Route 3 7 9 5 14 5 3 :=
  (Route.split 3 7 4 5 2 3 5 9 3 2 3 (Route.bc part213) (Route.bc part63))
private theorem part215 : Route 3 9 14 10 25 7 0 :=
  (Route.split 3 9 7 7 5 5 11 14 4 3 0 (Route.bc part208) (Route.bc part214))
private theorem part216 : Route 3 14 15 17 40 0 0 :=
  (Route.split 3 14 6 9 7 10 15 25 0 0 0 (Route.bc part202) (Route.bc part215))
private theorem part217 : Route 6 14 15 34 23 0 0 :=
  (Route.ab (Route.bc (Route.split 14 15 3 3 17 17 0 0 0 0 23 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part216)))))
private theorem part218 : Route 10 14 15 57 0 0 0 :=
  (Route.ab (Route.bc (Route.split 14 15 4 6 23 34 0 0 0 0 0 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part217)))))
theorem route_10_14_15 : Route 10 14 15 57 0 0 0 := part218
private theorem part219 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part112) (Route.bc part19))
private theorem part220 : Route 2 3 7 1 8 1 2 :=
  (Route.split 2 3 3 4 1 0 3 5 0 1 2 part33 part219)
private theorem part221 : Route 3 4 7 2 4 7 3 :=
  (Route.bc (Route.split 3 7 2 2 1 1 1 3 2 1 7 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part203))))
private theorem part222 : Route 3 7 8 4 10 5 5 :=
  (Route.split 3 7 4 4 2 2 4 6 3 2 5 (Route.bc part221) (Route.bc part204))
private theorem part223 : Route 5 7 8 7 7 8 8 :=
  (Route.ab (Route.bc (Route.split 7 8 2 3 3 4 3 5 3 5 7 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part222)))))
private theorem part224 : Route 3 4 5 1 7 6 1 :=
  (Route.split 3 4 2 3 0 1 4 3 2 4 1 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part158)))
private theorem part225 : Route 3 5 8 3 12 2 4 :=
  (Route.split 3 5 4 4 1 2 7 5 1 1 4 (Route.bc part224) (Route.bc part132))
private theorem part226 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))
private theorem part227 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part226 part56)
private theorem part228 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 1 1 2 3 (Route.bc part126) (Route.bc part227)))
private theorem part229 : Route 2 5 8 2 9 4 2 :=
  (Route.split 2 5 4 4 1 1 7 2 1 3 2 (Route.bc part75) (Route.bc part228))
private theorem part230 : Route 3 3 4 0 4 4 3 :=
  (Route.split 3 3 2 2 0 0 2 2 2 2 3 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))
private theorem part231 : Route 3 4 5 1 5 5 3 :=
  (Route.split 3 4 2 3 1 0 1 4 2 3 3 (Route.bc (Route.ab part59)) (Route.bc part230))
private theorem part232 : Route 3 5 8 3 8 6 3 :=
  (Route.split 3 5 4 4 1 2 5 3 3 3 3 (Route.bc part231) (Route.bc part206))
private theorem part233 : Route 5 5 8 5 6 10 5 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 2 3 4 6 2 3 6 (Route.bc (Route.ab part229)) (Route.bc (Route.ab part232)))))
private theorem part234 : Route 5 8 8 8 8 7 9 :=
  (Route.bc (Route.split 5 8 3 5 3 5 2 6 4 5 7 (Route.bc (Route.ab part225)) (Route.bc part233)))
private theorem part235 : Route 5 8 15 15 15 17 0 :=
  (Route.split 5 8 7 8 7 8 7 8 8 9 0 (Route.bc part223) (Route.bc part234))
private theorem part236 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part174)
private theorem part237 : Route 1 2 3 0 3 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 2 1 0 1 (Route.bc part236) (Route.bc (Route.ab part10))))
private theorem part238 : Route 2 2 3 0 1 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 1 1 1 3 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part237))))
private theorem part239 : Route 2 3 4 0 3 3 3 :=
  (Route.split 2 3 2 2 0 0 1 2 2 1 3 (Route.bc part238) (Route.bc part112))
private theorem part240 : Route 2 4 7 1 7 5 2 :=
  (Route.split 2 4 3 4 0 1 3 4 3 2 2 (Route.bc part239) part167)
private theorem part241 : Route 2 7 9 3 13 4 3 :=
  (Route.split 2 7 4 5 1 2 7 6 2 2 3 (Route.bc part240) (Route.bc part171))
private theorem part242 : Route 5 7 9 8 8 9 7 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 3 5 4 5 3 4 8 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part208)))))
private theorem part243 : Route 4 4 5 2 6 6 2 :=
  (Route.bc (Route.split 4 5 2 2 1 1 3 3 1 1 6 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part75))))
private theorem part244 : Route 4 5 5 3 6 3 5 :=
  (Route.split 4 5 2 3 1 2 3 3 1 2 5 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part62)))
private theorem part245 : Route 4 5 9 5 12 5 3 :=
  (Route.split 4 5 4 5 2 3 6 6 2 3 3 (Route.bc part243) part244)
private theorem part246 : Route 2 4 4 0 4 2 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 2 2 2 2 2 (Route.bc part152) (Route.bc part152)))
private theorem part247 : Route 4 4 5 2 5 7 2 :=
  (Route.split 4 4 2 3 0 2 2 3 4 3 2 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part212)))
private theorem part248 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part226 part7)
private theorem part249 : Route 2 4 5 1 3 4 2 :=
  (Route.split 2 4 2 3 0 1 1 2 2 2 2 (Route.bc part248) (Route.bc part165))
private theorem part250 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part73)) (Route.bc part8))
private theorem part251 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20)))
private theorem part252 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part250)) (Route.bc part251))
private theorem part253 : Route 4 5 5 2 8 2 7 :=
  (Route.bc (Route.split 4 5 2 3 1 1 4 4 2 5 2 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part252))))
private theorem part254 : Route 4 5 9 4 13 4 5 :=
  (Route.split 4 5 4 5 2 2 5 8 2 2 5 (Route.bc part247) part253)
private theorem part255 : Route 5 8 9 9 9 8 8 :=
  (Route.bc (Route.split 5 9 4 4 5 4 5 4 3 5 8 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part254))))
private theorem part256 : Route 5 9 15 17 17 15 0 :=
  (Route.split 5 9 7 8 8 9 8 9 7 8 0 (Route.bc part242) (Route.bc part255))
private theorem part257 : Route 5 15 17 32 32 0 0 :=
  (Route.split 5 15 8 9 15 17 15 17 0 0 0 (Route.bc part235) (Route.bc part256))
private theorem part258 : Route 10 15 17 64 0 0 0 :=
  (Route.ab (Route.bc (Route.split 15 17 5 5 32 32 0 0 0 0 0 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part257)))))
theorem route_10_15_17 : Route 10 15 17 64 0 0 0 := part258
private theorem part259 : Route 4 5 8 4 14 4 3 :=
  (Route.split 4 5 4 4 2 2 7 7 2 2 3 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part247)))
private theorem part260 : Route 2 2 8 1 2 5 1 :=
  (Route.split 2 2 4 4 1 0 1 1 2 3 1 part57 part248)
private theorem part261 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part129) (Route.bc part26))
private theorem part262 : Route 2 3 8 2 3 4 1 :=
  (Route.split 2 3 4 4 1 1 3 0 1 3 1 part59 part261)
private theorem part263 : Route 2 5 8 3 5 3 2 :=
  (Route.bc (Route.split 2 8 2 3 1 2 2 3 1 1 3 (Route.bc part260) (Route.bc part262)))
private theorem part264 : Route 3 5 8 2 6 10 3 :=
  (Route.split 3 5 4 4 1 1 3 3 5 5 3 (Route.bc part252) (Route.bc part252))
private theorem part265 : Route 5 5 8 5 3 13 5 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 3 2 3 10 2 3 3 (Route.bc (Route.ab part263)) (Route.bc (Route.ab part264)))))
private theorem part266 : Route 5 8 9 9 7 8 9 :=
  (Route.split 5 8 4 5 4 5 4 3 3 5 9 (Route.bc (Route.ab part259)) (Route.bc part265))
private theorem part267 : Route 5 9 15 17 15 16 0 :=
  (Route.split 5 9 7 8 8 9 8 7 7 9 0 (Route.bc part242) (Route.bc part266))
private theorem part268 : Route 4 5 7 4 12 3 3 :=
  (Route.split 4 5 3 4 2 2 5 7 1 2 3 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part247)))
private theorem part269 : Route 3 5 7 2 6 8 3 :=
  (Route.split 3 5 3 4 1 1 3 3 3 5 3 (Route.bc part44) (Route.bc part252))
private theorem part270 : Route 5 5 7 4 4 12 5 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 2 2 4 8 2 3 4 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part269)))))
private theorem part271 : Route 5 7 9 8 7 8 8 :=
  (Route.split 5 7 4 5 4 4 3 4 3 5 8 (Route.bc (Route.ab part268)) (Route.bc part270))
private theorem part272 : Route 2 4 5 0 6 2 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 3 3 2 2 2 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part127))))
private theorem part273 : Route 4 5 5 1 7 5 7 :=
  (Route.bc (Route.split 4 5 2 3 0 1 2 5 4 3 5 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part231))))
private theorem part274 : Route 4 5 9 3 13 7 5 :=
  (Route.split 4 5 4 5 2 1 6 7 2 5 5 (Route.bc part243) part273)
private theorem part275 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part127) (Route.bc part105)))
private theorem part276 : Route 4 5 5 3 6 2 6 :=
  (Route.bc (Route.split 4 5 2 3 1 2 2 4 3 3 2 (Route.bc (Route.ab part275)) (Route.bc (Route.ab part206))))
private theorem part277 : Route 4 5 9 5 11 4 4 :=
  (Route.split 4 5 4 5 2 3 5 6 2 2 4 (Route.bc part247) part276)
private theorem part278 : Route 5 8 9 8 11 8 9 :=
  (Route.bc (Route.split 5 9 4 4 3 5 7 4 5 4 8 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part277))))
private theorem part279 : Route 5 9 15 16 18 17 0 :=
  (Route.split 5 9 7 8 8 8 7 11 8 9 0 (Route.bc part271) (Route.bc part278))
private theorem part280 : Route 5 15 18 33 33 0 0 :=
  (Route.split 5 15 9 9 17 16 15 18 0 0 0 (Route.bc part267) (Route.bc part279))
private theorem part281 : Route 10 15 18 66 0 0 0 :=
  (Route.ab (Route.bc (Route.split 15 18 5 5 33 33 0 0 0 0 0 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part280)))))
theorem route_10_15_18 : Route 10 15 18 66 0 0 0 := part281
private theorem part282 : Route 5 7 10 8 8 10 8 :=
  (Route.split 5 7 5 5 4 4 4 4 5 5 8 (Route.bc part270) (Route.bc part270))
private theorem part283 : Route 5 7 19 16 15 18 0 :=
  (Route.split 5 7 9 10 8 8 7 8 8 10 0 part271 part282)
private theorem part284 : Route 2 4 5 1 5 2 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 2 1 2 2 (Route.bc (Route.ab part41)) (Route.bc part127)))
private theorem part285 : Route 3 4 5 1 5 4 4 :=
  (Route.split 3 4 2 3 0 1 2 3 2 2 4 (Route.bc (Route.ab part74)) (Route.bc part67))
private theorem part286 : Route 4 5 5 2 6 4 7 :=
  (Route.bc (Route.split 4 5 2 3 1 1 2 4 3 4 4 (Route.bc (Route.ab part284)) (Route.bc (Route.ab part285))))
private theorem part287 : Route 4 5 10 5 12 6 4 :=
  (Route.split 4 5 5 5 2 3 6 6 4 2 4 part286 part276)
private theorem part288 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part56) part16)
private theorem part289 : Route 2 5 6 1 8 3 3 :=
  (Route.split 2 5 3 3 1 0 4 4 1 2 3 (Route.bc part17) (Route.bc part288))
private theorem part290 : Route 2 5 10 2 15 4 2 :=
  (Route.split 2 5 4 6 1 1 7 8 1 3 2 (Route.bc part75) part289)
private theorem part291 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part56 part56)
private theorem part292 : Route 2 5 6 1 10 1 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 4 6 2 2 1 (Route.bc (Route.ab part291)) (Route.bc part198)))
private theorem part293 : Route 2 5 10 2 15 2 3 :=
  (Route.split 2 5 4 6 1 1 5 10 1 1 3 (Route.bc part153) part292)
private theorem part294 : Route 4 5 10 4 13 6 5 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 2 2 4 2 2 3 13 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part293)))))
private theorem part295 : Route 5 8 10 9 12 8 9 :=
  (Route.bc (Route.split 5 10 4 4 5 4 6 6 4 5 8 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part294))))
private theorem part296 : Route 5 8 19 18 19 16 0 :=
  (Route.split 5 8 9 10 9 9 7 12 8 8 0 part266 part295)
private theorem part297 : Route 5 15 19 34 34 0 0 :=
  (Route.bc (Route.split 5 19 7 8 16 18 15 19 0 0 0 (Route.bc part283) (Route.bc part296)))
private theorem part298 : Route 10 15 19 68 0 0 0 :=
  (Route.ab (Route.bc (Route.split 15 19 5 5 34 34 0 0 0 0 0 (Route.bc (Route.ab part297)) (Route.bc (Route.ab part297)))))
theorem route_10_15_19 : Route 10 15 19 68 0 0 0 := part298
private theorem part299 : Route 2 5 7 1 6 5 3 :=
  (Route.split 2 5 3 4 0 1 4 2 2 3 3 (Route.bc part288) (Route.bc part228))
private theorem part300 : Route 2 7 10 3 12 5 3 :=
  (Route.split 2 7 5 5 2 1 6 6 2 3 3 (Route.bc part171) (Route.bc part299))
private theorem part301 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part19) (Route.bc part19))
private theorem part302 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part20 part301)
private theorem part303 : Route 3 4 7 1 4 8 4 :=
  (Route.bc (Route.split 3 7 2 2 1 0 3 1 1 3 8 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part302))))
private theorem part304 : Route 3 6 7 2 7 7 5 :=
  (Route.bc (Route.split 3 7 2 4 1 1 3 4 1 4 7 (Route.bc (Route.ab part203)) (Route.bc part303)))
private theorem part305 : Route 3 7 10 4 11 8 5 :=
  (Route.split 3 7 4 6 2 2 4 7 3 5 5 (Route.bc part221) (Route.bc part304))
private theorem part306 : Route 5 7 10 7 8 13 8 :=
  (Route.ab (Route.bc (Route.split 7 10 2 3 3 4 5 8 3 5 8 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part305)))))
private theorem part307 : Route 5 7 19 15 16 22 0 :=
  (Route.split 5 7 9 10 8 7 8 8 9 13 0 part242 part306)
private theorem part308 : Route 7 10 19 31 40 0 0 :=
  (Route.bc (Route.split 7 19 5 5 15 16 22 18 0 0 0 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part283))))
private theorem part309 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part73)) part16)
private theorem part310 : Route 2 5 5 1 10 1 3 :=
  (Route.bc (Route.split 2 5 2 3 1 0 3 7 1 2 1 (Route.bc (Route.ab part126)) (Route.bc part309)))
private theorem part311 : Route 4 5 5 2 9 3 5 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 2 1 2 3 9 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part310)))))
private theorem part312 : Route 4 5 9 4 16 5 3 :=
  (Route.split 4 5 4 5 2 2 7 9 2 3 3 (Route.bc (Route.ab part247)) part311)
private theorem part313 : Route 2 5 5 1 5 3 3 :=
  (Route.split 2 5 2 3 1 0 1 4 1 2 3 (Route.bc part126) (Route.bc part288))
private theorem part314 : Route 2 5 9 2 7 6 2 :=
  (Route.split 2 5 4 5 1 1 2 5 3 3 2 (Route.bc part228) part313)
private theorem part315 : Route 3 5 6 2 4 6 4 :=
  (Route.split 3 5 3 3 1 1 2 2 3 3 4 (Route.bc part205) (Route.bc part205))
private theorem part316 : Route 3 5 9 3 6 9 3 :=
  (Route.split 3 5 3 6 1 2 2 4 3 6 3 (Route.bc part205) part315)
private theorem part317 : Route 5 5 9 5 4 15 5 :=
  (Route.ab (Route.bc (Route.split 5 9 2 3 2 3 6 9 2 3 4 (Route.bc (Route.ab part314)) (Route.bc (Route.ab part316)))))
private theorem part318 : Route 5 9 9 9 9 8 11 :=
  (Route.split 5 9 4 5 4 5 5 4 3 5 11 (Route.bc (Route.ab part312)) (Route.bc part317))
private theorem part319 : Route 2 4 6 2 4 2 2 :=
  (Route.split 2 4 3 3 1 1 2 2 1 1 2 (Route.bc part81) (Route.bc part81))
private theorem part320 : Route 4 5 6 4 7 2 5 :=
  (Route.bc (Route.split 4 6 2 3 2 2 2 5 2 3 2 (Route.bc (Route.ab part319)) (Route.bc (Route.ab part199))))
private theorem part321 : Route 5 5 6 3 4 8 8 :=
  (Route.split 5 5 2 4 1 2 1 3 3 5 8 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part311)))
private theorem part322 : Route 5 6 9 7 6 13 4 :=
  (Route.split 5 6 4 5 4 3 2 4 5 8 4 (Route.bc (Route.ab part320)) (Route.bc part321))
private theorem part323 : Route 5 9 10 11 11 7 9 :=
  (Route.split 5 9 4 6 4 7 5 6 3 4 9 (Route.bc (Route.ab part312)) (Route.bc part322))
private theorem part324 : Route 5 9 19 20 20 15 0 :=
  (Route.split 5 9 9 10 9 11 9 11 8 7 0 part318 part323)
private theorem part325 : Route 3 5 5 1 5 4 6 :=
  (Route.split 3 5 2 3 0 1 2 3 2 2 6 (Route.bc (Route.ab part309)) (Route.bc part142))
private theorem part326 : Route 5 5 5 2 4 7 9 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 1 3 4 3 6 4 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part325)))))
private theorem part327 : Route 5 5 9 5 6 15 4 :=
  (Route.split 5 5 4 5 3 2 2 4 6 9 4 (Route.bc (Route.ab part276)) (Route.bc part326))
private theorem part328 : Route 2 3 5 1 5 3 1 :=
  (Route.split 2 3 2 3 0 1 3 2 1 2 1 (Route.bc (Route.ab part112)) (Route.bc part66))
private theorem part329 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part31)) (Route.bc part56)))
private theorem part330 : Route 3 3 5 1 5 6 1 :=
  (Route.split 3 3 2 3 0 1 2 3 3 3 1 (Route.bc (Route.ab part329)) (Route.bc (Route.ab part34)))
private theorem part331 : Route 3 5 5 2 9 2 4 :=
  (Route.split 3 5 2 3 1 1 3 6 1 1 4 (Route.bc (Route.ab part328)) (Route.bc (Route.ab part330)))
private theorem part332 : Route 5 5 5 4 3 6 7 :=
  (Route.split 5 5 2 3 2 2 1 2 2 4 7 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part331)))
private theorem part333 : Route 5 5 9 6 5 14 4 :=
  (Route.split 5 5 4 5 2 4 2 3 7 7 4 (Route.bc (Route.ab part253)) (Route.bc part332))
private theorem part334 : Route 5 9 10 11 11 8 9 :=
  (Route.split 5 9 5 5 5 6 6 5 4 4 9 (Route.bc part327) (Route.bc part333))
private theorem part335 : Route 5 9 19 20 20 16 0 :=
  (Route.split 5 9 9 10 9 11 9 11 8 8 0 part318 part334)
private theorem part336 : Route 9 10 19 40 31 0 0 :=
  (Route.bc (Route.split 9 19 5 5 20 20 15 16 0 0 0 (Route.bc (Route.ab part324)) (Route.bc (Route.ab part335))))
private theorem part337 : Route 10 16 19 71 0 0 0 :=
  (Route.bc (Route.split 10 19 7 9 31 40 0 0 0 0 0 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part336))))
theorem route_10_16_19 : Route 10 16 19 71 0 0 0 := part337
private theorem part338 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc part57) (Route.bc part248)))
private theorem part339 : Route 4 4 4 2 1 5 5 :=
  (Route.ab (Route.bc (Route.split 4 4 2 2 1 1 3 2 2 3 1 (Route.bc (Route.ab (Route.bc part338))) (Route.bc (Route.ab part338)))))
private theorem part340 : Route 2 2 6 0 6 6 0 :=
  (Route.split 2 2 3 3 0 0 3 3 3 3 0 part19 part19)
private theorem part341 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part7) (Route.bc (Route.ab part6)))
private theorem part342 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part7) part341)
private theorem part343 : Route 2 4 6 1 9 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 6 3 0 0 5 (Route.bc part340) (Route.bc part342)))
private theorem part344 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part7) part166)
private theorem part345 : Route 2 4 6 0 10 4 2 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 1 1 4 (Route.bc (Route.ab part344)) (Route.bc (Route.ab part344))))
private theorem part346 : Route 4 4 6 1 9 9 2 :=
  (Route.bc (Route.split 4 6 2 2 1 0 5 4 0 2 9 (Route.bc (Route.ab part343)) (Route.bc (Route.ab part345))))
private theorem part347 : Route 4 4 10 3 14 14 0 :=
  (Route.split 4 4 4 6 2 1 5 9 5 9 0 (Route.bc (Route.ab part339)) part346)
private theorem part348 : Route 4 4 10 4 11 13 0 :=
  (Route.split 4 4 5 5 2 2 6 5 6 7 0 part243 part247)
private theorem part349 : Route 4 8 10 7 25 10 0 :=
  (Route.bc (Route.split 4 10 4 4 3 4 14 11 0 0 10 (Route.bc part347) (Route.bc part348)))
private theorem part350 : Route 4 5 5 2 9 2 6 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 1 1 3 3 9 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part310)))))
private theorem part351 : Route 4 5 7 3 12 3 5 :=
  (Route.split 4 5 3 4 1 2 6 6 1 2 5 (Route.bc (Route.ab part224)) (Route.bc part243))
private theorem part352 : Route 4 5 12 5 21 5 3 :=
  (Route.split 4 5 5 7 2 3 9 12 2 3 3 part350 part351)
private theorem part353 : Route 2 4 7 1 4 4 3 :=
  (Route.split 2 4 3 4 0 1 2 2 2 2 3 (Route.bc part187) part338)
private theorem part354 : Route 4 5 7 2 12 3 7 :=
  (Route.bc (Route.split 4 7 2 3 1 1 4 8 3 4 3 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part303))))
private theorem part355 : Route 4 5 12 5 18 5 4 :=
  (Route.split 4 5 5 7 3 2 6 12 2 3 4 part276 part354)
private theorem part356 : Route 4 10 12 10 39 0 7 :=
  (Route.bc (Route.split 4 12 5 5 5 5 21 18 3 4 0 (Route.bc part352) (Route.bc part355)))
private theorem part357 : Route 4 10 20 17 64 0 0 :=
  (Route.split 4 10 8 12 7 10 25 39 0 0 0 (Route.bc part349) part356)
private theorem part358 : Route 8 10 20 34 47 0 0 :=
  (Route.ab (Route.bc (Route.split 10 20 4 4 17 17 0 0 0 0 47 (Route.bc (Route.ab part357)) (Route.bc (Route.ab part357)))))
private theorem part359 : Route 3 5 5 2 8 2 4 :=
  (Route.bc (Route.split 3 5 2 3 1 1 4 4 1 3 2 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part44))))
private theorem part360 : Route 5 5 7 4 4 11 6 :=
  (Route.split 5 5 3 4 2 2 2 2 4 7 6 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part253)))
private theorem part361 : Route 5 5 11 6 6 18 4 :=
  (Route.split 5 5 4 7 2 4 2 4 7 11 4 (Route.bc (Route.ab part253)) part360)
private theorem part362 : Route 5 10 11 12 12 12 8 :=
  (Route.bc (Route.split 5 11 5 5 6 6 6 6 4 4 12 (Route.bc part361) (Route.bc part361)))
private theorem part363 : Route 5 5 6 3 3 9 8 :=
  (Route.split 5 5 2 4 1 2 1 2 3 6 8 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part350)))
private theorem part364 : Route 5 5 10 5 5 15 6 :=
  (Route.split 5 5 4 6 2 3 2 3 6 9 6 (Route.bc (Route.ab part350)) part363)
private theorem part365 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part129) part20)
private theorem part366 : Route 3 5 5 1 8 2 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 5 3 3 2 (Route.bc (Route.ab part365)) (Route.bc (Route.ab part205))))
private theorem part367 : Route 5 5 6 4 4 9 5 :=
  (Route.split 5 5 3 3 3 1 2 2 3 6 5 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part366)))
private theorem part368 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part19) part33)
private theorem part369 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part309)) (Route.bc (Route.ab part368))))
private theorem part370 : Route 4 5 5 2 9 1 7 :=
  (Route.bc (Route.split 4 5 2 3 1 1 3 6 3 4 1 (Route.bc (Route.ab part228)) (Route.bc (Route.ab part369))))
private theorem part371 : Route 5 5 6 3 2 10 8 :=
  (Route.split 5 5 2 4 1 2 1 1 3 7 8 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part370)))
private theorem part372 : Route 5 6 10 7 6 13 6 :=
  (Route.split 5 6 5 5 4 3 4 2 5 8 6 (Route.bc part367) (Route.bc part371))
private theorem part373 : Route 5 10 11 12 11 12 8 :=
  (Route.split 5 10 5 6 5 7 5 6 6 6 8 (Route.bc part364) (Route.bc part372))
private theorem part374 : Route 5 11 20 24 23 16 0 :=
  (Route.split 5 11 10 10 12 12 12 11 8 8 0 (Route.bc part362) (Route.bc part373))
private theorem part375 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part127) (Route.bc part27)))
private theorem part376 : Route 2 5 9 2 9 7 1 :=
  (Route.split 2 5 4 5 1 1 4 5 3 4 1 (Route.bc part275) (Route.bc part375))
private theorem part377 : Route 3 5 5 2 6 2 5 :=
  (Route.bc (Route.split 3 5 2 3 1 1 2 4 2 3 2 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part44))))
private theorem part378 : Route 3 5 9 3 8 6 4 :=
  (Route.split 3 5 4 5 1 2 2 6 4 2 4 (Route.bc part369) part377)
private theorem part379 : Route 5 5 9 5 6 13 5 :=
  (Route.ab (Route.bc (Route.split 5 9 2 3 2 3 7 6 1 4 6 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part378)))))
private theorem part380 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part56 part26)
private theorem part381 : Route 2 4 6 1 5 4 2 :=
  (Route.bc (Route.split 2 6 2 2 1 0 1 4 1 1 4 (Route.bc part380) (Route.bc part344)))
private theorem part382 : Route 3 4 6 1 5 7 3 :=
  (Route.split 3 4 3 3 1 0 1 4 4 3 3 (Route.bc part158) (Route.bc part230))
private theorem part383 : Route 4 5 6 2 11 4 5 :=
  (Route.bc (Route.split 4 6 2 3 1 1 4 7 2 3 4 (Route.bc (Route.ab part381)) (Route.bc (Route.ab part382))))
private theorem part384 : Route 5 6 9 5 6 13 8 :=
  (Route.split 5 6 4 5 2 3 4 2 5 8 8 (Route.bc (Route.ab part383)) (Route.bc part371))
private theorem part385 : Route 5 9 11 10 12 13 8 :=
  (Route.split 5 9 5 6 5 5 6 6 5 8 8 (Route.bc part379) (Route.bc part384))
private theorem part386 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part20 part185)
private theorem part387 : Route 2 5 6 1 5 3 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 2 3 2 2 3 (Route.bc part291) (Route.bc part386)))
private theorem part388 : Route 2 5 11 2 10 5 3 :=
  (Route.split 2 5 5 6 1 1 5 5 2 3 3 part375 part387)
private theorem part389 : Route 3 5 11 3 9 13 2 :=
  (Route.split 3 5 4 7 1 2 3 6 5 8 2 (Route.bc part252) part269)
private theorem part390 : Route 5 5 11 5 7 18 5 :=
  (Route.ab (Route.bc (Route.split 5 11 2 3 2 3 5 13 3 2 7 (Route.bc (Route.ab part388)) (Route.bc (Route.ab part389)))))
private theorem part391 : Route 2 6 6 2 6 3 3 :=
  (Route.split 2 6 2 4 1 1 1 5 1 2 3 (Route.bc part380) (Route.bc part381))
private theorem part392 : Route 3 6 6 3 5 4 5 :=
  (Route.bc (Route.split 3 6 2 4 1 2 1 4 2 3 4 (Route.bc (Route.ab part198)) (Route.bc part199)))
private theorem part393 : Route 5 6 6 5 3 7 8 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 2 3 3 4 3 5 3 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part392)))))
private theorem part394 : Route 5 6 11 8 5 15 5 :=
  (Route.split 5 6 5 6 3 5 2 3 8 7 5 (Route.bc part371) part393)
private theorem part395 : Route 5 11 11 13 12 10 10 :=
  (Route.split 5 11 5 6 5 8 7 5 5 5 10 (Route.bc part390) (Route.bc part394))
private theorem part396 : Route 5 11 20 23 24 18 0 :=
  (Route.split 5 11 9 11 10 13 12 12 8 10 0 (Route.bc part385) part395)
private theorem part397 : Route 10 11 20 47 0 34 0 :=
  (Route.ab (Route.bc (Route.split 11 20 5 5 24 23 16 18 0 0 0 (Route.bc (Route.ab part374)) (Route.bc (Route.ab part396)))))
private theorem part398 : Route 10 19 20 81 0 0 0 :=
  (Route.bc (Route.split 10 20 8 11 34 47 0 0 0 0 0 (Route.bc (Route.ab part358)) (Route.bc part397)))
theorem route_10_19_20 : Route 10 19 20 81 0 0 0 := part398
private theorem part399 : Route 2 3 6 1 2 4 2 :=
  (Route.split 2 3 3 3 1 0 0 2 2 2 2 part185 part329)
private theorem part400 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 0 1 3 2 2 part129 part56)
private theorem part401 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 1 1 1 2 4 (Route.bc part380) (Route.bc part400)))
private theorem part402 : Route 2 6 7 2 4 5 3 :=
  (Route.split 2 6 3 4 1 1 2 2 2 3 3 (Route.bc part399) (Route.bc part401))
private theorem part403 : Route 3 6 7 1 5 8 7 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 4 3 4 8 (Route.bc (Route.ab part302)) (Route.bc part303)))
private theorem part404 : Route 5 6 7 3 3 13 10 :=
  (Route.ab (Route.bc (Route.split 6 7 2 3 2 1 5 8 3 7 3 (Route.bc (Route.ab part402)) (Route.bc (Route.ab part403)))))
private theorem part405 : Route 5 7 11 7 7 15 9 :=
  (Route.split 5 7 5 6 4 3 4 3 5 10 9 (Route.bc part270) (Route.bc part404))
private theorem part406 : Route 3 5 12 4 19 3 3 :=
  (Route.split 3 5 4 8 1 3 7 12 1 2 3 (Route.bc part224) part225)
private theorem part407 : Route 5 7 12 9 8 14 7 :=
  (Route.bc (Route.split 5 12 3 4 4 5 3 5 3 4 14 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part355))))
private theorem part408 : Route 5 7 23 16 15 29 0 :=
  (Route.split 5 7 11 12 7 9 7 8 15 14 0 part405 part407)
private theorem part409 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part129 part248)
private theorem part410 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part409) (Route.bc part170)))
private theorem part411 : Route 2 7 7 2 7 4 4 :=
  (Route.split 2 7 3 4 1 1 5 2 1 3 4 (Route.bc part82) (Route.bc part410))
private theorem part412 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part33)) part205)
private theorem part413 : Route 3 7 7 3 6 6 6 :=
  (Route.split 3 7 3 4 2 1 2 4 2 4 6 (Route.bc part412) (Route.bc part303))
private theorem part414 : Route 5 7 7 5 4 10 10 :=
  (Route.ab (Route.bc (Route.split 7 7 2 3 2 3 4 6 4 6 4 (Route.bc (Route.ab part411)) (Route.bc (Route.ab part413)))))
private theorem part415 : Route 5 7 11 8 7 15 7 :=
  (Route.split 5 7 4 7 3 5 3 4 5 10 7 (Route.bc (Route.ab part351)) part414)
private theorem part416 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 3 4 1 0 0 3 2 2 2 part185 part130)
private theorem part417 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part418 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part417)
private theorem part419 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part418) (Route.bc part418)))
private theorem part420 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part418) (Route.bc part419))
private theorem part421 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part420)) (Route.bc (Route.ab (Route.bc part420))))))
private theorem part422 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part421 part130)
private theorem part423 : Route 2 6 7 1 6 4 5 :=
  (Route.bc (Route.split 2 7 3 3 1 0 3 3 2 3 4 (Route.bc part416) (Route.bc part422)))
private theorem part424 : Route 3 5 6 1 4 6 6 :=
  (Route.split 3 5 2 4 0 1 2 2 2 4 6 (Route.bc (Route.ab part309)) (Route.bc part369))
private theorem part425 : Route 3 6 7 2 5 8 5 :=
  (Route.split 3 6 2 5 1 1 1 4 2 6 5 (Route.bc (Route.ab part198)) (Route.bc part424))
private theorem part426 : Route 5 6 7 3 4 12 10 :=
  (Route.ab (Route.bc (Route.split 6 7 2 3 1 2 4 8 5 5 4 (Route.bc (Route.ab part423)) (Route.bc (Route.ab part425)))))
private theorem part427 : Route 2 6 7 2 7 4 3 :=
  (Route.split 2 6 3 4 1 1 2 5 2 2 3 (Route.bc part399) (Route.bc part381))
private theorem part428 : Route 5 6 7 4 5 11 8 :=
  (Route.ab (Route.bc (Route.split 6 7 2 3 2 2 4 7 3 5 5 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part304)))))
private theorem part429 : Route 5 7 12 7 9 18 8 :=
  (Route.split 5 7 6 6 3 4 4 5 10 8 8 (Route.bc part426) (Route.bc part428))
private theorem part430 : Route 5 7 23 15 16 33 0 :=
  (Route.split 5 7 11 12 8 7 7 9 15 18 0 part415 part429)
private theorem part431 : Route 7 10 23 31 62 0 0 :=
  (Route.bc (Route.split 7 23 5 5 16 15 29 33 0 0 0 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part430))))
private theorem part432 : Route 10 14 23 62 0 31 0 :=
  (Route.bc (Route.split 10 23 7 7 31 31 0 0 0 0 31 (Route.bc (Route.ab part431)) (Route.bc (Route.ab part431))))
private theorem part433 : Route 10 21 23 93 0 0 0 :=
  (Route.bc (Route.split 10 23 7 14 31 62 0 0 0 0 0 (Route.bc (Route.ab part431)) (Route.bc part432)))
theorem route_10_21_23 : Route 10 21 23 93 0 0 0 := part433
private theorem part434 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part19 part73)
private theorem part435 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part7) (Route.ab part341))
private theorem part436 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab part434)) (Route.bc part435)))
private theorem part437 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part7) (Route.bc part7))
private theorem part438 : Route 2 2 6 0 3 6 1 :=
  (Route.split 2 2 2 4 0 0 1 2 2 4 1 (Route.bc part7) part437)
private theorem part439 : Route 2 4 6 0 12 3 2 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 1 1 3 (Route.bc (Route.ab part438)) (Route.bc (Route.ab part438))))
private theorem part440 : Route 4 4 6 1 7 11 2 :=
  (Route.bc (Route.split 4 6 2 2 1 0 4 3 0 2 11 (Route.bc (Route.ab part436)) (Route.bc (Route.ab part439))))
private theorem part441 : Route 4 4 10 3 12 16 0 :=
  (Route.split 4 4 4 6 2 1 5 7 5 11 0 (Route.bc (Route.ab part339)) part440)
private theorem part442 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part248) (Route.bc part248)))
private theorem part443 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part250)))
private theorem part444 : Route 4 4 5 1 8 8 1 :=
  (Route.split 4 4 2 3 0 1 4 4 3 5 1 (Route.bc (Route.ab (Route.bc part442))) (Route.bc (Route.ab part443)))
private theorem part445 : Route 4 4 5 1 7 9 1 :=
  (Route.split 4 4 2 3 0 1 3 4 4 5 1 (Route.bc (Route.ab part442)) (Route.bc (Route.ab part443)))
private theorem part446 : Route 4 4 10 2 15 17 0 :=
  (Route.split 4 4 5 5 1 1 8 7 8 9 0 part444 part445)
private theorem part447 : Route 4 8 10 5 27 14 0 :=
  (Route.bc (Route.split 4 10 4 4 3 2 12 15 0 0 14 (Route.bc part441) (Route.bc part446)))
private theorem part448 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part93)))))
private theorem part449 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part448)) (Route.bc (Route.ab part106)))
private theorem part450 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part130)) (Route.bc part449))
private theorem part451 : Route 4 5 5 1 12 2 6 :=
  (Route.bc (Route.split 4 5 2 3 1 0 3 9 3 3 2 (Route.bc (Route.ab part228)) (Route.bc (Route.ab part450))))
private theorem part452 : Route 4 5 10 3 21 13 0 :=
  (Route.split 4 5 5 5 1 2 12 9 6 7 0 (Route.bc part451) (Route.bc part370))
private theorem part453 : Route 5 8 10 6 26 18 0 :=
  (Route.bc (Route.split 5 10 4 4 3 3 13 13 0 0 18 (Route.bc (Route.ab part452)) (Route.bc (Route.ab part452))))
private theorem part454 : Route 8 9 10 11 32 21 0 :=
  (Route.bc (Route.split 8 10 4 5 5 6 14 18 0 0 21 (Route.bc (Route.ab part447)) (Route.bc (Route.ab part453))))
private theorem part455 : Route 9 10 16 22 42 0 21 :=
  (Route.split 9 10 8 8 11 11 21 21 0 0 21 (Route.bc (Route.ab part454)) (Route.bc (Route.ab part454)))
private theorem part456 : Route 4 5 8 2 14 2 8 :=
  (Route.split 4 5 4 4 1 1 7 7 1 1 8 (Route.bc part445) (Route.bc part445))
private theorem part457 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part248 part248)
private theorem part458 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 4 4 1 0 0 3 3 2 2 part261 part130)
private theorem part459 : Route 2 5 8 1 5 5 4 :=
  (Route.bc (Route.split 2 8 2 3 0 1 2 3 2 2 5 (Route.bc part457) (Route.bc part458)))
private theorem part460 : Route 3 5 8 2 4 8 5 :=
  (Route.split 3 5 4 4 1 1 2 2 4 4 5 (Route.bc part369) (Route.bc part369))
private theorem part461 : Route 5 5 8 3 3 13 9 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 1 2 5 8 4 5 3 (Route.bc (Route.ab part459)) (Route.bc (Route.ab part460)))))
private theorem part462 : Route 5 8 9 5 5 17 11 :=
  (Route.split 5 8 4 5 2 3 2 3 8 9 11 (Route.bc (Route.ab part456)) (Route.bc part461))
private theorem part463 : Route 4 5 9 3 18 3 5 :=
  (Route.split 4 5 4 5 1 2 9 9 1 2 5 (Route.bc (Route.ab part445)) part350)
private theorem part464 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part227) (Route.bc part227)))
private theorem part465 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part28)) part3)
private theorem part466 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part465) (Route.bc part10)))
private theorem part467 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part466)) (Route.bc part19))
private theorem part468 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part19) part467)
private theorem part469 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part73)) part12)
private theorem part470 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 0 1 3 1 7 (Route.bc (Route.ab part468)) (Route.bc (Route.ab part469))))
private theorem part471 : Route 4 5 5 1 11 1 8 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 7 4 4 1 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part470))))
private theorem part472 : Route 4 5 9 2 19 2 7 :=
  (Route.split 4 5 4 5 1 1 8 11 1 1 7 (Route.bc part444) part471)
private theorem part473 : Route 5 8 9 5 5 16 12 :=
  (Route.bc (Route.split 5 9 4 4 3 2 3 2 5 7 16 (Route.bc (Route.ab part463)) (Route.bc (Route.ab part472))))
private theorem part474 : Route 8 9 10 10 33 23 0 :=
  (Route.split 8 9 5 5 5 5 17 16 11 12 0 (Route.bc (Route.ab part462)) (Route.bc (Route.ab part473)))
private theorem part475 : Route 9 10 16 21 44 0 22 :=
  (Route.split 9 10 8 8 10 11 23 21 0 0 22 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part454)))
private theorem part476 : Route 9 10 32 43 86 0 0 :=
  (Route.split 9 10 16 16 22 21 42 44 0 0 0 part455 part475)
private theorem part477 : Route 10 18 32 86 0 43 0 :=
  (Route.bc (Route.split 10 32 9 9 43 43 0 0 0 0 43 (Route.bc (Route.ab part476)) (Route.bc (Route.ab part476))))
private theorem part478 : Route 10 27 32 129 0 0 0 :=
  (Route.bc (Route.split 10 32 9 18 43 86 0 0 0 0 0 (Route.bc (Route.ab part476)) (Route.bc part477)))
theorem route_10_27_32 : Route 10 27 32 129 0 0 0 := part478
private theorem part479 : Route 4 5 8 2 16 2 7 :=
  (Route.split 4 5 4 4 1 1 8 8 1 1 7 (Route.bc part444) (Route.bc part444))
private theorem part480 : Route 5 8 8 4 4 14 14 :=
  (Route.split 5 8 4 4 2 2 2 2 7 7 14 (Route.bc (Route.ab part479)) (Route.bc (Route.ab part479)))
private theorem part481 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part417 part3)
private theorem part482 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part481) (Route.bc part481)))
private theorem part483 : Route 1 4 4 0 4 0 3 :=
  (Route.split 1 4 2 2 0 0 2 2 0 0 3 (Route.bc part482) (Route.bc part482))
private theorem part484 : Route 2 4 4 0 4 3 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 3 0 0 3 4 (Route.bc (Route.ab (Route.bc part483))) (Route.bc (Route.ab part483)))))
private theorem part485 : Route 2 4 8 1 6 6 2 :=
  (Route.split 2 4 4 4 0 1 4 2 3 3 2 part484 (Route.bc part338))
private theorem part486 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part226 part6)
private theorem part487 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part248 part486)
private theorem part488 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part226 part226)
private theorem part489 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part488 part248)
private theorem part490 : Route 2 4 8 1 2 6 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 1 1 1 2 6 (Route.bc part487) (Route.bc part489)))
private theorem part491 : Route 2 8 8 2 8 5 5 :=
  (Route.split 2 8 4 4 1 1 6 2 2 3 5 (Route.bc part485) (Route.bc part490))
private theorem part492 : Route 3 4 8 2 2 8 4 :=
  (Route.split 3 4 4 4 1 1 1 1 4 4 4 part443 part443)
private theorem part493 : Route 3 4 4 0 4 4 5 :=
  (Route.split 3 4 2 2 0 0 2 2 2 2 5 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part74)))
private theorem part494 : Route 3 4 8 1 5 9 4 :=
  (Route.split 3 4 4 4 0 1 4 1 4 5 4 part493 (Route.bc part443))
private theorem part495 : Route 3 8 8 3 7 7 8 :=
  (Route.bc (Route.split 3 8 4 4 2 1 2 5 4 4 7 (Route.bc part492) (Route.bc part494)))
private theorem part496 : Route 5 8 8 5 5 12 13 :=
  (Route.ab (Route.bc (Route.split 8 8 2 3 2 3 5 7 5 8 5 (Route.bc (Route.ab part491)) (Route.bc (Route.ab part495)))))
private theorem part497 : Route 5 8 16 9 9 26 9 :=
  (Route.split 5 8 8 8 4 5 4 5 14 12 9 part480 part496)
private theorem part498 : Route 2 4 8 0 4 8 3 :=
  (Route.split 2 4 4 4 0 0 2 2 4 4 3 (Route.bc part442) (Route.bc part442))
private theorem part499 : Route 2 8 8 0 8 6 8 :=
  (Route.split 2 8 4 4 0 0 4 4 3 3 8 (Route.bc part498) (Route.bc part498))
private theorem part500 : Route 3 4 8 3 3 8 2 :=
  (Route.split 3 4 4 4 1 2 1 2 5 3 2 (Route.bc part443) part212)
private theorem part501 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part301)))
private theorem part502 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part501 part443)
private theorem part503 : Route 3 8 8 4 4 7 7 :=
  (Route.split 3 8 4 4 3 1 3 1 2 5 7 (Route.bc part500) (Route.bc part502))
private theorem part504 : Route 5 8 8 4 4 13 15 :=
  (Route.ab (Route.bc (Route.split 8 8 2 3 0 4 6 7 8 7 4 (Route.bc (Route.ab part499)) (Route.bc (Route.ab part503)))))
private theorem part505 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part489) (Route.bc part489)))
private theorem part506 : Route 4 5 8 1 17 1 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 7 10 4 5 1 (Route.bc (Route.ab part505)) (Route.bc (Route.ab part502))))
private theorem part507 : Route 5 8 8 3 3 15 16 :=
  (Route.bc (Route.split 5 8 4 4 1 2 1 2 9 7 15 (Route.bc (Route.ab part506)) (Route.bc (Route.ab part479))))
private theorem part508 : Route 5 8 16 7 7 28 12 :=
  (Route.split 5 8 8 8 4 3 4 3 13 15 12 part504 part507)
private theorem part509 : Route 5 16 16 16 16 19 21 :=
  (Route.bc (Route.split 5 16 8 8 9 7 9 7 9 12 19 (Route.bc part497) (Route.bc part508)))
private theorem part510 : Route 5 5 8 4 2 14 7 :=
  (Route.split 5 5 4 4 2 2 1 1 7 7 7 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part370)))
private theorem part511 : Route 5 8 9 5 3 16 13 :=
  (Route.split 5 8 4 5 1 4 1 2 9 7 13 (Route.bc (Route.ab part506)) (Route.bc part510))
private theorem part512 : Route 5 9 16 10 8 25 11 :=
  (Route.split 5 9 8 8 5 5 5 3 12 13 11 (Route.bc part473) (Route.bc part511))
private theorem part513 : Route 5 16 17 19 17 20 16 :=
  (Route.split 5 16 8 9 9 10 9 8 9 11 16 (Route.bc part497) (Route.bc part512))
private theorem part514 : Route 5 16 33 35 33 41 0 :=
  (Route.split 5 16 16 17 16 19 16 17 21 20 0 (Route.bc part509) part513)
private theorem part515 : Route 4 5 11 3 20 4 6 :=
  (Route.split 4 5 4 7 1 2 8 12 1 3 6 (Route.bc part444) part354)
private theorem part516 : Route 4 5 19 5 36 6 4 :=
  (Route.split 4 5 8 11 2 3 16 20 2 4 4 part479 part515)
private theorem part517 : Route 5 8 19 10 12 31 8 :=
  (Route.bc (Route.split 5 19 4 4 5 5 6 6 4 4 31 (Route.bc (Route.ab part516)) (Route.bc (Route.ab part516))))
private theorem part518 : Route 5 16 19 20 24 21 16 :=
  (Route.bc (Route.split 5 19 8 8 10 10 12 12 8 8 21 (Route.bc part517) (Route.bc part517)))
private theorem part519 : Route 2 2 9 1 2 6 1 :=
  (Route.split 2 2 4 5 0 1 1 1 3 3 1 part248 part126)
private theorem part520 : Route 2 2 9 0 2 7 2 :=
  (Route.split 2 2 4 5 0 0 1 1 3 4 2 part248 part227)
private theorem part521 : Route 2 4 9 1 4 6 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 2 2 1 2 6 (Route.bc part519) (Route.bc part520)))
private theorem part522 : Route 2 3 9 1 3 6 2 :=
  (Route.split 2 3 4 5 1 0 0 3 3 3 2 part261 part365)
private theorem part523 : Route 2 5 9 1 5 6 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 2 3 2 2 6 (Route.bc part520) (Route.bc part522)))
private theorem part524 : Route 2 9 9 2 9 5 7 :=
  (Route.bc (Route.split 2 9 4 5 1 1 4 5 3 4 5 (Route.bc part521) (Route.bc part523)))
private theorem part525 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part19) part20)
private theorem part526 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part525)) (Route.bc (Route.ab part525))))
private theorem part527 : Route 3 4 9 1 3 10 5 :=
  (Route.split 3 4 4 5 1 0 1 2 4 6 5 part443 part526)
private theorem part528 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part525)) (Route.bc part205)))
private theorem part529 : Route 3 5 9 2 5 9 5 :=
  (Route.split 3 5 4 5 1 1 2 3 4 5 5 (Route.bc part369) part528)
private theorem part530 : Route 3 9 9 3 8 8 10 :=
  (Route.bc (Route.split 3 9 4 5 1 2 3 5 5 5 8 (Route.bc part527) (Route.bc part529)))
private theorem part531 : Route 5 9 9 5 6 13 17 :=
  (Route.ab (Route.bc (Route.split 9 9 2 3 2 3 5 8 7 10 6 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part530)))))
private theorem part532 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part5 part18)
private theorem part533 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part532)) (Route.bc (Route.ab part532))))
private theorem part534 : Route 2 2 10 0 1 9 2 :=
  (Route.split 2 2 5 5 0 0 1 0 4 5 2 part227 part533)
private theorem part535 : Route 2 4 10 0 2 9 4 :=
  (Route.bc (Route.split 2 10 2 2 0 0 1 1 2 2 9 (Route.bc part534) (Route.bc part534)))
private theorem part536 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part301)) part443)
private theorem part537 : Route 3 4 10 1 1 13 5 :=
  (Route.split 3 4 4 6 0 1 0 1 6 7 5 part501 part536)
private theorem part538 : Route 4 5 10 1 22 1 9 :=
  (Route.bc (Route.split 4 10 2 3 0 1 9 13 4 5 1 (Route.bc (Route.ab part535)) (Route.bc (Route.ab part537))))
private theorem part539 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part227 part227)
private theorem part540 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part129) part421)
private theorem part541 : Route 2 3 10 0 3 8 3 :=
  (Route.split 2 3 5 5 0 0 3 0 3 5 3 part365 part540)
private theorem part542 : Route 2 5 10 0 5 8 5 :=
  (Route.bc (Route.split 2 10 2 3 0 0 2 3 2 3 8 (Route.bc part539) (Route.bc part541)))
private theorem part543 : Route 3 4 5 2 0 5 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 0 0 2 2 5 (Route.bc (Route.ab part368)) (Route.bc (Route.ab part368))))
private theorem part544 : Route 3 5 6 3 0 6 4 :=
  (Route.split 3 5 2 4 1 2 0 0 2 4 4 (Route.bc (Route.ab part368)) (Route.bc part543))
private theorem part545 : Route 3 5 10 5 0 10 2 :=
  (Route.split 3 5 4 6 2 3 0 0 4 6 2 (Route.bc part543) part544)
private theorem part546 : Route 5 5 10 5 0 18 7 :=
  (Route.ab (Route.bc (Route.split 5 10 2 3 0 5 8 10 5 2 0 (Route.bc (Route.ab part542)) (Route.bc (Route.ab part545)))))
private theorem part547 : Route 5 9 10 6 1 17 16 :=
  (Route.bc (Route.split 5 10 4 5 1 5 1 0 9 7 17 (Route.bc (Route.ab part538)) (Route.bc part546)))
private theorem part548 : Route 5 9 19 11 7 30 11 :=
  (Route.split 5 9 9 10 5 6 6 1 13 17 11 part531 part547)
private theorem part549 : Route 5 17 19 21 19 20 19 :=
  (Route.bc (Route.split 5 19 8 9 10 11 12 7 8 11 20 (Route.bc part517) (Route.bc part548)))
private theorem part550 : Route 5 19 33 41 43 35 0 :=
  (Route.split 5 19 16 17 20 21 24 19 16 19 0 (Route.bc part518) (Route.bc part549))
private theorem part551 : Route 5 33 35 76 76 0 0 :=
  (Route.split 5 33 16 19 35 41 33 43 0 0 0 (Route.bc part514) (Route.bc part550))
private theorem part552 : Route 10 33 35 152 0 0 0 :=
  (Route.ab (Route.bc (Route.split 33 35 5 5 76 76 0 0 0 0 0 (Route.bc (Route.ab part551)) (Route.bc (Route.ab part551)))))
theorem route_10_33_35 : Route 10 33 35 152 0 0 0 := part552
private theorem part553 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part448 part74)
private theorem part554 : Route 2 5 7 1 16 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 0 5 11 1 2 1 (Route.bc (Route.ab part170)) (Route.bc part553)))
private theorem part555 : Route 2 5 14 2 32 2 2 :=
  (Route.split 2 5 7 7 1 1 16 16 1 1 2 part554 part554)
private theorem part556 : Route 2 3 8 1 9 1 2 :=
  (Route.split 2 3 4 4 1 0 3 6 1 0 2 part59 part301)
private theorem part557 : Route 2 5 8 1 15 1 4 :=
  (Route.bc (Route.split 2 8 2 3 0 1 6 9 2 2 1 (Route.bc (Route.ab part457)) (Route.bc part556)))
private theorem part558 : Route 2 5 14 2 25 2 3 :=
  (Route.split 2 5 6 8 1 1 10 15 1 1 3 part292 part557)
private theorem part559 : Route 2 10 14 4 57 0 5 :=
  (Route.bc (Route.split 2 14 5 5 2 2 32 25 2 3 0 (Route.bc part555) (Route.bc part558)))
private theorem part560 : Route 4 10 14 8 53 0 10 :=
  (Route.ab (Route.bc (Route.split 10 14 2 2 4 4 0 0 5 5 53 (Route.bc (Route.ab part559)) (Route.bc (Route.ab part559)))))
private theorem part561 : Route 8 10 14 16 45 0 20 :=
  (Route.ab (Route.bc (Route.split 10 14 4 4 8 8 0 0 10 10 45 (Route.bc (Route.ab part560)) (Route.bc (Route.ab part560)))))
private theorem part562 : Route 10 14 16 32 0 40 29 :=
  (Route.split 10 14 8 8 16 16 0 0 20 20 29 (Route.bc (Route.ab part561)) (Route.bc (Route.ab part561)))
private theorem part563 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part409) (Route.bc part409)))
private theorem part564 : Route 2 6 7 1 3 5 5 :=
  (Route.bc (Route.split 2 7 2 4 0 1 1 2 2 3 5 (Route.bc part409) (Route.bc part410)))
private theorem part565 : Route 2 7 10 1 5 9 5 :=
  (Route.split 2 7 4 6 0 1 2 3 4 5 5 (Route.bc part563) (Route.bc part564))
private theorem part566 : Route 2 7 10 2 5 8 4 :=
  (Route.split 2 7 4 6 1 1 2 3 3 5 4 (Route.bc part410) (Route.bc part564))
private theorem part567 : Route 2 10 14 3 10 9 7 :=
  (Route.split 2 10 7 7 1 2 5 5 5 4 7 (Route.bc part565) (Route.bc part566))
private theorem part568 : Route 4 10 14 6 7 18 14 :=
  (Route.ab (Route.bc (Route.split 10 14 2 2 3 3 9 9 7 7 7 (Route.bc (Route.ab part567)) (Route.bc (Route.ab part567)))))
private theorem part569 : Route 2 4 6 0 5 5 3 :=
  (Route.bc (Route.split 2 6 2 2 0 0 4 1 1 2 5 (Route.bc part344) (Route.bc part400)))
private theorem part570 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part400) (Route.bc part400)))
private theorem part571 : Route 2 6 6 0 3 5 6 :=
  (Route.bc (Route.split 2 6 2 4 0 0 1 2 2 4 5 (Route.bc part400) (Route.bc part570)))
private theorem part572 : Route 2 6 10 0 8 9 5 :=
  (Route.split 2 6 4 6 0 0 5 3 3 6 5 (Route.bc part569) (Route.bc part571))
private theorem part573 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part226 part26)
private theorem part574 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 5 5 1 0 0 1 4 4 1 part573 part227)
private theorem part575 : Route 2 4 10 1 2 8 3 :=
  (Route.bc (Route.split 2 10 2 2 1 0 1 1 1 2 8 (Route.bc part574) (Route.bc part534)))
private theorem part576 : Route 2 8 10 1 4 8 7 :=
  (Route.bc (Route.split 2 10 4 4 1 0 2 2 3 4 8 (Route.bc part575) (Route.bc part535)))
private theorem part577 : Route 2 10 14 1 12 12 8 :=
  (Route.split 2 10 6 8 0 1 8 4 5 7 8 (Route.bc part572) (Route.bc part576))
private theorem part578 : Route 4 10 14 4 9 21 15 :=
  (Route.ab (Route.bc (Route.split 10 14 2 2 3 1 9 12 7 8 9 (Route.bc (Route.ab part567)) (Route.bc (Route.ab part577)))))
private theorem part579 : Route 6 10 14 7 6 30 22 :=
  (Route.ab (Route.bc (Route.split 10 14 2 4 3 4 9 21 7 15 6 (Route.bc (Route.ab part567)) (Route.bc (Route.ab part578)))))
private theorem part580 : Route 10 10 14 13 0 48 36 :=
  (Route.ab (Route.bc (Route.split 10 14 4 6 6 7 18 30 14 22 0 (Route.bc (Route.ab part568)) (Route.bc (Route.ab part579)))))
private theorem part581 : Route 10 14 18 29 0 56 32 :=
  (Route.split 10 14 8 10 16 13 0 0 20 36 32 (Route.bc (Route.ab part561)) (Route.bc part580))
private theorem part582 : Route 10 14 34 61 0 96 0 :=
  (Route.split 10 14 16 18 32 29 0 0 40 56 0 part562 part581)
private theorem part583 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part129) (Route.bc part129))
private theorem part584 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part583 part130)
private theorem part585 : Route 2 5 8 0 5 6 5 :=
  (Route.bc (Route.split 2 8 2 3 0 0 2 3 2 3 6 (Route.bc part457) (Route.bc part584)))
private theorem part586 : Route 3 5 8 3 2 8 4 :=
  (Route.split 3 5 4 4 2 1 0 2 4 4 4 (Route.bc part543) (Route.bc part369))
private theorem part587 : Route 5 5 8 3 2 14 9 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 0 3 6 8 5 4 2 (Route.bc (Route.ab part585)) (Route.bc (Route.ab part586)))))
private theorem part588 : Route 2 6 8 1 7 6 4 :=
  (Route.split 2 6 4 4 0 1 5 2 3 3 4 (Route.bc part569) (Route.bc part401))
private theorem part589 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part74)) (Route.bc part443))
private theorem part590 : Route 3 6 8 2 6 8 6 :=
  (Route.split 3 6 4 4 1 1 3 3 4 4 6 (Route.bc part589) (Route.bc part589))
private theorem part591 : Route 5 6 8 3 5 14 10 :=
  (Route.ab (Route.bc (Route.split 6 8 2 3 1 2 6 8 4 6 5 (Route.bc (Route.ab part588)) (Route.bc (Route.ab part590)))))
private theorem part592 : Route 5 8 11 6 7 19 11 :=
  (Route.split 5 8 5 6 3 3 2 5 9 10 11 (Route.bc part587) (Route.bc part591))
private theorem part593 : Route 2 5 9 1 7 7 3 :=
  (Route.split 2 5 4 5 0 1 2 5 4 3 3 (Route.bc part464) part313)
private theorem part594 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 1 0 0 1 3 4 1 part486 part227)
private theorem part595 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part488 part227)
private theorem part596 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 1 1 1 2 7 (Route.bc part594) (Route.bc part595)))
private theorem part597 : Route 2 6 9 2 3 6 4 :=
  (Route.bc (Route.split 2 9 2 4 1 1 1 2 1 3 6 (Route.bc part594) (Route.bc part596)))
private theorem part598 : Route 2 9 11 3 10 7 5 :=
  (Route.split 2 9 5 6 1 2 7 3 3 4 5 (Route.bc part593) (Route.bc part597))
private theorem part599 : Route 3 4 11 2 5 13 3 :=
  (Route.split 3 4 5 6 1 1 2 3 6 7 3 part369 part589)
private theorem part600 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part19) part301)
private theorem part601 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part72) (Route.bc part31))
private theorem part602 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part601)) (Route.bc (Route.ab part301))))
private theorem part603 : Route 3 3 6 1 1 8 3 :=
  (Route.split 3 3 2 4 1 0 0 1 2 6 3 (Route.bc (Route.ab part33)) part602)
private theorem part604 : Route 3 5 6 1 1 8 6 :=
  (Route.bc (Route.split 3 6 2 3 0 1 0 1 3 3 8 (Route.bc (Route.ab part600)) (Route.bc part603)))
private theorem part605 : Route 3 5 11 2 4 13 5 :=
  (Route.split 3 5 5 6 1 1 3 1 5 8 5 part528 part604)
private theorem part606 : Route 3 9 11 4 9 11 8 :=
  (Route.bc (Route.split 3 11 4 5 2 2 5 4 3 5 11 (Route.bc part599) (Route.bc part605)))
private theorem part607 : Route 5 9 11 7 6 18 13 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 3 4 7 11 5 8 6 (Route.bc (Route.ab part598)) (Route.bc (Route.ab part606)))))
private theorem part608 : Route 5 11 17 13 13 24 12 :=
  (Route.split 5 11 8 9 6 7 7 6 11 13 12 (Route.bc part592) (Route.bc part607))
private theorem part609 : Route 5 8 11 6 8 17 12 :=
  (Route.bc (Route.split 5 11 4 4 3 3 4 4 6 6 17 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part515))))
private theorem part610 : Route 2 4 11 1 4 8 3 :=
  (Route.split 2 4 5 6 0 1 2 2 4 4 3 part464 part401)
private theorem part611 : Route 2 2 11 1 2 8 1 :=
  (Route.split 2 2 5 6 0 1 1 1 4 4 1 part227 part380)
private theorem part612 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part129) part185)
private theorem part613 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part421 part20)
private theorem part614 : Route 2 3 11 1 3 8 2 :=
  (Route.split 2 3 5 6 1 0 0 3 4 4 2 part612 part613)
private theorem part615 : Route 2 5 11 2 5 7 3 :=
  (Route.bc (Route.split 2 11 2 3 1 1 2 3 1 2 7 (Route.bc part611) (Route.bc part614)))
private theorem part616 : Route 2 9 11 3 9 6 6 :=
  (Route.bc (Route.split 2 11 4 5 1 2 4 5 3 3 6 (Route.bc part610) (Route.bc part615)))
private theorem part617 : Route 3 4 11 1 3 13 5 :=
  (Route.split 3 4 5 6 0 1 2 1 6 7 5 part526 part536)
private theorem part618 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab part302)) (Route.bc part412)))
private theorem part619 : Route 3 5 11 3 5 11 4 :=
  (Route.split 3 5 4 7 1 2 2 3 4 7 4 (Route.bc part369) part618)
private theorem part620 : Route 3 9 11 4 8 10 9 :=
  (Route.bc (Route.split 3 11 4 5 1 3 3 5 5 4 10 (Route.bc part617) (Route.bc part619)))
private theorem part621 : Route 5 9 11 7 5 16 15 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 3 4 6 10 6 9 5 (Route.bc (Route.ab part616)) (Route.bc (Route.ab part620)))))
private theorem part622 : Route 5 11 17 13 13 27 10 :=
  (Route.split 5 11 8 9 6 7 8 5 12 15 10 (Route.bc part609) (Route.bc part621))
private theorem part623 : Route 10 11 17 26 0 51 22 :=
  (Route.ab (Route.bc (Route.split 11 17 5 5 13 13 24 27 12 10 0 (Route.bc (Route.ab part608)) (Route.bc (Route.ab part622)))))
private theorem part624 : Route 2 8 11 2 8 7 6 :=
  (Route.bc (Route.split 2 11 4 4 1 1 4 4 3 3 7 (Route.bc part610) (Route.bc part610)))
private theorem part625 : Route 3 4 5 0 1 7 6 :=
  (Route.split 3 4 2 3 0 0 0 1 3 4 6 (Route.bc (Route.ab part301)) (Route.bc part602))
private theorem part626 : Route 3 5 8 1 3 10 6 :=
  (Route.split 3 5 4 4 0 1 1 2 6 4 6 (Route.bc part625) (Route.bc part369))
private theorem part627 : Route 3 6 8 2 4 9 6 :=
  (Route.split 3 6 4 4 1 1 1 3 5 4 6 (Route.bc part536) (Route.bc part589))
private theorem part628 : Route 3 8 11 3 7 12 8 :=
  (Route.split 3 8 5 6 1 2 3 4 6 6 8 (Route.bc part626) (Route.bc part627))
private theorem part629 : Route 5 8 11 5 5 19 14 :=
  (Route.ab (Route.bc (Route.split 8 11 2 3 2 3 7 12 6 8 5 (Route.bc (Route.ab part624)) (Route.bc (Route.ab part628)))))
private theorem part630 : Route 2 6 9 1 3 7 5 :=
  (Route.bc (Route.split 2 9 2 4 0 1 1 2 2 3 7 (Route.bc part595) (Route.bc part596)))
private theorem part631 : Route 2 9 11 2 10 8 6 :=
  (Route.split 2 9 5 6 1 1 7 3 3 5 6 (Route.bc part593) (Route.bc part630))
private theorem part632 : Route 5 9 11 6 6 18 15 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 2 4 8 10 6 9 6 (Route.bc (Route.ab part631)) (Route.bc (Route.ab part620)))))
private theorem part633 : Route 5 11 17 11 11 29 13 :=
  (Route.split 5 11 8 9 5 6 5 6 14 15 13 (Route.bc part629) (Route.bc part632))
private theorem part634 : Route 10 11 17 22 0 58 26 :=
  (Route.ab (Route.bc (Route.split 11 17 5 5 11 11 29 29 13 13 0 (Route.bc (Route.ab part633)) (Route.bc (Route.ab part633)))))
private theorem part635 : Route 10 11 34 48 0 109 0 :=
  (Route.split 10 11 17 17 26 22 0 0 51 58 0 part623 part634)
private theorem part636 : Route 10 22 34 96 0 61 0 :=
  (Route.bc (Route.split 10 34 11 11 48 48 0 0 0 0 61 (Route.bc part635) (Route.bc part635)))
private theorem part637 : Route 10 34 36 157 0 0 0 :=
  (Route.split 10 34 14 22 61 96 0 0 0 0 0 (Route.bc part582) (Route.bc part636))
theorem route_10_34_36 : Route 10 34 36 157 0 0 0 := part637
private theorem part638 : Route 2 2 11 1 1 9 1 :=
  (Route.split 2 2 5 6 1 0 0 1 4 5 1 part573 part400)
private theorem part639 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part129 part129)
private theorem part640 : Route 2 2 11 0 1 10 2 :=
  (Route.split 2 2 5 6 0 0 1 0 4 6 2 part227 part639)
private theorem part641 : Route 2 4 11 1 2 9 3 :=
  (Route.bc (Route.split 2 11 2 2 1 0 1 1 1 2 9 (Route.bc part638) (Route.bc part640)))
private theorem part642 : Route 2 6 11 1 3 9 5 :=
  (Route.bc (Route.split 2 11 2 4 0 1 1 2 2 3 9 (Route.bc part640) (Route.bc part641)))
private theorem part643 : Route 2 10 11 2 5 8 8 :=
  (Route.bc (Route.split 2 11 4 6 1 1 2 3 3 5 8 (Route.bc part641) (Route.bc part642)))
private theorem part644 : Route 2 11 19 4 15 14 6 :=
  (Route.split 2 11 9 10 2 2 10 5 6 8 6 (Route.bc part631) (Route.bc part643))
private theorem part645 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part301 part525)
private theorem part646 : Route 3 4 9 0 2 12 6 :=
  (Route.bc (Route.split 3 9 2 2 0 0 1 1 3 3 12 (Route.bc (Route.ab part645)) (Route.bc (Route.ab part645))))
private theorem part647 : Route 3 7 9 3 7 9 6 :=
  (Route.split 3 7 4 5 1 2 4 3 4 5 6 (Route.bc part303) (Route.bc part618))
private theorem part648 : Route 3 9 11 3 9 12 9 :=
  (Route.split 3 9 4 7 0 3 2 7 6 6 9 (Route.bc part646) (Route.bc part647))
private theorem part649 : Route 2 3 11 0 15 1 3 :=
  (Route.split 2 3 5 6 0 0 6 9 1 0 3 part525 part600)
private theorem part650 : Route 3 4 11 0 2 15 6 :=
  (Route.bc (Route.split 3 11 2 2 0 0 1 1 3 3 15 (Route.bc (Route.ab part649)) (Route.bc (Route.ab part649))))
private theorem part651 : Route 3 4 11 3 1 12 3 :=
  (Route.split 3 4 5 6 2 1 0 1 5 7 3 part543 part536)
private theorem part652 : Route 3 6 11 3 2 12 6 :=
  (Route.bc (Route.split 3 11 2 4 0 3 1 1 3 3 12 (Route.bc (Route.ab part649)) (Route.bc part651)))
private theorem part653 : Route 3 10 11 3 4 12 12 :=
  (Route.bc (Route.split 3 11 4 6 0 3 2 2 6 6 12 (Route.bc part650) (Route.bc part652)))
private theorem part654 : Route 3 11 19 6 13 21 9 :=
  (Route.split 3 11 9 10 3 3 9 4 9 12 9 (Route.bc part648) (Route.bc part653))
private theorem part655 : Route 5 11 19 10 9 35 15 :=
  (Route.ab (Route.bc (Route.split 11 19 2 3 4 6 14 21 6 9 9 (Route.bc (Route.ab part644)) (Route.bc (Route.ab part654)))))
private theorem part656 : Route 2 2 11 0 2 9 2 :=
  (Route.split 2 2 5 6 0 0 1 1 4 5 2 part227 part400)
private theorem part657 : Route 2 5 11 1 5 8 4 :=
  (Route.bc (Route.split 2 11 2 3 0 1 2 3 2 2 8 (Route.bc part656) (Route.bc part614)))
private theorem part658 : Route 2 10 11 2 10 7 8 :=
  (Route.bc (Route.split 2 11 5 5 1 1 5 5 4 4 7 (Route.bc part657) (Route.bc part657)))
private theorem part659 : Route 3 10 11 5 7 10 9 :=
  (Route.bc (Route.split 3 11 4 6 2 3 5 2 3 6 10 (Route.bc part599) (Route.bc part652)))
private theorem part660 : Route 5 10 11 7 5 17 17 :=
  (Route.ab (Route.bc (Route.split 10 11 2 3 2 5 7 10 8 9 5 (Route.bc (Route.ab part658)) (Route.bc (Route.ab part659)))))
private theorem part661 : Route 5 11 19 13 11 32 11 :=
  (Route.split 5 11 9 10 6 7 6 5 15 17 11 (Route.bc part632) (Route.bc part660))
private theorem part662 : Route 5 19 22 23 20 26 22 :=
  (Route.split 5 19 11 11 10 13 9 11 15 11 22 (Route.bc part655) (Route.bc part661))
private theorem part663 : Route 2 5 5 1 10 0 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 6 2 2 0 (Route.bc (Route.ab part227)) (Route.bc part368)))
private theorem part664 : Route 4 5 5 2 9 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 0 0 4 4 9 (Route.bc (Route.ab part663)) (Route.bc (Route.ab part663)))))
private theorem part665 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part33 part301)
private theorem part666 : Route 2 5 7 1 15 0 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 6 9 2 2 0 (Route.bc (Route.ab part409)) (Route.bc part665)))
private theorem part667 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part20))))
private theorem part668 : Route 3 3 7 0 3 11 3 :=
  (Route.split 3 3 3 4 0 0 1 2 5 6 3 (Route.bc part667) part251)
private theorem part669 : Route 3 5 7 0 16 3 6 :=
  (Route.bc (Route.split 3 7 2 3 0 0 5 11 3 3 3 (Route.bc (Route.ab part422)) (Route.bc (Route.ab part668))))
private theorem part670 : Route 5 5 7 1 3 15 10 :=
  (Route.bc (Route.split 5 7 2 3 1 0 0 3 4 6 15 (Route.bc (Route.ab part666)) (Route.bc (Route.ab part669))))
private theorem part671 : Route 5 5 11 3 3 23 8 :=
  (Route.split 5 5 4 7 2 1 0 3 8 15 8 (Route.bc (Route.ab part664)) part670)
private theorem part672 : Route 5 10 11 6 6 20 16 :=
  (Route.bc (Route.split 5 11 5 5 3 3 3 3 8 8 20 (Route.bc part671) (Route.bc part671)))
private theorem part673 : Route 4 5 7 2 14 0 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 0 0 4 4 14 (Route.bc (Route.ab part666)) (Route.bc (Route.ab part666)))))
private theorem part674 : Route 5 7 7 2 3 14 14 :=
  (Route.split 5 7 2 5 1 1 0 3 4 10 14 (Route.bc (Route.ab part666)) (Route.bc part670))
private theorem part675 : Route 5 7 11 4 3 22 12 :=
  (Route.split 5 7 4 7 2 2 0 3 8 14 12 (Route.bc (Route.ab part673)) part674)
private theorem part676 : Route 5 11 12 7 6 20 19 :=
  (Route.split 5 11 5 7 3 4 3 3 8 12 19 (Route.bc part671) (Route.bc part675))
private theorem part677 : Route 5 11 22 13 12 36 13 :=
  (Route.split 5 11 10 12 6 7 6 6 16 20 13 (Route.bc part672) part676)
private theorem part678 : Route 5 22 22 26 24 23 26 :=
  (Route.bc (Route.split 5 22 11 11 13 13 12 12 13 13 23 (Route.bc part677) (Route.bc part677)))
private theorem part679 : Route 5 22 41 49 44 48 0 :=
  (Route.split 5 22 19 22 23 26 20 24 22 26 0 (Route.bc part662) (Route.bc part678))
private theorem part680 : Route 2 5 6 1 3 4 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 1 2 2 2 4 (Route.bc part400) (Route.bc part399)))
private theorem part681 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part400) (Route.bc part401)))
private theorem part682 : Route 2 6 11 2 6 9 3 :=
  (Route.split 2 6 5 6 1 1 3 3 4 5 3 (Route.bc part680) (Route.bc part681))
private theorem part683 : Route 3 6 11 2 6 13 6 :=
  (Route.split 3 6 4 7 1 1 1 5 5 8 6 (Route.bc part536) part403)
private theorem part684 : Route 5 6 11 4 4 22 9 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 2 2 9 13 3 6 4 (Route.bc (Route.ab part682)) (Route.bc (Route.ab part683)))))
private theorem part685 : Route 5 11 11 7 7 17 19 :=
  (Route.split 5 11 5 6 3 4 3 4 8 9 19 (Route.bc part671) (Route.bc part684))
private theorem part686 : Route 5 11 20 13 13 34 11 :=
  (Route.split 5 11 9 11 6 7 6 7 15 19 11 (Route.bc part632) (Route.bc part685))
private theorem part687 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part226)) part19)
private theorem part688 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part687) (Route.bc part687)))
private theorem part689 : Route 2 5 9 1 20 0 4 :=
  (Route.split 2 5 4 5 0 1 10 10 0 0 4 (Route.bc part688) part663)
private theorem part690 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part20)) (Route.bc part667))
private theorem part691 : Route 3 3 9 0 4 14 3 :=
  (Route.split 3 3 4 5 0 0 2 2 6 8 3 part251 part690)
private theorem part692 : Route 3 5 9 1 20 3 5 :=
  (Route.bc (Route.split 3 9 2 3 1 0 6 14 2 3 3 (Route.bc (Route.ab part522)) (Route.bc (Route.ab part691))))
private theorem part693 : Route 5 5 9 2 3 19 9 :=
  (Route.bc (Route.split 5 9 2 3 1 1 0 3 4 5 19 (Route.bc (Route.ab part689)) (Route.bc (Route.ab part692))))
private theorem part694 : Route 5 5 20 5 6 42 6 :=
  (Route.split 5 5 9 11 2 3 3 3 19 23 6 part693 part671)
private theorem part695 : Route 2 6 10 1 5 9 4 :=
  (Route.split 2 6 4 6 0 1 2 3 4 5 4 (Route.bc part570) (Route.bc part681))
private theorem part696 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part16 part448)
private theorem part697 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 0 2 3 9 (Route.bc (Route.ab part696)) (Route.bc (Route.ab part600))))
private theorem part698 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part600)) (Route.bc part697))
private theorem part699 : Route 3 6 10 1 5 13 7 :=
  (Route.split 3 6 4 6 1 0 3 2 4 9 7 (Route.bc part589) (Route.bc part698))
private theorem part700 : Route 5 6 10 2 4 22 11 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 1 1 9 13 4 7 4 (Route.bc (Route.ab part695)) (Route.bc (Route.ab part699)))))
private theorem part701 : Route 2 3 10 1 3 7 2 :=
  (Route.split 2 3 5 5 1 0 0 3 4 3 2 part612 part365)
private theorem part702 : Route 2 6 10 2 6 6 4 :=
  (Route.bc (Route.split 2 10 3 3 1 1 3 3 2 2 6 (Route.bc part701) (Route.bc part701)))
private theorem part703 : Route 2 3 10 1 14 3 1 :=
  (Route.split 2 3 5 5 0 1 7 7 2 1 1 part309 part469)
private theorem part704 : Route 3 4 10 1 3 14 4 :=
  (Route.split 3 4 4 6 1 0 1 2 5 9 4 (Route.bc part443) part697)
private theorem part705 : Route 3 6 10 2 6 13 5 :=
  (Route.bc (Route.split 3 10 2 4 1 1 3 3 1 4 13 (Route.bc (Route.ab part703)) (Route.bc part704)))
private theorem part706 : Route 5 6 10 4 4 19 9 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 2 2 6 13 4 5 4 (Route.bc (Route.ab part702)) (Route.bc (Route.ab part705)))))
private theorem part707 : Route 5 6 20 6 8 41 7 :=
  (Route.split 5 6 10 10 2 4 4 4 22 19 7 part700 part706)
private theorem part708 : Route 5 11 20 11 14 36 13 :=
  (Route.bc (Route.split 5 20 5 6 5 6 6 8 6 7 36 (Route.bc part694) (Route.bc part707)))
private theorem part709 : Route 5 20 22 24 27 24 23 :=
  (Route.split 5 20 11 11 13 11 13 14 11 13 23 (Route.bc part686) (Route.bc part708))
private theorem part710 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part536))))
private theorem part711 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 2 1 4 5 3 (Route.bc part43) (Route.bc part667))
private theorem part712 : Route 3 5 6 0 13 3 6 :=
  (Route.bc (Route.split 3 6 2 3 0 0 4 9 3 3 3 (Route.bc (Route.ab part613)) (Route.bc (Route.ab part711))))
private theorem part713 : Route 5 6 7 1 4 15 12 :=
  (Route.split 5 6 3 4 0 1 3 1 6 9 12 (Route.bc (Route.ab part712)) (Route.bc (Route.ab part710)))
private theorem part714 : Route 5 6 11 2 5 24 11 :=
  (Route.split 5 6 4 7 1 1 1 4 9 15 11 (Route.bc (Route.ab part710)) part713)
private theorem part715 : Route 5 11 11 5 8 19 21 :=
  (Route.split 5 11 5 6 3 2 3 5 8 11 21 (Route.bc part671) (Route.bc part714))
private theorem part716 : Route 5 11 21 12 13 38 12 :=
  (Route.split 5 11 10 11 7 5 5 8 17 21 12 (Route.bc part660) (Route.bc part715))
private theorem part717 : Route 5 21 22 24 26 24 26 :=
  (Route.split 5 21 11 11 12 12 13 13 12 12 26 (Route.bc part716) (Route.bc part716))
private theorem part718 : Route 5 22 41 48 53 49 0 :=
  (Route.split 5 22 20 21 24 24 27 26 23 26 0 (Route.bc part709) (Route.bc part717))
private theorem part719 : Route 5 41 44 97 97 0 0 :=
  (Route.split 5 41 22 22 49 48 44 53 0 0 0 (Route.bc part679) (Route.bc part718))
private theorem part720 : Route 10 41 44 194 0 0 0 :=
  (Route.ab (Route.bc (Route.split 41 44 5 5 97 97 0 0 0 0 0 (Route.bc (Route.ab part719)) (Route.bc (Route.ab part719)))))
theorem route_10_41_44 : Route 10 41 44 194 0 0 0 := part720
private theorem part721 : Route 5 11 19 11 9 32 15 :=
  (Route.split 5 11 7 12 4 7 3 6 12 20 15 (Route.bc part675) part676)
private theorem part722 : Route 5 9 11 5 7 20 15 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 2 3 8 12 6 9 7 (Route.bc (Route.ab part631)) (Route.bc (Route.ab part648)))))
private theorem part723 : Route 3 4 11 1 4 15 4 :=
  (Route.split 3 4 5 6 1 0 2 2 6 9 4 part369 part697)
private theorem part724 : Route 4 5 11 2 23 3 7 :=
  (Route.bc (Route.split 4 11 2 3 1 1 8 15 3 4 3 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part723))))
private theorem part725 : Route 2 5 11 0 25 1 5 :=
  (Route.bc (Route.split 2 11 2 3 0 0 10 15 2 3 1 (Route.bc (Route.ab part640)) (Route.bc part649)))
private theorem part726 : Route 5 6 11 2 4 23 12 :=
  (Route.bc (Route.split 5 11 2 4 0 2 1 3 5 7 23 (Route.bc (Route.ab part725)) (Route.bc (Route.ab part724))))
private theorem part727 : Route 5 10 11 4 7 21 19 :=
  (Route.bc (Route.split 5 11 4 6 2 2 3 4 7 12 21 (Route.bc (Route.ab part724)) (Route.bc part726)))
private theorem part728 : Route 5 11 19 9 14 34 16 :=
  (Route.split 5 11 9 10 5 4 7 7 15 19 16 (Route.bc part722) (Route.bc part727))
private theorem part729 : Route 5 19 22 20 23 31 23 :=
  (Route.split 5 19 11 11 11 9 9 14 15 16 23 (Route.bc part721) (Route.bc part728))
private theorem part730 : Route 5 7 9 3 3 18 13 :=
  (Route.split 5 7 4 5 2 1 0 3 8 10 13 (Route.bc (Route.ab part673)) (Route.bc part670))
private theorem part731 : Route 5 9 12 5 6 22 16 :=
  (Route.split 5 9 5 7 2 3 3 3 9 13 16 (Route.bc part693) (Route.bc part730))
private theorem part732 : Route 4 5 12 3 24 3 6 :=
  (Route.split 4 5 4 8 1 2 8 16 1 2 6 (Route.bc part444) part479)
private theorem part733 : Route 3 6 6 0 4 7 9 :=
  (Route.split 3 6 2 4 0 0 2 2 2 5 9 (Route.bc (Route.ab part696)) (Route.bc part697))
private theorem part734 : Route 5 6 6 1 3 12 13 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 1 0 5 7 4 9 3 (Route.bc (Route.ab (Route.bc part681))) (Route.bc (Route.ab part733)))))
private theorem part735 : Route 2 6 6 0 6 4 6 :=
  (Route.bc (Route.split 2 6 3 3 0 0 3 3 3 3 4 (Route.bc part613) (Route.bc part613)))
private theorem part736 : Route 3 4 6 2 2 5 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 1 2 2 5 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part198))))
private theorem part737 : Route 3 6 6 3 3 4 6 :=
  (Route.bc (Route.split 3 6 2 4 1 2 1 2 2 4 4 (Route.bc (Route.ab part198)) (Route.bc part736)))
private theorem part738 : Route 5 6 6 3 3 10 10 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 0 3 6 4 4 6 3 (Route.bc (Route.ab (Route.bc part735))) (Route.bc (Route.ab part737)))))
private theorem part739 : Route 5 6 12 4 6 23 9 :=
  (Route.split 5 6 6 6 1 3 3 3 13 10 9 (Route.bc part734) part738)
private theorem part740 : Route 5 10 12 7 9 20 15 :=
  (Route.bc (Route.split 5 12 4 6 3 4 3 6 6 9 20 (Route.bc (Route.ab part732)) (Route.bc part739)))
private theorem part741 : Route 5 12 19 12 15 31 15 :=
  (Route.split 5 12 9 10 5 7 6 9 16 15 15 (Route.bc part731) (Route.bc part740))
private theorem part742 : Route 5 19 23 23 24 30 20 :=
  (Route.split 5 19 11 12 11 12 9 15 15 15 20 (Route.bc part721) (Route.bc part741))
private theorem part743 : Route 5 19 45 43 47 61 0 :=
  (Route.split 5 19 22 23 20 23 23 24 31 30 0 part729 part742)
private theorem part744 : Route 2 4 11 0 4 9 4 :=
  (Route.bc (Route.split 2 11 2 2 0 0 2 2 2 2 9 (Route.bc part656) (Route.bc part656)))
private theorem part745 : Route 2 3 11 0 3 9 3 :=
  (Route.split 2 3 5 6 0 0 0 3 5 4 3 part540 part613)
private theorem part746 : Route 2 5 11 0 5 9 5 :=
  (Route.bc (Route.split 2 11 2 3 0 0 2 3 2 3 9 (Route.bc part656) (Route.bc part745)))
private theorem part747 : Route 2 9 11 0 9 9 9 :=
  (Route.bc (Route.split 2 11 4 5 0 0 4 5 4 5 9 (Route.bc part744) (Route.bc part746)))
private theorem part748 : Route 3 5 11 4 3 11 3 :=
  (Route.split 3 5 4 7 2 2 0 3 4 7 3 (Route.bc part543) part618)
private theorem part749 : Route 3 9 11 4 5 11 9 :=
  (Route.bc (Route.split 3 11 4 5 0 4 2 3 6 3 11 (Route.bc part650) (Route.bc part748)))
private theorem part750 : Route 5 9 11 4 5 20 18 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 0 4 9 11 9 9 5 (Route.bc (Route.ab part747)) (Route.bc (Route.ab part749)))))
private theorem part751 : Route 5 9 22 11 10 36 11 :=
  (Route.split 5 9 11 11 7 4 5 5 16 20 11 part621 part750)
private theorem part752 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 2 3 0 1 2 3 1 0 2 (Route.bc part112) part33)
private theorem part753 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 1 2 3 5 (Route.bc (Route.ab part752)) (Route.bc (Route.ab part525))))
private theorem part754 : Route 3 4 11 2 3 12 4 :=
  (Route.split 3 4 5 6 1 1 2 1 5 7 4 part753 part536)
private theorem part755 : Route 4 5 11 3 20 2 7 :=
  (Route.bc (Route.split 4 11 2 3 1 2 8 12 3 4 2 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part754))))
private theorem part756 : Route 2 6 11 1 6 8 5 :=
  (Route.bc (Route.split 2 11 3 3 1 0 3 3 2 3 8 (Route.bc part614) (Route.bc part745)))
private theorem part757 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))
private theorem part758 : Route 3 4 5 3 1 3 3 :=
  (Route.split 3 4 2 3 1 2 1 0 1 2 3 (Route.bc (Route.ab part250)) (Route.bc part757))
private theorem part759 : Route 3 5 6 3 2 6 3 :=
  (Route.split 3 5 2 4 0 3 1 1 3 3 3 (Route.bc (Route.ab part525)) (Route.bc part758))
private theorem part760 : Route 3 6 11 3 4 11 6 :=
  (Route.split 3 6 5 6 3 0 2 2 3 8 6 (Route.bc part759) part698)
private theorem part761 : Route 5 6 11 4 3 19 11 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 1 3 8 11 5 6 3 (Route.bc (Route.ab part756)) (Route.bc (Route.ab part760)))))
private theorem part762 : Route 5 10 11 7 5 16 18 :=
  (Route.bc (Route.split 5 11 4 6 3 4 2 3 7 11 16 (Route.bc (Route.ab part755)) (Route.bc part761)))
private theorem part763 : Route 4 5 11 3 21 1 7 :=
  (Route.split 4 5 5 6 2 1 9 12 0 1 7 part664 part710)
private theorem part764 : Route 2 5 6 1 0 5 4 :=
  (Route.split 2 5 3 3 1 0 0 0 2 3 4 (Route.bc part612) (Route.bc part540))
private theorem part765 : Route 2 6 11 2 3 8 4 :=
  (Route.split 2 6 5 6 1 1 0 3 4 4 4 (Route.bc part764) part681)
private theorem part766 : Route 3 5 6 0 3 9 6 :=
  (Route.split 3 5 2 4 0 0 1 2 3 6 6 (Route.bc (Route.ab part525)) (Route.bc part526))
private theorem part767 : Route 3 6 11 0 5 14 9 :=
  (Route.split 3 6 5 6 0 0 3 2 6 8 9 (Route.bc part766) part698)
private theorem part768 : Route 5 6 11 2 3 22 13 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 2 0 8 14 4 9 3 (Route.bc (Route.ab part765)) (Route.bc (Route.ab part767)))))
private theorem part769 : Route 5 10 11 5 4 19 20 :=
  (Route.bc (Route.split 5 11 4 6 3 2 1 3 7 13 19 (Route.bc (Route.ab part763)) (Route.bc part768)))
private theorem part770 : Route 5 10 22 12 9 35 13 :=
  (Route.split 5 10 11 11 7 5 5 4 16 19 13 part762 part769)
private theorem part771 : Route 5 19 22 23 19 24 24 :=
  (Route.bc (Route.split 5 22 9 10 11 12 10 9 11 13 24 (Route.bc part751) (Route.bc part770)))
private theorem part772 : Route 4 5 11 1 22 3 9 :=
  (Route.bc (Route.split 4 11 2 3 0 1 9 13 4 5 3 (Route.bc (Route.ab part744)) (Route.bc (Route.ab part617))))
private theorem part773 : Route 5 10 11 5 6 18 20 :=
  (Route.bc (Route.split 5 11 4 6 1 4 3 3 9 11 18 (Route.bc (Route.ab part772)) (Route.bc part761)))
private theorem part774 : Route 5 11 19 12 11 35 11 :=
  (Route.split 5 11 9 10 7 5 5 6 15 20 11 (Route.bc part621) (Route.bc part773))
private theorem part775 : Route 2 6 8 1 4 7 4 :=
  (Route.split 2 6 4 4 0 1 2 2 4 3 4 (Route.bc part570) (Route.bc part401))
private theorem part776 : Route 2 8 12 2 8 8 6 :=
  (Route.split 2 8 6 6 1 1 4 4 4 4 6 (Route.bc part775) (Route.bc part775))
private theorem part777 : Route 3 6 8 2 2 10 6 :=
  (Route.split 3 6 4 4 1 1 1 1 5 5 6 (Route.bc part536) (Route.bc part536))
private theorem part778 : Route 3 6 8 1 5 11 6 :=
  (Route.split 3 6 2 6 1 0 1 4 2 9 6 (Route.bc (Route.ab part198)) (Route.bc part733))
private theorem part779 : Route 3 8 12 3 7 12 9 :=
  (Route.split 3 8 6 6 2 1 2 5 6 6 9 (Route.bc part777) (Route.bc part778))
private theorem part780 : Route 5 8 12 5 5 20 15 :=
  (Route.ab (Route.bc (Route.split 8 12 2 3 2 3 8 12 6 9 5 (Route.bc (Route.ab part776)) (Route.bc (Route.ab part779)))))
private theorem part781 : Route 2 2 12 1 2 9 1 :=
  (Route.split 2 2 6 6 1 0 1 1 4 5 1 part380 part400)
private theorem part782 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 1 0 0 0 2 3 2 part185 part421)
private theorem part783 : Route 2 3 12 1 3 9 2 :=
  (Route.split 2 3 6 6 1 0 0 3 5 4 2 part782 part613)
private theorem part784 : Route 2 5 12 2 5 8 3 :=
  (Route.bc (Route.split 2 12 2 3 1 1 2 3 1 2 8 (Route.bc part781) (Route.bc part783)))
private theorem part785 : Route 2 6 12 2 6 8 4 :=
  (Route.split 2 6 6 6 1 1 3 3 4 4 4 part681 part681)
private theorem part786 : Route 2 11 12 4 11 6 7 :=
  (Route.bc (Route.split 2 12 5 6 2 2 5 6 3 4 6 (Route.bc part784) (Route.bc part785)))
private theorem part787 : Route 3 8 11 2 8 14 8 :=
  (Route.bc (Route.split 3 11 4 4 1 1 4 4 4 4 14 (Route.bc part723) (Route.bc part723)))
private theorem part788 : Route 3 11 12 3 12 12 13 :=
  (Route.split 3 11 4 8 1 2 4 8 4 8 13 (Route.bc part723) (Route.bc part787))
private theorem part789 : Route 5 11 12 7 8 18 20 :=
  (Route.ab (Route.bc (Route.split 11 12 2 3 4 3 6 12 7 13 8 (Route.bc (Route.ab part786)) (Route.bc (Route.ab part788)))))
private theorem part790 : Route 5 12 19 12 13 35 13 :=
  (Route.split 5 12 8 11 5 7 5 8 15 20 13 (Route.bc part780) (Route.bc part789))
private theorem part791 : Route 5 19 23 24 24 24 23 :=
  (Route.split 5 19 11 12 12 12 11 13 11 13 23 (Route.bc part774) (Route.bc part790))
private theorem part792 : Route 5 19 45 47 43 48 0 :=
  (Route.split 5 19 22 23 23 24 19 24 24 24 0 part771 part791)
private theorem part793 : Route 10 19 45 90 0 109 0 :=
  (Route.ab (Route.bc (Route.split 19 45 5 5 43 47 61 48 0 0 0 (Route.bc (Route.ab part743)) (Route.bc (Route.ab part792)))))
private theorem part794 : Route 2 6 11 2 6 7 4 :=
  (Route.bc (Route.split 2 11 3 3 1 1 3 3 2 2 7 (Route.bc part614) (Route.bc part614)))
private theorem part795 : Route 5 6 11 4 4 20 10 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 2 2 7 13 4 6 4 (Route.bc (Route.ab part794)) (Route.bc (Route.ab part683)))))
private theorem part796 : Route 5 11 12 8 8 20 16 :=
  (Route.split 5 11 6 6 4 4 4 4 10 10 16 (Route.bc part795) (Route.bc part795))
private theorem part797 : Route 2 6 11 1 6 10 4 :=
  (Route.split 2 6 5 6 1 0 3 3 4 6 4 (Route.bc part680) (Route.bc part571))
private theorem part798 : Route 5 6 11 4 3 21 10 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 1 3 10 11 4 6 3 (Route.bc (Route.ab part797)) (Route.bc (Route.ab part760)))))
private theorem part799 : Route 5 11 12 6 7 22 19 :=
  (Route.split 5 11 6 6 4 2 3 4 10 12 19 (Route.bc part798) (Route.bc part726))
private theorem part800 : Route 5 12 22 14 15 35 14 :=
  (Route.split 5 12 11 11 8 6 8 7 16 19 14 (Route.bc part796) (Route.bc part799))
private theorem part801 : Route 5 22 23 27 27 27 22 :=
  (Route.split 5 22 11 12 13 14 12 15 13 14 22 (Route.bc part677) (Route.bc part800))
private theorem part802 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part688) (Route.bc part688))
private theorem part803 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part3 part10)
private theorem part804 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part803)) (Route.bc (Route.ab part803))))
private theorem part805 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part804)) (Route.bc (Route.ab part804))))
private theorem part806 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part805)) (Route.bc (Route.ab part805))))
private theorem part807 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 1 0 7 12 1 0 3 (Route.bc part75) (Route.bc part806))
private theorem part808 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part802)) (Route.bc (Route.ab part807)))))
private theorem part809 : Route 4 5 12 2 27 2 7 :=
  (Route.split 4 5 4 8 1 1 8 19 1 1 7 (Route.bc part444) part808)
private theorem part810 : Route 2 6 12 2 6 10 3 :=
  (Route.split 2 6 6 6 1 1 3 3 5 5 3 (Route.bc part681) (Route.bc part681))
private theorem part811 : Route 3 6 12 3 5 14 5 :=
  (Route.split 3 6 4 8 1 2 1 4 5 9 5 (Route.bc part536) part627)
private theorem part812 : Route 5 6 12 5 3 24 8 :=
  (Route.ab (Route.bc (Route.split 6 12 2 3 2 3 10 14 3 5 3 (Route.bc (Route.ab part810)) (Route.bc (Route.ab part811)))))
private theorem part813 : Route 5 10 12 7 5 22 15 :=
  (Route.bc (Route.split 5 12 4 6 2 5 2 3 7 8 22 (Route.bc (Route.ab part809)) (Route.bc part812)))
private theorem part814 : Route 5 10 23 13 11 42 9 :=
  (Route.split 5 10 11 12 6 7 6 5 20 22 9 part672 part813)
private theorem part815 : Route 5 6 23 7 8 48 6 :=
  (Route.split 5 6 11 12 2 5 5 3 24 24 6 part714 part812)
private theorem part816 : Route 5 12 23 14 16 41 12 :=
  (Route.bc (Route.split 5 23 6 6 7 7 8 8 6 6 41 (Route.bc part815) (Route.bc part815)))
private theorem part817 : Route 5 22 23 27 27 28 21 :=
  (Route.bc (Route.split 5 23 10 12 13 14 11 16 9 12 28 (Route.bc part814) (Route.bc part816)))
private theorem part818 : Route 10 22 23 54 0 55 43 :=
  (Route.ab (Route.bc (Route.split 22 23 5 5 27 27 27 28 22 21 0 (Route.bc (Route.ab part801)) (Route.bc (Route.ab part817)))))
private theorem part819 : Route 5 5 11 3 3 21 9 :=
  (Route.ab (Route.bc (Route.split 5 11 2 3 1 2 8 13 4 5 3 (Route.bc (Route.ab part657)) (Route.bc (Route.ab part605)))))
private theorem part820 : Route 5 11 11 5 6 19 22 :=
  (Route.bc (Route.split 5 11 5 6 3 2 3 3 9 13 19 (Route.bc part819) (Route.bc part768)))
private theorem part821 : Route 5 5 12 4 3 22 8 :=
  (Route.split 5 5 4 8 1 3 1 2 8 14 8 (Route.bc (Route.ab part471)) part587)
private theorem part822 : Route 2 2 12 0 2 10 2 :=
  (Route.split 2 2 6 6 0 0 1 1 5 5 2 part400 part400)
private theorem part823 : Route 2 3 12 1 15 1 2 :=
  (Route.split 2 3 6 6 0 1 9 6 0 1 2 part600 part198)
private theorem part824 : Route 2 5 12 1 25 1 4 :=
  (Route.bc (Route.split 2 12 2 3 0 1 10 15 2 2 1 (Route.bc (Route.ab part822)) (Route.bc part823)))
private theorem part825 : Route 4 5 12 2 24 2 8 :=
  (Route.split 4 5 6 6 1 1 12 12 1 1 8 part710 part710)
private theorem part826 : Route 5 6 12 3 3 23 12 :=
  (Route.bc (Route.split 5 12 2 4 1 2 1 2 4 8 23 (Route.bc (Route.ab part824)) (Route.bc (Route.ab part825))))
private theorem part827 : Route 5 11 12 7 6 19 20 :=
  (Route.bc (Route.split 5 12 5 6 4 3 3 3 8 12 19 (Route.bc part821) (Route.bc part826)))
private theorem part828 : Route 5 11 23 12 12 38 15 :=
  (Route.split 5 11 11 12 5 7 6 6 19 19 15 part820 part827)
private theorem part829 : Route 2 4 5 0 10 4 1 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 4 0 1 4 (Route.bc (Route.ab part805)) (Route.bc part139)))
private theorem part830 : Route 4 4 5 0 9 10 1 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 5 1 0 10 (Route.bc (Route.ab part829)) (Route.bc (Route.ab part688))))
private theorem part831 : Route 4 5 6 0 14 1 10 :=
  (Route.split 4 5 2 4 0 0 5 9 0 1 10 (Route.bc (Route.ab part688)) (Route.bc part830))
private theorem part832 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part56 part248)
private theorem part833 : Route 2 5 7 0 16 2 4 :=
  (Route.bc (Route.split 2 7 2 3 0 0 5 11 2 2 2 (Route.bc (Route.ab part832)) (Route.bc part553)))
private theorem part834 : Route 4 5 7 1 15 2 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 1 2 0 4 4 15 (Route.bc (Route.ab part833)) (Route.bc (Route.ab part666)))))
private theorem part835 : Route 5 6 7 2 2 14 12 :=
  (Route.bc (Route.split 5 7 2 4 1 1 0 2 4 8 14 (Route.bc (Route.ab part666)) (Route.bc (Route.ab part834))))
private theorem part836 : Route 5 6 11 2 3 24 12 :=
  (Route.split 5 6 4 7 0 2 1 2 10 14 12 (Route.bc (Route.ab part831)) part835)
private theorem part837 : Route 5 11 11 5 6 20 21 :=
  (Route.split 5 11 5 6 3 2 3 3 8 12 21 (Route.bc part671) (Route.bc part836))
private theorem part838 : Route 5 11 23 12 12 40 14 :=
  (Route.split 5 11 11 12 5 7 6 6 20 20 14 part837 part676)
private theorem part839 : Route 10 11 23 24 0 78 29 :=
  (Route.ab (Route.bc (Route.split 11 23 5 5 12 12 38 40 15 14 0 (Route.bc (Route.ab part828)) (Route.bc (Route.ab part838)))))
private theorem part840 : Route 5 6 12 5 3 22 9 :=
  (Route.ab (Route.bc (Route.split 6 12 2 3 2 3 8 14 4 5 3 (Route.bc (Route.ab part785)) (Route.bc (Route.ab part811)))))
private theorem part841 : Route 5 12 12 9 9 18 18 :=
  (Route.split 5 12 6 6 5 4 3 6 9 9 18 (Route.bc part840) (Route.bc part739))
private theorem part842 : Route 5 12 23 16 15 37 11 :=
  (Route.split 5 12 11 12 7 9 6 9 19 18 11 (Route.bc part676) part841)
private theorem part843 : Route 3 3 6 0 4 8 3 :=
  (Route.split 3 3 3 3 0 0 2 2 4 4 3 (Route.bc part43) (Route.bc part43))
private theorem part844 : Route 3 5 6 1 11 3 5 :=
  (Route.bc (Route.split 3 6 2 3 1 0 3 8 2 3 3 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part843))))
private theorem part845 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part56)) (Route.bc part33))
private theorem part846 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part845)))))
private theorem part847 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part98)))))
private theorem part848 : Route 3 3 5 0 6 9 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 0 3 6 0 0 6 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part847)))))
private theorem part849 : Route 3 5 6 1 16 0 5 :=
  (Route.split 3 5 3 3 1 0 7 9 0 0 5 (Route.bc (Route.ab part846)) (Route.bc (Route.ab part848)))
private theorem part850 : Route 3 5 12 2 27 3 4 :=
  (Route.split 3 5 6 6 1 1 11 16 3 0 4 part844 part849)
private theorem part851 : Route 5 6 12 4 6 25 8 :=
  (Route.bc (Route.split 5 12 3 3 2 2 3 3 4 4 25 (Route.bc (Route.ab part850)) (Route.bc (Route.ab part850))))
private theorem part852 : Route 5 7 12 4 5 25 11 :=
  (Route.bc (Route.split 5 12 3 4 2 2 3 2 4 7 25 (Route.bc (Route.ab part850)) (Route.bc (Route.ab part809))))
private theorem part853 : Route 5 12 13 8 11 19 21 :=
  (Route.split 5 12 6 7 4 4 6 5 8 11 21 (Route.bc part851) (Route.bc part852))
private theorem part854 : Route 5 12 23 15 16 34 14 :=
  (Route.split 5 12 10 13 7 8 5 11 15 19 14 (Route.bc part813) part853)
private theorem part855 : Route 10 12 23 31 0 71 25 :=
  (Route.ab (Route.bc (Route.split 12 23 5 5 16 15 37 34 11 14 0 (Route.bc (Route.ab part842)) (Route.bc (Route.ab part854)))))
private theorem part856 : Route 10 23 23 55 0 47 54 :=
  (Route.bc (Route.split 10 23 11 12 24 31 0 0 29 25 47 (Route.bc part839) (Route.bc part855)))
private theorem part857 : Route 10 23 45 109 0 90 0 :=
  (Route.split 10 23 22 23 54 55 0 0 43 47 0 (Route.bc part818) part856)
private theorem part858 : Route 10 42 45 199 0 0 0 :=
  (Route.bc (Route.split 10 45 19 23 90 109 0 0 0 0 0 (Route.bc part793) (Route.bc part857)))
theorem route_10_42_45 : Route 10 42 45 199 0 0 0 := part858
private theorem part859 : Route 5 6 23 7 7 45 7 :=
  (Route.split 5 6 11 12 2 5 4 3 23 22 7 part726 part840)
private theorem part860 : Route 2 5 6 0 15 0 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 6 9 2 3 0 (Route.bc (Route.ab part639)) (Route.bc part600)))
private theorem part861 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part448 part12)
private theorem part862 : Route 2 5 6 2 13 0 2 :=
  (Route.bc (Route.split 2 6 2 3 1 1 4 9 1 1 0 (Route.bc (Route.ab part380)) (Route.bc part861)))
private theorem part863 : Route 4 5 6 2 13 0 7 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 2 0 0 0 2 5 13 (Route.bc (Route.ab part862)) (Route.bc (Route.ab part860)))))
private theorem part864 : Route 5 6 6 2 0 12 13 :=
  (Route.split 5 6 2 4 0 2 0 0 5 7 13 (Route.bc (Route.ab part860)) (Route.bc (Route.ab part863)))
private theorem part865 : Route 5 6 12 3 3 25 11 :=
  (Route.split 5 6 6 6 2 1 0 3 13 12 11 (Route.bc part864) part734)
private theorem part866 : Route 5 6 14 4 4 28 10 :=
  (Route.split 5 6 7 7 2 2 2 2 14 14 10 part835 part835)
private theorem part867 : Route 5 6 26 7 7 53 7 :=
  (Route.split 5 6 12 14 3 4 3 4 25 28 7 part865 part866)
private theorem part868 : Route 5 6 49 14 14 98 0 :=
  (Route.split 5 6 23 26 7 7 7 7 45 53 0 part859 part867)
private theorem part869 : Route 5 12 49 28 28 84 0 :=
  (Route.bc (Route.split 5 49 6 6 14 14 14 14 0 0 84 (Route.bc part868) (Route.bc part868)))
private theorem part870 : Route 5 24 49 56 56 56 0 :=
  (Route.bc (Route.split 5 49 12 12 28 28 28 28 0 0 56 (Route.bc part869) (Route.bc part869)))
private theorem part871 : Route 10 24 49 112 0 112 0 :=
  (Route.ab (Route.bc (Route.split 24 49 5 5 56 56 56 56 0 0 0 (Route.bc (Route.ab part870)) (Route.bc (Route.ab part870)))))
private theorem part872 : Route 10 48 49 224 0 0 0 :=
  (Route.bc (Route.split 10 49 24 24 112 112 0 0 0 0 0 (Route.bc part871) (Route.bc part871)))
theorem route_10_48_49 : Route 10 48 49 224 0 0 0 := part872
private theorem part873 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part56)) (Route.bc part20))
private theorem part874 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part95))))
private theorem part875 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part873)) (Route.bc (Route.ab part874)))
private theorem part876 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part847)) (Route.bc (Route.ab part846)))
private theorem part877 : Route 5 5 6 2 1 9 12 :=
  (Route.split 5 5 3 3 1 1 0 1 5 4 12 (Route.bc (Route.ab part876)) (Route.bc (Route.ab part875)))
private theorem part878 : Route 5 5 9 3 2 13 11 :=
  (Route.split 5 5 3 6 1 2 1 1 4 9 11 (Route.bc (Route.ab part875)) part877)
private theorem part879 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part448)))
private theorem part880 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 3 3 0 0 1 0 5 6 3 (Route.bc part667) (Route.bc part879))
private theorem part881 : Route 1 3 6 0 3 5 0 :=
  (Route.split 1 3 3 3 0 0 0 3 3 2 0 (Route.bc part420) (Route.bc part15))
private theorem part882 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part56) part187)
private theorem part883 : Route 3 3 6 0 3 11 2 :=
  (Route.ab (Route.bc (Route.split 3 6 1 2 0 0 5 6 0 2 3 (Route.bc (Route.ab part881)) (Route.bc (Route.ab part882)))))
private theorem part884 : Route 3 6 6 0 4 5 11 :=
  (Route.split 3 6 3 3 0 0 1 3 3 2 11 (Route.bc part880) (Route.bc part883))
private theorem part885 : Route 5 6 6 1 3 9 16 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 1 0 4 5 5 11 3 (Route.bc (Route.ab part681)) (Route.bc (Route.ab part884)))))
private theorem part886 : Route 5 6 9 2 3 14 15 :=
  (Route.split 5 6 3 6 1 1 0 3 5 9 15 (Route.bc (Route.ab part849)) part885)
private theorem part887 : Route 5 9 11 5 5 26 11 :=
  (Route.split 5 9 5 6 3 2 2 3 11 15 11 (Route.bc part878) (Route.bc part886))
private theorem part888 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part107)) (Route.bc part846))
private theorem part889 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94)))))
private theorem part890 : Route 3 5 5 1 8 0 8 :=
  (Route.split 3 5 2 3 0 1 4 4 0 0 8 (Route.bc (Route.ab part889)) (Route.bc part874))
private theorem part891 : Route 5 5 6 2 1 15 7 :=
  (Route.split 5 5 3 3 1 1 0 1 8 7 7 (Route.bc (Route.ab part890)) (Route.bc (Route.ab part888)))
private theorem part892 : Route 5 5 9 3 2 22 6 :=
  (Route.split 5 5 3 6 1 2 1 1 7 15 6 (Route.bc (Route.ab part888)) part891)
private theorem part893 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part15)))))
private theorem part894 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part893)) (Route.bc (Route.ab part20)))
private theorem part895 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc part894) (Route.bc part894))
private theorem part896 : Route 4 5 6 0 11 2 11 :=
  (Route.bc (Route.split 4 6 2 3 0 0 5 6 4 7 2 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part895))))
private theorem part897 : Route 5 6 9 2 3 23 9 :=
  (Route.split 5 6 4 5 0 2 2 1 11 12 9 (Route.bc (Route.ab part896)) (Route.bc part877))
private theorem part898 : Route 5 9 11 5 5 15 20 :=
  (Route.split 5 9 5 6 3 2 2 3 6 9 20 (Route.bc part892) (Route.bc part897))
private theorem part899 : Route 9 10 11 10 41 0 31 :=
  (Route.bc (Route.split 9 11 5 5 5 5 26 15 11 20 0 (Route.bc (Route.ab part887)) (Route.bc (Route.ab part898))))
private theorem part900 : Route 2 5 9 0 20 1 5 :=
  (Route.bc (Route.split 2 9 2 3 0 0 8 12 2 3 1 (Route.bc (Route.ab part595)) (Route.bc part645)))
private theorem part901 : Route 2 9 10 1 40 9 0 :=
  (Route.split 2 9 5 5 0 1 20 20 5 4 0 (Route.bc part900) (Route.bc part689))
private theorem part902 : Route 4 9 10 2 39 18 0 :=
  (Route.ab (Route.bc (Route.split 9 10 2 2 1 1 9 9 0 0 39 (Route.bc (Route.ab part901)) (Route.bc (Route.ab part901)))))
private theorem part903 : Route 6 9 10 3 38 27 0 :=
  (Route.ab (Route.bc (Route.split 9 10 2 4 1 2 9 18 0 0 38 (Route.bc (Route.ab part901)) (Route.bc (Route.ab part902)))))
private theorem part904 : Route 2 3 9 0 3 7 3 :=
  (Route.split 2 3 4 5 0 0 0 3 4 3 3 part583 part365)
private theorem part905 : Route 2 7 9 1 7 6 6 :=
  (Route.bc (Route.split 2 9 3 4 0 1 3 4 3 3 6 (Route.bc part904) (Route.bc part521)))
private theorem part906 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part448 part250)
private theorem part907 : Route 3 4 7 2 2 10 2 :=
  (Route.bc (Route.split 3 7 2 2 1 1 1 1 1 1 10 (Route.bc (Route.ab part906)) (Route.bc (Route.ab part906))))
private theorem part908 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part667) part894)
private theorem part909 : Route 3 5 7 1 3 11 4 :=
  (Route.bc (Route.split 3 7 2 3 1 0 1 2 1 3 11 (Route.bc (Route.ab part906)) (Route.bc part908)))
private theorem part910 : Route 3 7 9 3 5 6 9 :=
  (Route.split 3 7 4 5 2 1 2 3 2 4 9 (Route.bc part907) (Route.bc part909))
private theorem part911 : Route 5 7 9 4 4 12 15 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 1 3 6 6 6 9 4 (Route.bc (Route.ab part905)) (Route.bc (Route.ab part910)))))
private theorem part912 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part667 part158)
private theorem part913 : Route 3 5 7 1 11 2 7 :=
  (Route.bc (Route.split 3 7 2 3 0 1 5 6 3 4 2 (Route.bc (Route.ab part422)) (Route.bc (Route.ab part912))))
private theorem part914 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part889))))
private theorem part915 : Route 3 5 7 2 10 0 7 :=
  (Route.split 3 5 3 4 1 1 4 6 0 0 7 (Route.bc part874) (Route.bc part914))
private theorem part916 : Route 5 6 7 3 2 9 14 :=
  (Route.bc (Route.split 5 7 3 3 1 2 2 0 7 7 9 (Route.bc (Route.ab part913)) (Route.bc (Route.ab part915))))
private theorem part917 : Route 5 7 9 4 4 21 8 :=
  (Route.split 5 7 3 6 1 3 2 2 7 14 8 (Route.bc (Route.ab part913)) (Route.bc part916))
private theorem part918 : Route 7 9 10 8 33 23 0 :=
  (Route.split 7 9 5 5 4 4 12 21 15 8 0 (Route.bc (Route.ab part911)) (Route.bc (Route.ab part917)))
private theorem part919 : Route 9 10 13 11 50 0 30 :=
  (Route.split 9 10 6 7 3 8 27 23 0 0 30 (Route.bc (Route.ab part903)) (Route.bc (Route.ab part918)))
private theorem part920 : Route 9 10 24 21 91 0 20 :=
  (Route.split 9 10 11 13 10 11 41 50 0 0 20 part899 part919)
private theorem part921 : Route 5 7 10 3 4 20 13 :=
  (Route.split 5 7 4 6 1 2 2 2 8 12 13 (Route.bc (Route.ab part834)) (Route.bc part835))
private theorem part922 : Route 5 10 11 4 5 22 19 :=
  (Route.split 5 10 4 7 1 3 1 4 9 13 19 (Route.bc (Route.ab part538)) (Route.bc part921))
private theorem part923 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 5 5 1 0 6 6 0 1 2 part368 part525)
private theorem part924 : Route 3 4 10 2 2 11 4 :=
  (Route.bc (Route.split 3 10 2 2 1 1 1 1 2 2 11 (Route.bc (Route.ab part923)) (Route.bc (Route.ab part923))))
private theorem part925 : Route 3 6 10 3 3 10 6 :=
  (Route.bc (Route.split 3 10 2 4 1 2 1 2 2 4 10 (Route.bc (Route.ab part923)) (Route.bc part924)))
private theorem part926 : Route 5 6 10 4 2 19 10 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 1 3 9 10 4 6 2 (Route.bc (Route.ab part695)) (Route.bc (Route.ab part925)))))
private theorem part927 : Route 5 10 13 7 6 23 16 :=
  (Route.split 5 10 6 7 4 3 2 4 10 13 16 (Route.bc part926) (Route.bc part921))
private theorem part928 : Route 5 10 24 11 11 45 12 :=
  (Route.split 5 10 11 13 4 7 5 6 22 23 12 part922 part927)
private theorem part929 : Route 10 10 24 22 0 90 24 :=
  (Route.ab (Route.bc (Route.split 10 24 5 5 11 11 45 45 12 12 0 (Route.bc (Route.ab part928)) (Route.bc (Route.ab part928)))))
private theorem part930 : Route 10 19 24 43 0 69 44 :=
  (Route.bc (Route.split 10 24 9 10 21 22 0 0 20 24 69 (Route.bc (Route.ab part920)) (Route.bc part929)))
private theorem part931 : Route 2 9 12 2 6 10 6 :=
  (Route.split 2 9 6 6 1 1 3 3 5 5 6 (Route.bc part630) (Route.bc part630))
private theorem part932 : Route 3 4 9 3 1 9 3 :=
  (Route.split 3 4 4 5 1 2 1 0 4 5 3 part443 part543)
private theorem part933 : Route 3 8 9 3 3 9 9 :=
  (Route.bc (Route.split 3 9 4 4 3 0 1 2 3 6 9 (Route.bc part932) (Route.bc part646)))
private theorem part934 : Route 3 9 12 3 5 15 9 :=
  (Route.split 3 9 4 8 0 3 2 3 6 9 9 (Route.bc part646) (Route.bc part933))
private theorem part935 : Route 5 9 12 5 3 25 15 :=
  (Route.ab (Route.bc (Route.split 9 12 2 3 2 3 10 15 6 9 3 (Route.bc (Route.ab part931)) (Route.bc (Route.ab part934)))))
private theorem part936 : Route 2 5 10 1 20 1 4 :=
  (Route.bc (Route.split 2 10 2 3 0 1 8 12 2 2 1 (Route.bc (Route.ab part539)) (Route.bc part923)))
private theorem part937 : Route 4 5 10 2 19 2 8 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 1 1 1 1 4 4 19 (Route.bc (Route.ab part936)) (Route.bc (Route.ab part936)))))
private theorem part938 : Route 5 6 10 3 3 18 12 :=
  (Route.bc (Route.split 5 10 2 4 1 2 1 2 4 8 18 (Route.bc (Route.ab part936)) (Route.bc (Route.ab part937))))
private theorem part939 : Route 5 10 12 6 6 24 15 :=
  (Route.split 5 10 6 6 3 3 3 3 12 12 15 (Route.bc part938) (Route.bc part938))
private theorem part940 : Route 5 12 19 11 9 30 19 :=
  (Route.split 5 12 9 10 5 6 3 6 15 15 19 (Route.bc part935) (Route.bc part939))
private theorem part941 : Route 4 5 8 2 18 2 6 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 1 1 1 3 3 18 (Route.bc (Route.ab part807)) (Route.bc (Route.ab part807)))))
private theorem part942 : Route 5 8 8 3 3 14 17 :=
  (Route.split 5 8 4 4 2 1 2 1 6 8 17 (Route.bc (Route.ab part941)) (Route.bc (Route.ab part808)))
private theorem part943 : Route 5 8 13 6 5 26 11 :=
  (Route.split 5 8 5 8 3 3 2 3 9 17 11 (Route.bc part587) (Route.bc part942))
private theorem part944 : Route 2 7 11 1 7 8 6 :=
  (Route.bc (Route.split 2 11 3 4 0 1 3 4 3 3 8 (Route.bc part745) (Route.bc part610)))
private theorem part945 : Route 3 4 7 2 0 8 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 0 0 2 2 8 (Route.bc (Route.ab part665)) (Route.bc (Route.ab part665))))
private theorem part946 : Route 3 7 7 2 4 7 8 :=
  (Route.bc (Route.split 3 7 2 5 0 2 1 3 3 5 7 (Route.bc (Route.ab part302)) (Route.bc part618)))
private theorem part947 : Route 3 7 11 4 4 11 6 :=
  (Route.split 3 7 4 7 2 2 0 4 4 7 6 (Route.bc part945) part946)
private theorem part948 : Route 5 7 11 5 3 19 12 :=
  (Route.ab (Route.bc (Route.split 7 11 2 3 1 4 8 11 6 6 3 (Route.bc (Route.ab part944)) (Route.bc (Route.ab part947)))))
private theorem part949 : Route 5 11 13 7 6 25 17 :=
  (Route.split 5 11 6 7 2 5 3 3 13 12 17 (Route.bc part768) (Route.bc part948))
private theorem part950 : Route 5 13 19 13 11 28 19 :=
  (Route.split 5 13 8 11 6 7 5 6 11 17 19 (Route.bc part943) (Route.bc part949))
private theorem part951 : Route 5 19 25 24 20 38 17 :=
  (Route.split 5 19 12 13 11 13 9 11 19 19 17 (Route.bc part940) (Route.bc part950))
private theorem part952 : Route 2 4 12 0 4 10 4 :=
  (Route.split 2 4 6 6 0 0 2 2 5 5 4 part570 part570)
private theorem part953 : Route 2 3 12 0 3 10 3 :=
  (Route.split 2 3 5 7 0 0 0 3 5 5 3 part540 part422)
private theorem part954 : Route 2 5 12 0 5 10 5 :=
  (Route.bc (Route.split 2 12 2 3 0 0 2 3 2 3 10 (Route.bc part822) (Route.bc part953)))
private theorem part955 : Route 2 9 12 0 9 10 9 :=
  (Route.bc (Route.split 2 12 4 5 0 0 4 5 4 5 10 (Route.bc part952) (Route.bc part954)))
private theorem part956 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 part301 part368)
private theorem part957 : Route 3 4 9 2 0 11 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 0 0 2 2 11 (Route.bc (Route.ab part956)) (Route.bc (Route.ab part956))))
private theorem part958 : Route 3 6 9 3 0 10 6 :=
  (Route.bc (Route.split 3 9 2 4 1 2 0 0 2 4 10 (Route.bc (Route.ab part956)) (Route.bc part957)))
private theorem part959 : Route 3 5 6 2 2 6 5 :=
  (Route.split 3 5 2 4 1 1 0 2 2 4 5 (Route.bc (Route.ab part368)) (Route.bc part369))
private theorem part960 : Route 3 6 9 3 3 10 5 :=
  (Route.split 3 6 4 5 1 2 1 2 5 5 5 (Route.bc part536) (Route.bc part959))
private theorem part961 : Route 3 9 12 6 3 11 7 :=
  (Route.split 3 9 6 6 3 3 0 3 6 5 7 (Route.bc part958) (Route.bc part960))
private theorem part962 : Route 5 9 12 6 3 21 16 :=
  (Route.ab (Route.bc (Route.split 9 12 2 3 0 6 10 11 9 7 3 (Route.bc (Route.ab part955)) (Route.bc (Route.ab part961)))))
private theorem part963 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part73)))
private theorem part964 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part963 part309)
private theorem part965 : Route 2 5 9 0 22 2 4 :=
  (Route.bc (Route.split 2 9 2 3 0 0 7 15 2 2 2 (Route.bc (Route.ab part520)) (Route.bc part964)))
private theorem part966 : Route 5 9 13 4 7 24 18 :=
  (Route.split 5 9 2 11 0 4 2 5 4 20 18 (Route.bc (Route.ab part965)) part750)
private theorem part967 : Route 5 9 25 10 10 45 12 :=
  (Route.split 5 9 12 13 6 4 3 7 21 24 12 part962 part966)
private theorem part968 : Route 2 6 10 1 3 8 5 :=
  (Route.bc (Route.split 2 10 2 4 0 1 1 2 2 3 8 (Route.bc part534) (Route.bc part575)))
private theorem part969 : Route 3 6 10 1 3 14 7 :=
  (Route.split 3 6 4 6 1 0 1 2 5 9 7 (Route.bc part536) (Route.bc part698))
private theorem part970 : Route 5 6 10 2 2 22 12 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 1 1 8 14 5 7 2 (Route.bc (Route.ab part968)) (Route.bc (Route.ab part969)))))
private theorem part971 : Route 5 10 12 4 6 23 20 :=
  (Route.split 5 10 6 6 2 2 2 4 12 11 20 (Route.bc part970) (Route.bc part700))
private theorem part972 : Route 2 5 7 0 15 1 5 :=
  (Route.bc (Route.split 2 7 2 3 0 0 6 9 2 3 1 (Route.bc (Route.ab part409)) (Route.bc part302)))
private theorem part973 : Route 4 5 7 0 15 2 10 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 0 1 1 5 5 15 (Route.bc (Route.ab part972)) (Route.bc (Route.ab part972)))))
private theorem part974 : Route 2 5 6 1 13 1 3 :=
  (Route.bc (Route.split 2 6 2 3 1 0 4 9 1 2 1 (Route.bc (Route.ab part380)) (Route.bc part696)))
private theorem part975 : Route 2 5 6 1 3 5 3 :=
  (Route.split 2 5 2 4 0 1 1 2 2 3 3 (Route.bc part227) (Route.bc part228))
private theorem part976 : Route 5 5 6 3 1 11 8 :=
  (Route.ab (Route.bc (Route.split 5 6 2 3 1 2 5 6 3 5 1 (Route.bc (Route.ab part975)) (Route.bc (Route.ab part959)))))
private theorem part977 : Route 5 6 7 4 2 11 10 :=
  (Route.split 5 6 2 5 1 3 1 1 3 8 10 (Route.bc (Route.ab part974)) (Route.bc part976))
private theorem part978 : Route 5 7 10 4 4 20 11 :=
  (Route.split 5 7 4 6 0 4 2 2 10 10 11 (Route.bc (Route.ab part973)) (Route.bc part977))
private theorem part979 : Route 5 10 13 6 8 22 18 :=
  (Route.split 5 10 6 7 2 4 4 4 11 11 18 (Route.bc part700) (Route.bc part978))
private theorem part980 : Route 5 10 25 10 14 45 14 :=
  (Route.split 5 10 12 13 4 6 6 8 23 22 14 part971 part979)
private theorem part981 : Route 5 19 25 20 24 35 26 :=
  (Route.bc (Route.split 5 25 9 10 10 10 10 14 12 14 35 (Route.bc part967) (Route.bc part980)))
private theorem part982 : Route 10 19 25 44 0 73 43 :=
  (Route.ab (Route.bc (Route.split 19 25 5 5 24 20 38 35 17 26 0 (Route.bc (Route.ab part951)) (Route.bc (Route.ab part981)))))
private theorem part983 : Route 10 19 49 87 0 142 0 :=
  (Route.split 10 19 24 25 43 44 0 0 69 73 0 part930 part982)
private theorem part984 : Route 5 7 12 4 4 24 12 :=
  (Route.split 5 7 6 6 2 2 2 2 12 12 12 (Route.bc part835) (Route.bc part835))
private theorem part985 : Route 3 6 8 0 4 10 9 :=
  (Route.split 3 6 4 4 0 0 2 2 5 5 9 (Route.bc part697) (Route.bc part697))
private theorem part986 : Route 3 6 8 3 3 7 6 :=
  (Route.bc (Route.split 3 8 2 4 1 2 1 2 2 4 7 (Route.bc (Route.ab part556)) (Route.bc part492)))
private theorem part987 : Route 3 8 12 3 7 15 7 :=
  (Route.split 3 8 6 6 0 3 4 3 9 6 7 (Route.bc part985) (Route.bc part986))
private theorem part988 : Route 5 8 12 5 5 23 13 :=
  (Route.ab (Route.bc (Route.split 8 12 2 3 2 3 8 15 6 7 5 (Route.bc (Route.ab part776)) (Route.bc (Route.ab part987)))))
private theorem part989 : Route 5 12 15 9 9 25 19 :=
  (Route.split 5 12 7 8 4 5 4 5 12 13 19 (Route.bc part984) (Route.bc part988))
private theorem part990 : Route 10 12 15 18 0 50 38 :=
  (Route.ab (Route.bc (Route.split 12 15 5 5 9 9 25 25 19 19 0 (Route.bc (Route.ab part989)) (Route.bc (Route.ab part989)))))
private theorem part991 : Route 8 10 12 10 46 0 26 :=
  (Route.bc (Route.split 8 12 5 5 5 5 23 23 13 13 0 (Route.bc (Route.ab part988)) (Route.bc (Route.ab part988))))
private theorem part992 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part400)) (Route.bc (Route.ab part400))))
private theorem part993 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part20) (Route.bc part33))
private theorem part994 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 6 3 1 2 0 (Route.bc part93) (Route.bc part15))
private theorem part995 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part994)) (Route.bc (Route.ab part994)))))
private theorem part996 : Route 2 6 6 1 15 0 5 :=
  (Route.split 2 6 3 3 1 0 6 9 0 0 5 (Route.bc part993) (Route.bc part995))
private theorem part997 : Route 2 6 10 1 25 9 0 :=
  (Route.split 2 6 4 6 0 1 10 15 4 5 0 (Route.bc part992) (Route.bc part996))
private theorem part998 : Route 2 6 10 0 30 10 0 :=
  (Route.split 2 6 5 5 0 0 15 15 5 5 0 (Route.bc part860) (Route.bc part860))
private theorem part999 : Route 2 10 12 1 55 0 9 :=
  (Route.split 2 10 6 6 1 0 25 30 0 0 9 (Route.bc part997) (Route.bc part998))
private theorem part1000 : Route 4 10 12 2 54 0 18 :=
  (Route.ab (Route.bc (Route.split 10 12 2 2 1 1 0 0 9 9 54 (Route.bc (Route.ab part999)) (Route.bc (Route.ab part999)))))
private theorem part1001 : Route 2 4 6 0 3 6 3 :=
  (Route.split 2 4 2 4 0 0 1 2 2 4 3 (Route.bc part248) (Route.bc part442))
private theorem part1002 : Route 4 4 6 1 2 10 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 6 4 3 3 2 (Route.bc (Route.ab part1001)) (Route.bc (Route.ab part401)))))
private theorem part1003 : Route 2 6 6 1 15 1 4 :=
  (Route.bc (Route.split 2 6 3 3 1 0 6 9 2 2 1 (Route.bc part198) (Route.bc part696)))
private theorem part1004 : Route 4 6 6 2 14 1 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 1 0 4 5 14 (Route.bc (Route.ab part1003)) (Route.bc (Route.ab part996)))))
private theorem part1005 : Route 4 6 10 3 24 15 0 :=
  (Route.split 4 6 4 6 1 2 10 14 6 9 0 (Route.bc (Route.ab part1002)) (Route.bc part1004))
private theorem part1006 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part417) (Route.bc part417))
private theorem part1007 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part1006)) part19)
private theorem part1008 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part166) (Route.bc (Route.ab part1007)))
private theorem part1009 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part1007)) part1008)
private theorem part1010 : Route 2 6 10 1 28 8 0 :=
  (Route.split 2 6 4 6 0 1 13 15 3 5 0 (Route.bc part1009) (Route.bc part996))
private theorem part1011 : Route 4 6 10 2 27 16 0 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 1 1 8 8 0 0 27 (Route.bc (Route.ab part1010)) (Route.bc (Route.ab part1010)))))
private theorem part1012 : Route 4 10 12 5 51 0 13 :=
  (Route.split 4 10 6 6 3 2 24 27 0 0 13 (Route.bc part1005) (Route.bc part1011))
private theorem part1013 : Route 8 10 12 7 49 0 31 :=
  (Route.ab (Route.bc (Route.split 10 12 4 4 2 5 0 0 18 13 49 (Route.bc (Route.ab part1000)) (Route.bc (Route.ab part1012)))))
private theorem part1014 : Route 10 12 16 17 0 57 39 :=
  (Route.split 10 12 8 8 10 7 0 0 26 31 39 (Route.bc (Route.ab part991)) (Route.bc (Route.ab part1013)))
private theorem part1015 : Route 10 12 31 35 0 107 21 :=
  (Route.split 10 12 15 16 18 17 0 0 50 57 21 part990 part1014)
private theorem part1016 : Route 10 24 31 70 0 72 42 :=
  (Route.bc (Route.split 10 31 12 12 35 35 0 0 21 21 72 (Route.bc part1015) (Route.bc part1015)))
private theorem part1017 : Route 5 6 7 3 0 13 12 :=
  (Route.bc (Route.split 5 7 2 4 1 2 0 0 4 8 13 (Route.bc (Route.ab part666)) (Route.bc (Route.ab part673))))
private theorem part1018 : Route 5 7 13 5 3 26 11 :=
  (Route.split 5 7 6 7 3 2 0 3 12 14 11 (Route.bc part1017) part674)
private theorem part1019 : Route 5 5 8 2 2 16 10 :=
  (Route.split 5 5 4 4 1 1 1 1 8 8 10 (Route.bc (Route.ab part471)) (Route.bc (Route.ab part471)))
private theorem part1020 : Route 5 8 13 5 5 26 13 :=
  (Route.split 5 8 5 8 2 3 2 3 10 16 13 (Route.bc part1019) (Route.bc part507))
private theorem part1021 : Route 5 13 15 10 8 24 21 :=
  (Route.split 5 13 7 8 5 5 3 5 11 13 21 (Route.bc part1018) (Route.bc part1020))
private theorem part1022 : Route 2 2 13 0 1 12 2 :=
  (Route.split 2 2 6 7 0 0 0 1 6 6 2 part639 part409)
private theorem part1023 : Route 2 2 13 1 1 11 1 :=
  (Route.split 2 2 6 7 0 1 0 1 6 5 1 part639 part170)
private theorem part1024 : Route 2 4 13 1 2 11 3 :=
  (Route.bc (Route.split 2 13 2 2 0 1 1 1 2 1 11 (Route.bc part1022) (Route.bc part1023)))
private theorem part1025 : Route 2 8 13 2 4 10 6 :=
  (Route.bc (Route.split 2 13 4 4 1 1 2 2 3 3 10 (Route.bc part1024) (Route.bc part1024)))
private theorem part1026 : Route 2 6 8 1 3 6 5 :=
  (Route.bc (Route.split 2 8 2 4 0 1 1 2 2 3 6 (Route.bc part489) (Route.bc part490)))
private theorem part1027 : Route 2 3 4 0 2 3 3 :=
  (Route.split 2 3 2 2 0 0 0 2 2 1 3 (Route.bc part129) (Route.bc part112))
private theorem part1028 : Route 2 4 7 0 6 6 3 :=
  (Route.split 2 4 3 4 0 0 2 4 3 3 3 (Route.bc part1027) part484)
private theorem part1029 : Route 2 7 8 1 8 6 5 :=
  (Route.split 2 7 4 4 1 0 2 6 3 3 5 (Route.bc part410) (Route.bc part1028))
private theorem part1030 : Route 2 8 13 2 11 10 5 :=
  (Route.split 2 8 6 7 1 1 3 8 5 5 5 (Route.bc part1026) (Route.bc part1029))
private theorem part1031 : Route 2 13 16 4 15 11 8 :=
  (Route.split 2 13 8 8 2 2 4 11 6 5 8 (Route.bc part1025) (Route.bc part1030))
private theorem part1032 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part302))))
private theorem part1033 : Route 3 6 7 0 3 9 9 :=
  (Route.bc (Route.split 3 7 2 4 0 0 1 2 3 6 9 (Route.bc (Route.ab part302)) (Route.bc part1032)))
private theorem part1034 : Route 3 7 13 2 7 17 7 :=
  (Route.split 3 7 6 7 0 2 3 4 9 8 7 (Route.bc part1033) (Route.bc part946))
private theorem part1035 : Route 3 6 9 0 3 12 9 :=
  (Route.bc (Route.split 3 9 2 4 0 0 1 2 3 6 12 (Route.bc (Route.ab part645)) (Route.bc part646)))
private theorem part1036 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part205) (Route.bc part526))
private theorem part1037 : Route 3 7 9 3 4 9 7 :=
  (Route.split 3 7 4 5 2 1 0 4 4 5 7 (Route.bc part945) (Route.bc part1036))
private theorem part1038 : Route 3 9 13 3 7 16 9 :=
  (Route.split 3 9 6 7 0 3 3 4 9 7 9 (Route.bc part1035) (Route.bc part1037))
private theorem part1039 : Route 3 13 16 5 14 16 14 :=
  (Route.split 3 13 7 9 2 3 7 7 7 9 14 (Route.bc part1034) (Route.bc part1038))
private theorem part1040 : Route 5 13 16 9 10 27 22 :=
  (Route.ab (Route.bc (Route.split 13 16 2 3 4 5 11 16 8 14 10 (Route.bc (Route.ab part1031)) (Route.bc (Route.ab part1039)))))
private theorem part1041 : Route 5 13 31 19 18 51 12 :=
  (Route.split 5 13 15 16 10 9 8 10 24 27 12 part1021 part1040)
private theorem part1042 : Route 5 6 17 4 4 36 10 :=
  (Route.split 5 6 7 10 2 2 2 2 14 22 10 part835 part970)
private theorem part1043 : Route 5 6 31 8 8 64 6 :=
  (Route.split 5 6 14 17 4 4 4 4 28 36 6 part866 part1042)
private theorem part1044 : Route 5 7 15 5 5 30 11 :=
  (Route.split 5 7 6 9 2 3 2 3 12 18 11 (Route.bc part835) part730)
private theorem part1045 : Route 5 7 16 5 6 32 11 :=
  (Route.split 5 7 7 9 2 3 3 3 14 18 11 part674 part730)
private theorem part1046 : Route 5 7 31 10 11 62 6 :=
  (Route.split 5 7 15 16 5 5 5 6 30 32 6 part1044 part1045)
private theorem part1047 : Route 5 13 31 18 19 54 12 :=
  (Route.bc (Route.split 5 31 6 7 8 10 8 11 6 6 54 (Route.bc part1043) (Route.bc part1046)))
private theorem part1048 : Route 10 13 31 37 0 105 24 :=
  (Route.ab (Route.bc (Route.split 13 31 5 5 19 18 51 54 12 12 0 (Route.bc (Route.ab part1041)) (Route.bc (Route.ab part1047)))))
private theorem part1049 : Route 10 25 31 72 0 70 45 :=
  (Route.bc (Route.split 10 31 12 13 35 37 0 0 21 24 70 (Route.bc part1015) (Route.bc part1048)))
private theorem part1050 : Route 10 31 49 142 0 87 0 :=
  (Route.split 10 31 24 25 70 72 0 0 42 45 0 (Route.bc part1016) (Route.bc part1049))
private theorem part1051 : Route 10 49 50 229 0 0 0 :=
  (Route.split 10 49 19 31 87 142 0 0 0 0 0 (Route.bc part983) (Route.bc part1050))
theorem route_10_49_50 : Route 10 49 50 229 0 0 0 := part1051
private theorem part1052 : Route 2 6 7 0 3 6 6 :=
  (Route.bc (Route.split 2 7 2 4 0 0 1 2 2 4 6 (Route.bc part409) (Route.bc part563)))
private theorem part1053 : Route 2 6 14 1 6 11 5 :=
  (Route.split 2 6 7 7 1 0 3 3 5 6 5 part564 part1052)
private theorem part1054 : Route 2 3 7 0 0 7 3 :=
  (Route.split 2 3 3 4 0 0 0 0 3 4 3 part421 part583)
private theorem part1055 : Route 2 3 14 0 3 12 3 :=
  (Route.split 2 3 7 7 0 0 3 0 5 7 3 part422 part1054)
private theorem part1056 : Route 2 4 14 1 4 11 3 :=
  (Route.split 2 4 7 7 0 1 2 2 6 5 3 part563 part410)
private theorem part1057 : Route 2 7 14 1 7 11 6 :=
  (Route.bc (Route.split 2 14 3 4 0 1 3 4 3 3 11 (Route.bc part1055) (Route.bc part1056)))
private theorem part1058 : Route 2 13 14 2 13 10 11 :=
  (Route.bc (Route.split 2 14 6 7 1 1 6 7 5 6 10 (Route.bc part1053) (Route.bc part1057)))
private theorem part1059 : Route 2 3 13 1 18 0 2 :=
  (Route.split 2 3 6 7 0 1 9 9 0 0 2 part600 part665)
private theorem part1060 : Route 3 4 13 2 0 17 4 :=
  (Route.bc (Route.split 3 13 2 2 1 1 0 0 2 2 17 (Route.bc (Route.ab part1059)) (Route.bc (Route.ab part1059))))
private theorem part1061 : Route 3 6 13 3 0 16 6 :=
  (Route.bc (Route.split 3 13 2 4 1 2 0 0 2 4 16 (Route.bc (Route.ab part1059)) (Route.bc part1060)))
private theorem part1062 : Route 3 7 8 3 5 7 7 :=
  (Route.bc (Route.split 3 8 2 5 1 2 1 4 2 5 7 (Route.bc (Route.ab part556)) (Route.bc part460)))
private theorem part1063 : Route 3 8 13 3 9 16 7 :=
  (Route.split 3 8 6 7 0 3 4 5 9 7 7 (Route.bc part985) (Route.bc part1062))
private theorem part1064 : Route 3 13 14 6 9 13 13 :=
  (Route.split 3 13 6 8 3 3 0 9 6 7 13 (Route.bc part1061) (Route.bc part1063))
private theorem part1065 : Route 5 13 14 8 7 23 24 :=
  (Route.ab (Route.bc (Route.split 13 14 2 3 2 6 10 13 11 13 7 (Route.bc (Route.ab part1058)) (Route.bc (Route.ab part1064)))))
private theorem part1066 : Route 5 6 7 0 3 15 15 :=
  (Route.ab (Route.bc (Route.split 6 7 2 3 0 0 6 9 6 9 3 (Route.bc (Route.ab part1052)) (Route.bc (Route.ab part1033)))))
private theorem part1067 : Route 3 3 8 0 4 12 3 :=
  (Route.split 3 3 4 4 0 0 2 2 6 6 3 part251 part251)
private theorem part1068 : Route 3 5 8 1 17 3 5 :=
  (Route.bc (Route.split 3 8 2 3 1 0 5 12 2 3 3 (Route.bc (Route.ab part458)) (Route.bc (Route.ab part1067))))
private theorem part1069 : Route 5 7 8 3 5 15 12 :=
  (Route.bc (Route.split 5 8 3 4 1 2 3 2 5 7 15 (Route.bc (Route.ab part1068)) (Route.bc (Route.ab part479))))
private theorem part1070 : Route 5 7 14 3 8 30 12 :=
  (Route.split 5 7 6 8 0 3 3 5 15 15 12 (Route.bc part1066) part1069)
private theorem part1071 : Route 5 7 8 3 2 16 13 :=
  (Route.split 5 7 4 4 1 2 2 0 8 8 13 (Route.bc (Route.ab part834)) (Route.bc (Route.ab part673)))
private theorem part1072 : Route 5 7 14 5 4 28 11 :=
  (Route.split 5 7 6 8 2 3 2 2 12 16 11 (Route.bc part835) part1071)
private theorem part1073 : Route 5 14 14 8 12 23 25 :=
  (Route.split 5 14 7 7 3 5 8 4 12 11 25 (Route.bc part1070) (Route.bc part1072))
private theorem part1074 : Route 5 14 27 16 19 49 15 :=
  (Route.split 5 14 13 14 8 8 7 12 24 25 15 (Route.bc part1065) (Route.bc part1073))
private theorem part1075 : Route 2 6 13 1 3 11 5 :=
  (Route.bc (Route.split 2 13 2 4 0 1 1 2 2 3 11 (Route.bc part1022) (Route.bc part1024)))
private theorem part1076 : Route 2 5 7 0 6 6 4 :=
  (Route.split 2 5 3 4 0 0 4 2 2 4 4 (Route.bc part288) (Route.bc part464))
private theorem part1077 : Route 2 7 9 1 8 7 5 :=
  (Route.split 2 7 4 5 1 0 2 6 3 4 5 (Route.bc part410) (Route.bc part1076))
private theorem part1078 : Route 2 9 13 2 11 10 6 :=
  (Route.split 2 9 6 7 1 1 3 8 5 5 6 (Route.bc part630) (Route.bc part1077))
private theorem part1079 : Route 2 13 15 3 14 11 9 :=
  (Route.split 2 13 6 9 1 2 3 11 5 6 9 (Route.bc part1075) (Route.bc part1078))
private theorem part1080 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part10) (Route.bc part466))
private theorem part1081 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part1080)) (Route.bc (Route.ab part33))))
private theorem part1082 : Route 3 3 6 1 2 7 3 :=
  (Route.split 3 3 3 3 1 0 0 2 4 3 3 (Route.bc part1081) part43)
private theorem part1083 : Route 3 6 7 2 3 8 6 :=
  (Route.split 3 6 3 4 1 1 2 1 3 5 6 (Route.bc part1082) (Route.bc part536))
private theorem part1084 : Route 3 6 13 2 5 17 6 :=
  (Route.split 3 6 6 7 0 2 2 3 9 8 6 (Route.bc part698) part1083)
private theorem part1085 : Route 3 13 15 5 12 15 14 :=
  (Route.split 3 13 6 9 2 3 5 7 6 9 14 (Route.bc part1084) (Route.bc part1038))
private theorem part1086 : Route 5 13 15 8 9 26 23 :=
  (Route.ab (Route.bc (Route.split 13 15 2 3 3 5 11 15 9 14 9 (Route.bc (Route.ab part1079)) (Route.bc (Route.ab part1085)))))
private theorem part1087 : Route 3 4 7 3 2 7 2 :=
  (Route.split 3 4 3 4 2 1 1 1 2 5 2 (Route.bc part131) (Route.bc part443))
private theorem part1088 : Route 4 5 7 4 11 1 5 :=
  (Route.bc (Route.split 4 7 2 3 1 3 4 7 3 2 1 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part1087))))
private theorem part1089 : Route 5 7 8 4 3 15 11 :=
  (Route.split 5 7 4 4 0 4 2 1 10 5 11 (Route.bc (Route.ab part973)) (Route.bc (Route.ab part1088)))
private theorem part1090 : Route 5 7 14 4 6 30 11 :=
  (Route.split 5 7 6 8 0 4 3 3 15 15 11 (Route.bc part1066) part1089)
private theorem part1091 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part5 part5)
private theorem part1092 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 part18 part1091)
private theorem part1093 : Route 2 2 7 0 0 7 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 0 0 1 1 7 (Route.bc (Route.ab part1092)) (Route.bc (Route.ab part1092))))
private theorem part1094 : Route 2 2 14 0 1 13 2 :=
  (Route.split 2 2 7 7 0 0 0 1 7 6 2 part1093 part409)
private theorem part1095 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 part129 part486)
private theorem part1096 : Route 2 2 14 1 1 12 1 :=
  (Route.split 2 2 7 7 1 0 0 1 6 6 1 part1095 part409)
private theorem part1097 : Route 2 4 14 1 2 12 3 :=
  (Route.bc (Route.split 2 14 2 2 0 1 1 1 2 1 12 (Route.bc part1094) (Route.bc part1096)))
private theorem part1098 : Route 2 8 14 2 4 11 6 :=
  (Route.bc (Route.split 2 14 4 4 1 1 2 2 3 3 11 (Route.bc part1097) (Route.bc part1097)))
private theorem part1099 : Route 3 4 6 0 0 9 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 0 3 3 9 (Route.bc (Route.ab part600)) (Route.bc (Route.ab part600))))
private theorem part1100 : Route 3 6 8 0 2 11 9 :=
  (Route.split 3 6 4 4 0 0 0 2 6 5 9 (Route.bc part1099) (Route.bc part697))
private theorem part1101 : Route 3 8 10 1 3 14 10 :=
  (Route.split 3 8 4 6 1 0 1 2 5 9 10 (Route.bc part502) (Route.bc part1100))
private theorem part1102 : Route 3 8 14 2 4 19 9 :=
  (Route.split 3 8 4 10 1 1 1 3 5 14 9 (Route.bc part502) part1101)
private theorem part1103 : Route 5 8 14 4 2 30 15 :=
  (Route.ab (Route.bc (Route.split 8 14 2 3 2 2 11 19 6 9 2 (Route.bc (Route.ab part1098)) (Route.bc (Route.ab part1102)))))
private theorem part1104 : Route 5 14 15 8 8 26 26 :=
  (Route.split 5 14 7 8 4 4 6 2 11 15 26 (Route.bc part1090) (Route.bc part1103))
private theorem part1105 : Route 5 15 27 16 17 49 18 :=
  (Route.split 5 15 13 14 8 8 9 8 23 26 18 (Route.bc part1086) (Route.bc part1104))
private theorem part1106 : Route 5 27 29 32 36 33 33 :=
  (Route.split 5 27 14 15 16 16 19 17 15 18 33 (Route.bc part1074) (Route.bc part1105))
private theorem part1107 : Route 4 5 6 0 15 0 10 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 0 0 5 5 15 (Route.bc (Route.ab part860)) (Route.bc (Route.ab part860)))))
private theorem part1108 : Route 5 6 8 2 0 17 13 :=
  (Route.split 5 6 4 4 0 2 0 0 10 7 13 (Route.bc (Route.ab part1107)) (Route.bc (Route.ab part863)))
private theorem part1109 : Route 5 8 13 5 2 26 14 :=
  (Route.split 5 8 6 7 2 3 0 2 13 13 14 (Route.bc part1108) (Route.bc part1071))
private theorem part1110 : Route 5 8 27 9 4 56 10 :=
  (Route.split 5 8 13 14 5 4 2 2 26 30 10 part1109 part1103)
private theorem part1111 : Route 4 5 15 2 34 3 7 :=
  (Route.split 4 5 7 8 1 1 15 19 2 1 7 part834 part808)
private theorem part1112 : Route 4 5 27 4 61 5 5 :=
  (Route.split 4 5 12 15 2 2 27 34 2 3 5 part809 part1111)
private theorem part1113 : Route 5 8 27 8 10 57 10 :=
  (Route.bc (Route.split 5 27 4 4 4 4 5 5 5 5 57 (Route.bc (Route.ab part1112)) (Route.bc (Route.ab part1112))))
private theorem part1114 : Route 5 16 27 17 14 48 20 :=
  (Route.bc (Route.split 5 27 8 8 9 8 4 10 10 10 48 (Route.bc part1110) (Route.bc part1113)))
private theorem part1115 : Route 5 27 30 33 33 35 32 :=
  (Route.split 5 27 14 16 16 17 19 14 15 20 32 (Route.bc part1074) (Route.bc part1114))
private theorem part1116 : Route 5 27 59 65 69 68 0 :=
  (Route.split 5 27 29 30 32 33 36 33 33 35 0 part1106 part1115)
private theorem part1117 : Route 2 7 8 1 4 7 5 :=
  (Route.split 2 7 4 4 0 1 2 2 4 3 5 (Route.bc part563) (Route.bc part410))
private theorem part1118 : Route 2 7 14 2 7 12 4 :=
  (Route.split 2 7 6 8 1 1 3 4 5 7 4 (Route.bc part564) part1117)
private theorem part1119 : Route 2 14 14 4 14 8 10 :=
  (Route.split 2 14 7 7 2 2 7 7 4 4 10 (Route.bc part1118) (Route.bc part1118))
private theorem part1120 : Route 3 6 14 2 6 18 6 :=
  (Route.split 3 6 6 8 0 2 2 4 9 9 6 (Route.bc part698) part627)
private theorem part1121 : Route 3 8 8 2 2 9 10 :=
  (Route.bc (Route.split 3 8 4 4 1 1 1 1 5 5 9 (Route.bc part502) (Route.bc part502)))
private theorem part1122 : Route 3 8 14 4 6 16 7 :=
  (Route.split 3 8 6 8 2 2 4 2 6 10 7 (Route.bc part627) (Route.bc part1121))
private theorem part1123 : Route 3 14 14 6 12 13 14 :=
  (Route.split 3 14 6 8 2 4 6 6 6 7 14 (Route.bc part1120) (Route.bc part1122))
private theorem part1124 : Route 5 14 14 10 8 21 24 :=
  (Route.ab (Route.bc (Route.split 14 14 2 3 4 6 8 13 10 14 8 (Route.bc (Route.ab part1119)) (Route.bc (Route.ab part1123)))))
private theorem part1125 : Route 5 14 29 18 16 47 16 :=
  (Route.split 5 14 14 15 10 8 8 8 21 26 16 part1124 part1104)
private theorem part1126 : Route 5 14 30 16 16 52 18 :=
  (Route.split 5 14 15 15 8 8 8 8 26 26 18 part1104 part1104)
private theorem part1127 : Route 5 14 59 34 32 99 0 :=
  (Route.split 5 14 29 30 18 16 16 16 47 52 0 part1125 part1126)
private theorem part1128 : Route 5 28 59 68 64 65 0 :=
  (Route.bc (Route.split 5 59 14 14 34 34 32 32 0 0 65 (Route.bc part1127) (Route.bc part1127)))
private theorem part1129 : Route 5 55 59 133 133 0 0 :=
  (Route.bc (Route.split 5 59 27 28 65 68 69 64 0 0 0 (Route.bc part1116) (Route.bc part1128)))
private theorem part1130 : Route 10 55 59 266 0 0 0 :=
  (Route.ab (Route.bc (Route.split 55 59 5 5 133 133 0 0 0 0 0 (Route.bc (Route.ab part1129)) (Route.bc (Route.ab part1129)))))
theorem route_10_55_59 : Route 10 55 59 266 0 0 0 := part1130
private theorem part1131 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 1 2 7 6 3 part894 part251)
private theorem part1132 : Route 3 5 8 0 19 3 6 :=
  (Route.bc (Route.split 3 8 2 3 0 0 6 13 3 3 3 (Route.bc (Route.ab part584)) (Route.bc (Route.ab part1131))))
private theorem part1133 : Route 5 8 9 2 3 19 17 :=
  (Route.split 5 8 3 6 0 2 3 0 6 13 17 (Route.bc (Route.ab part1132)) (Route.bc part1108))
private theorem part1134 : Route 4 5 9 2 19 0 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 0 0 4 4 19 (Route.bc (Route.ab part689)) (Route.bc (Route.ab part689)))))
private theorem part1135 : Route 5 9 9 4 3 17 17 :=
  (Route.split 5 9 4 5 2 2 0 3 8 9 17 (Route.bc (Route.ab part1134)) (Route.bc part693))
private theorem part1136 : Route 5 9 17 6 6 34 15 :=
  (Route.split 5 9 8 9 2 4 3 3 17 17 15 (Route.bc part1133) part1135)
private theorem part1137 : Route 9 10 17 12 68 0 30 :=
  (Route.bc (Route.split 9 17 5 5 6 6 34 34 15 15 0 (Route.bc (Route.ab part1136)) (Route.bc (Route.ab part1136))))
private theorem part1138 : Route 2 8 10 0 40 10 0 :=
  (Route.split 2 8 5 5 0 0 20 20 5 5 0 (Route.bc part802) (Route.bc part802))
private theorem part1139 : Route 2 2 10 0 9 11 0 :=
  (Route.split 2 2 5 5 0 0 4 5 6 5 0 part805 part687)
private theorem part1140 : Route 2 4 10 0 22 9 0 :=
  (Route.bc (Route.split 2 10 2 2 0 0 11 11 0 0 9 (Route.bc (Route.ab part1139)) (Route.bc (Route.ab part1139))))
private theorem part1141 : Route 2 2 10 1 6 8 0 :=
  (Route.split 2 2 4 6 0 1 3 3 3 5 0 part166 part342)
private theorem part1142 : Route 2 4 10 1 17 8 0 :=
  (Route.bc (Route.split 2 10 2 2 0 1 11 6 0 0 8 (Route.bc (Route.ab part1139)) (Route.bc part1141)))
private theorem part1143 : Route 2 8 10 1 39 8 0 :=
  (Route.bc (Route.split 2 10 4 4 0 1 22 17 0 0 8 (Route.bc part1140) (Route.bc part1142)))
private theorem part1144 : Route 4 8 10 1 39 18 0 :=
  (Route.ab (Route.bc (Route.split 8 10 2 2 0 1 10 8 0 0 39 (Route.bc (Route.ab part1138)) (Route.bc (Route.ab part1143)))))
private theorem part1145 : Route 2 2 4 0 4 4 0 :=
  (Route.split 2 2 2 2 0 0 2 2 2 2 0 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part226)))
private theorem part1146 : Route 2 4 4 0 8 0 4 :=
  (Route.split 2 4 2 2 0 0 4 4 0 0 4 (Route.bc part1145) (Route.bc part1145))
private theorem part1147 : Route 1 4 4 0 8 0 2 :=
  (Route.bc (Route.split 1 4 2 2 0 0 4 4 1 1 0 (Route.bc part1091) (Route.bc part1091)))
private theorem part1148 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part1147)) (Route.bc (Route.ab part1008)))))
private theorem part1149 : Route 4 4 5 0 1 9 8 :=
  (Route.split 4 4 2 3 0 0 0 1 4 5 8 (Route.bc (Route.ab part1146)) (Route.bc (Route.ab part1148)))
private theorem part1150 : Route 2 4 6 0 12 6 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 0 0 6 (Route.bc part340) (Route.bc part340)))
private theorem part1151 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part10 (Route.ab part10))
private theorem part1152 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part1151) (Route.bc part1151)))
private theorem part1153 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc part1152) (Route.bc part1152)))
private theorem part1154 : Route 3 4 6 1 11 7 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 3 4 0 0 11 (Route.bc (Route.ab part1153)) (Route.bc (Route.ab part436)))))
private theorem part1155 : Route 4 5 6 1 13 11 0 :=
  (Route.bc (Route.split 4 6 2 3 0 1 6 7 0 0 11 (Route.bc (Route.ab part1150)) (Route.bc (Route.ab part1154))))
private theorem part1156 : Route 4 5 10 1 22 19 0 :=
  (Route.split 4 5 4 6 0 1 9 13 8 11 0 (Route.bc (Route.ab part1149)) part1155)
private theorem part1157 : Route 5 8 10 2 38 21 0 :=
  (Route.bc (Route.split 5 10 4 4 1 1 19 19 0 0 21 (Route.bc (Route.ab part1156)) (Route.bc (Route.ab part1156))))
private theorem part1158 : Route 8 9 10 3 39 37 0 :=
  (Route.bc (Route.split 8 10 4 5 1 2 18 21 0 0 37 (Route.bc (Route.ab part1144)) (Route.bc (Route.ab part1157))))
private theorem part1159 : Route 5 9 10 3 3 21 18 :=
  (Route.split 5 9 2 8 1 2 0 3 4 17 18 (Route.bc (Route.ab part689)) (Route.bc part1133))
private theorem part1160 : Route 9 10 10 6 42 0 36 :=
  (Route.bc (Route.split 9 10 5 5 3 3 21 21 18 18 0 (Route.bc (Route.ab part1159)) (Route.bc (Route.ab part1159))))
private theorem part1161 : Route 9 10 18 9 79 0 33 :=
  (Route.split 9 10 8 10 3 6 37 42 0 0 33 (Route.bc (Route.ab part1158)) part1160)
private theorem part1162 : Route 9 10 35 21 147 0 21 :=
  (Route.split 9 10 17 18 12 9 68 79 0 0 21 part1137 part1161)
private theorem part1163 : Route 10 18 35 42 0 126 42 :=
  (Route.bc (Route.split 10 35 9 9 21 21 0 0 21 21 126 (Route.bc (Route.ab part1162)) (Route.bc (Route.ab part1162))))
private theorem part1164 : Route 10 35 36 84 0 84 84 :=
  (Route.split 10 35 18 18 42 42 0 0 42 42 84 (Route.bc part1163) (Route.bc part1163))
private theorem part1165 : Route 10 36 70 168 0 168 0 :=
  (Route.split 10 36 35 35 84 84 0 0 84 84 0 (Route.bc part1164) (Route.bc part1164))
private theorem part1166 : Route 10 70 72 336 0 0 0 :=
  (Route.split 10 70 36 36 168 168 0 0 0 0 0 (Route.bc part1165) (Route.bc part1165))
theorem route_10_70_72 : Route 10 70 72 336 0 0 0 := part1166
private theorem part1167 : Route 5 6 8 1 1 19 13 :=
  (Route.bc (Route.split 5 8 2 4 0 1 0 1 5 8 19 (Route.bc (Route.ab part802)) (Route.bc (Route.ab part808))))
private theorem part1168 : Route 5 6 18 3 3 41 11 :=
  (Route.split 5 6 8 10 1 2 1 2 19 22 11 part1167 part970)
private theorem part1169 : Route 5 6 26 4 4 60 10 :=
  (Route.split 5 6 8 18 1 3 1 3 19 41 10 part1167 part1168)
private theorem part1170 : Route 5 6 44 7 7 101 7 :=
  (Route.split 5 6 18 26 3 4 3 4 41 60 7 part1168 part1169)
private theorem part1171 : Route 5 6 15 3 3 33 11 :=
  (Route.split 5 6 7 8 2 1 2 1 14 19 11 part835 part1167)
private theorem part1172 : Route 5 6 23 4 4 52 10 :=
  (Route.split 5 6 8 15 1 3 1 3 19 33 10 part1167 part1171)
private theorem part1173 : Route 5 6 16 2 2 38 12 :=
  (Route.split 5 6 8 8 1 1 1 1 19 19 12 part1167 part1167)
private theorem part1174 : Route 5 6 24 3 3 57 11 :=
  (Route.split 5 6 8 16 1 2 1 2 19 38 11 part1167 part1173)
private theorem part1175 : Route 5 6 47 7 7 109 7 :=
  (Route.split 5 6 23 24 4 3 4 3 52 57 7 part1172 part1174)
private theorem part1176 : Route 5 6 91 14 14 210 0 :=
  (Route.split 5 6 44 47 7 7 7 7 101 109 0 part1170 part1175)
private theorem part1177 : Route 5 12 91 28 28 196 0 :=
  (Route.bc (Route.split 5 91 6 6 14 14 14 14 0 0 196 (Route.bc part1176) (Route.bc part1176)))
private theorem part1178 : Route 5 24 91 56 56 168 0 :=
  (Route.bc (Route.split 5 91 12 12 28 28 28 28 0 0 168 (Route.bc part1177) (Route.bc part1177)))
private theorem part1179 : Route 10 24 91 112 0 336 0 :=
  (Route.ab (Route.bc (Route.split 24 91 5 5 56 56 168 168 0 0 0 (Route.bc (Route.ab part1178)) (Route.bc (Route.ab part1178)))))
private theorem part1180 : Route 10 48 91 224 0 224 0 :=
  (Route.bc (Route.split 10 91 24 24 112 112 0 0 0 0 224 (Route.bc part1179) (Route.bc part1179)))
private theorem part1181 : Route 10 91 96 448 0 0 0 :=
  (Route.split 10 91 48 48 224 224 0 0 0 0 0 (Route.bc part1180) (Route.bc part1180))
theorem route_10_91_96 : Route 10 91 96 448 0 0 0 := part1181
private theorem part1182 : Route 5 6 8 0 0 20 15 :=
  (Route.split 5 6 4 4 0 0 0 0 10 10 15 (Route.bc (Route.ab part1107)) (Route.bc (Route.ab part1107)))
private theorem part1183 : Route 5 6 16 0 0 40 15 :=
  (Route.split 5 6 8 8 0 0 0 0 20 20 15 part1182 part1182)
private theorem part1184 : Route 2 5 16 0 40 0 5 :=
  (Route.split 2 5 8 8 0 0 20 20 0 0 5 part802 part802)
private theorem part1185 : Route 4 5 16 0 40 0 10 :=
  (Route.ab (Route.bc (Route.split 5 16 2 2 0 0 0 0 5 5 40 (Route.bc (Route.ab part1184)) (Route.bc (Route.ab part1184)))))
private theorem part1186 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part845)) (Route.bc (Route.ab part847))))
private theorem part1187 : Route 3 5 8 2 20 0 4 :=
  (Route.split 3 5 4 4 1 1 10 10 0 0 4 (Route.bc part1186) (Route.bc part1186))
private theorem part1188 : Route 3 5 16 3 37 3 3 :=
  (Route.split 3 5 8 8 2 1 20 17 0 3 3 part1187 part1068)
private theorem part1189 : Route 5 5 16 3 3 37 8 :=
  (Route.bc (Route.split 5 16 2 3 0 3 0 3 5 3 37 (Route.bc (Route.ab part1184)) (Route.bc (Route.ab part1188))))
private theorem part1190 : Route 5 9 16 3 3 37 18 :=
  (Route.bc (Route.split 5 16 4 5 0 3 0 3 10 8 37 (Route.bc (Route.ab part1185)) (Route.bc part1189)))
private theorem part1191 : Route 5 15 16 3 3 37 33 :=
  (Route.bc (Route.split 5 16 6 9 0 3 0 3 15 18 37 (Route.bc part1183) (Route.bc part1190)))
private theorem part1192 : Route 2 5 17 1 40 0 4 :=
  (Route.split 2 5 8 9 0 1 20 20 0 0 4 part802 part689)
private theorem part1193 : Route 4 5 17 2 39 0 8 :=
  (Route.ab (Route.bc (Route.split 5 17 2 2 1 1 0 0 4 4 39 (Route.bc (Route.ab part1192)) (Route.bc (Route.ab part1192)))))
private theorem part1194 : Route 5 6 17 3 0 38 12 :=
  (Route.bc (Route.split 5 17 2 4 1 2 0 0 4 8 38 (Route.bc (Route.ab part1192)) (Route.bc (Route.ab part1193))))
private theorem part1195 : Route 2 5 10 0 25 0 5 :=
  (Route.split 2 5 4 6 0 0 10 15 0 0 5 (Route.bc part688) part860)
private theorem part1196 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part893)) (Route.bc part667))
private theorem part1197 : Route 3 3 10 0 3 17 3 :=
  (Route.split 3 3 5 5 0 0 2 1 8 9 3 part690 part1196)
private theorem part1198 : Route 3 5 10 0 25 3 6 :=
  (Route.bc (Route.split 3 10 2 3 0 0 8 17 3 3 3 (Route.bc (Route.ab part541)) (Route.bc (Route.ab part1197))))
private theorem part1199 : Route 5 5 10 0 3 25 11 :=
  (Route.bc (Route.split 5 10 2 3 0 0 0 3 5 6 25 (Route.bc (Route.ab part1195)) (Route.bc (Route.ab part1198))))
private theorem part1200 : Route 5 5 17 1 6 40 10 :=
  (Route.split 5 5 7 10 1 0 3 3 15 25 10 part670 part1199)
private theorem part1201 : Route 5 9 17 3 6 38 18 :=
  (Route.bc (Route.split 5 17 4 5 2 1 0 6 8 10 38 (Route.bc (Route.ab part1193)) (Route.bc part1200)))
private theorem part1202 : Route 5 15 17 6 6 35 30 :=
  (Route.bc (Route.split 5 17 6 9 3 3 0 6 12 18 35 (Route.bc part1194) (Route.bc part1201)))
private theorem part1203 : Route 5 15 33 9 9 72 27 :=
  (Route.split 5 15 16 17 3 6 3 6 37 35 27 part1191 part1202)
private theorem part1204 : Route 5 8 17 4 0 37 16 :=
  (Route.bc (Route.split 5 17 4 4 2 2 0 0 8 8 37 (Route.bc (Route.ab part1193)) (Route.bc (Route.ab part1193))))
private theorem part1205 : Route 4 5 10 0 25 0 10 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 0 0 0 0 5 5 25 (Route.bc (Route.ab part1195)) (Route.bc (Route.ab part1195)))))
private theorem part1206 : Route 5 8 10 0 0 25 20 :=
  (Route.bc (Route.split 5 10 4 4 0 0 0 0 10 10 25 (Route.bc (Route.ab part1205)) (Route.bc (Route.ab part1205))))
private theorem part1207 : Route 5 9 10 0 3 25 21 :=
  (Route.bc (Route.split 5 10 4 5 0 0 0 3 10 11 25 (Route.bc (Route.ab part1205)) (Route.bc part1199)))
private theorem part1208 : Route 5 10 17 0 3 41 25 :=
  (Route.split 5 10 8 9 0 0 0 3 20 21 25 (Route.bc part1206) (Route.bc part1207))
private theorem part1209 : Route 5 17 18 4 3 41 37 :=
  (Route.split 5 17 8 10 4 0 0 3 16 25 37 (Route.bc part1204) (Route.bc part1208))
private theorem part1210 : Route 5 17 33 10 9 71 31 :=
  (Route.split 5 17 15 18 6 4 6 3 30 41 31 (Route.bc part1202) part1209)
private theorem part1211 : Route 5 32 33 19 18 62 58 :=
  (Route.bc (Route.split 5 33 15 17 9 10 9 9 27 31 62 (Route.bc part1203) (Route.bc part1210)))
private theorem part1212 : Route 4 5 8 0 20 0 10 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 0 0 0 5 5 20 (Route.bc (Route.ab part802)) (Route.bc (Route.ab part802)))))
private theorem part1213 : Route 5 8 8 1 1 18 19 :=
  (Route.split 5 8 4 4 0 1 0 1 10 8 19 (Route.bc (Route.ab part1212)) (Route.bc (Route.ab part808)))
private theorem part1214 : Route 5 8 16 2 2 38 17 :=
  (Route.split 5 8 8 8 1 1 1 1 19 19 17 (Route.bc part1213) (Route.bc part1213))
private theorem part1215 : Route 5 8 17 3 4 38 16 :=
  (Route.split 5 8 8 9 1 2 1 3 19 19 16 (Route.bc part1213) part1133)
private theorem part1216 : Route 5 8 33 5 6 76 14 :=
  (Route.split 5 8 16 17 2 3 2 4 38 38 14 part1214 part1215)
private theorem part1217 : Route 5 8 10 1 1 23 19 :=
  (Route.split 5 8 4 6 0 1 0 1 10 13 19 (Route.bc (Route.ab part1212)) (Route.bc part1167))
private theorem part1218 : Route 5 10 16 2 2 38 22 :=
  (Route.split 5 10 8 8 1 1 1 1 19 19 22 (Route.bc part1217) (Route.bc part1217))
private theorem part1219 : Route 5 10 17 4 4 37 20 :=
  (Route.split 5 10 8 9 1 3 1 3 19 18 20 (Route.bc part1217) (Route.bc part1159))
private theorem part1220 : Route 5 10 33 6 6 75 18 :=
  (Route.split 5 10 16 17 2 4 2 4 38 37 18 part1218 part1219)
private theorem part1221 : Route 5 18 33 11 12 70 32 :=
  (Route.bc (Route.split 5 33 8 10 5 6 6 6 14 18 70 (Route.bc part1216) (Route.bc part1220)))
private theorem part1222 : Route 5 33 35 21 21 63 60 :=
  (Route.split 5 33 17 18 10 11 9 12 31 32 60 (Route.bc part1210) (Route.bc part1221))
private theorem part1223 : Route 5 33 67 40 39 121 41 :=
  (Route.split 5 33 32 35 19 21 18 21 58 63 41 (Route.bc part1211) part1222)
private theorem part1224 : Route 5 33 33 20 21 59 61 :=
  (Route.split 5 33 15 18 9 11 9 12 27 32 61 (Route.bc part1203) (Route.bc part1221))
private theorem part1225 : Route 5 33 68 41 42 122 40 :=
  (Route.split 5 33 33 35 20 21 21 21 59 63 40 part1224 part1222)
private theorem part1226 : Route 5 33 135 81 81 243 0 :=
  (Route.split 5 33 67 68 40 41 39 42 121 122 0 part1223 part1225)
private theorem part1227 : Route 5 66 135 162 162 162 0 :=
  (Route.bc (Route.split 5 135 33 33 81 81 81 81 0 0 162 (Route.bc part1226) (Route.bc part1226)))
private theorem part1228 : Route 5 132 135 324 324 0 0 :=
  (Route.bc (Route.split 5 135 66 66 162 162 162 162 0 0 0 (Route.bc part1227) (Route.bc part1227)))
private theorem part1229 : Route 10 132 135 648 0 0 0 :=
  (Route.ab (Route.bc (Route.split 132 135 5 5 324 324 0 0 0 0 0 (Route.bc (Route.ab part1228)) (Route.bc (Route.ab part1228)))))
theorem route_10_132_135 : Route 10 132 135 648 0 0 0 := part1229
private theorem part1230 : Route 5 8 14 1 1 33 19 :=
  (Route.split 5 8 6 8 0 1 0 1 15 18 19 (Route.bc part1182) part1213)
private theorem part1231 : Route 2 4 14 0 2 13 4 :=
  (Route.bc (Route.split 2 14 2 2 0 0 1 1 2 2 13 (Route.bc part1094) (Route.bc part1094)))
private theorem part1232 : Route 2 6 14 1 3 12 5 :=
  (Route.bc (Route.split 2 14 2 4 0 1 1 2 2 3 12 (Route.bc part1094) (Route.bc part1097)))
private theorem part1233 : Route 2 10 14 1 5 12 9 :=
  (Route.bc (Route.split 2 14 4 6 0 1 2 3 4 5 12 (Route.bc part1231) (Route.bc part1232)))
private theorem part1234 : Route 3 6 10 0 2 14 9 :=
  (Route.split 3 6 4 6 0 0 0 2 6 8 9 (Route.bc part1099) part698)
private theorem part1235 : Route 3 10 10 1 3 13 14 :=
  (Route.bc (Route.split 3 10 4 6 1 0 1 2 5 9 13 (Route.bc part537) (Route.bc part1234)))
private theorem part1236 : Route 3 10 14 2 4 19 12 :=
  (Route.split 3 10 4 10 1 1 1 3 5 14 12 (Route.bc part537) (Route.bc part1235))
private theorem part1237 : Route 5 10 14 3 3 31 21 :=
  (Route.ab (Route.bc (Route.split 10 14 2 3 1 2 12 19 9 12 3 (Route.bc (Route.ab part1233)) (Route.bc (Route.ab part1236)))))
private theorem part1238 : Route 5 14 18 4 4 40 30 :=
  (Route.split 5 14 8 10 1 3 1 3 19 21 30 (Route.bc part1230) (Route.bc part1237))
private theorem part1239 : Route 5 8 8 0 0 20 20 :=
  (Route.split 5 8 4 4 0 0 0 0 10 10 20 (Route.bc (Route.ab part1212)) (Route.bc (Route.ab part1212)))
private theorem part1240 : Route 5 8 18 1 1 43 19 :=
  (Route.split 5 8 8 10 0 1 0 1 20 23 19 part1239 part1217)
private theorem part1241 : Route 5 6 10 2 0 22 13 :=
  (Route.split 5 6 4 6 0 2 0 0 10 12 13 (Route.bc (Route.ab part1107)) part864)
private theorem part1242 : Route 5 6 18 2 0 42 13 :=
  (Route.split 5 6 8 10 0 2 0 0 20 22 13 part1182 part1241)
private theorem part1243 : Route 5 7 10 0 3 25 16 :=
  (Route.bc (Route.split 5 10 3 4 0 0 3 0 6 10 25 (Route.bc (Route.ab part1198)) (Route.bc (Route.ab part1205))))
private theorem part1244 : Route 5 7 18 3 5 41 13 :=
  (Route.split 5 7 8 10 3 0 2 3 16 25 13 part1071 part1243)
private theorem part1245 : Route 5 13 18 5 5 39 26 :=
  (Route.bc (Route.split 5 18 6 7 2 3 0 5 13 13 39 (Route.bc part1242) (Route.bc part1244)))
private theorem part1246 : Route 5 18 21 6 6 45 38 :=
  (Route.split 5 18 8 13 1 5 1 5 19 26 38 (Route.bc part1240) (Route.bc part1245))
private theorem part1247 : Route 5 18 35 10 10 75 34 :=
  (Route.split 5 18 14 21 4 6 4 6 30 45 34 (Route.bc part1238) part1246)
private theorem part1248 : Route 5 18 42 12 12 90 32 :=
  (Route.split 5 18 21 21 6 6 6 6 45 45 32 part1246 part1246)
private theorem part1249 : Route 5 18 77 22 22 165 22 :=
  (Route.split 5 18 35 42 10 12 10 12 75 90 22 part1247 part1248)
private theorem part1250 : Route 1 2 10 0 10 0 1 :=
  (Route.split 1 2 5 5 0 0 5 5 0 0 1 part532 part532)
private theorem part1251 : Route 2 2 10 0 0 10 2 :=
  (Route.bc (Route.split 2 10 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part1250)) (Route.bc (Route.ab part1250))))
private theorem part1252 : Route 2 2 19 0 1 18 2 :=
  (Route.split 2 2 9 10 0 0 1 0 8 10 2 part595 part1251)
private theorem part1253 : Route 2 4 19 0 2 18 4 :=
  (Route.bc (Route.split 2 19 2 2 0 0 1 1 2 2 18 (Route.bc part1252) (Route.bc part1252)))
private theorem part1254 : Route 2 2 10 1 0 9 1 :=
  (Route.split 2 2 5 5 1 0 0 0 4 5 1 part573 part533)
private theorem part1255 : Route 2 2 19 1 1 17 1 :=
  (Route.split 2 2 9 10 0 1 1 0 8 9 1 part595 part1254)
private theorem part1256 : Route 2 4 19 1 2 17 3 :=
  (Route.bc (Route.split 2 19 2 2 1 0 1 1 1 2 17 (Route.bc part1255) (Route.bc part1252)))
private theorem part1257 : Route 2 6 19 1 3 17 5 :=
  (Route.bc (Route.split 2 19 2 4 0 1 1 2 2 3 17 (Route.bc part1252) (Route.bc part1256)))
private theorem part1258 : Route 2 10 19 1 5 17 9 :=
  (Route.bc (Route.split 2 19 4 6 0 1 2 3 4 5 17 (Route.bc part1253) (Route.bc part1257)))
private theorem part1259 : Route 2 10 38 2 10 34 8 :=
  (Route.split 2 10 19 19 1 1 5 5 17 17 8 part1258 part1258)
private theorem part1260 : Route 2 20 38 4 20 32 16 :=
  (Route.bc (Route.split 2 38 10 10 2 2 10 10 8 8 32 (Route.bc part1259) (Route.bc part1259)))
private theorem part1261 : Route 2 3 10 0 15 0 3 :=
  (Route.split 2 3 4 6 0 0 6 9 0 0 3 part301 part600)
private theorem part1262 : Route 3 4 10 0 0 15 6 :=
  (Route.bc (Route.split 3 10 2 2 0 0 0 0 3 3 15 (Route.bc (Route.ab part1261)) (Route.bc (Route.ab part1261))))
private theorem part1263 : Route 3 4 20 1 1 28 5 :=
  (Route.split 3 4 10 10 1 0 1 0 13 15 5 part537 part1262)
private theorem part1264 : Route 3 8 20 2 2 27 10 :=
  (Route.bc (Route.split 3 20 4 4 1 1 1 1 5 5 27 (Route.bc part1263) (Route.bc part1263)))
private theorem part1265 : Route 3 6 6 0 0 9 9 :=
  (Route.split 3 6 2 4 0 0 0 0 3 6 9 (Route.bc (Route.ab part600)) (Route.bc part1099))
private theorem part1266 : Route 3 6 10 0 0 15 9 :=
  (Route.split 3 6 4 6 0 0 0 0 6 9 9 (Route.bc part1099) part1265)
private theorem part1267 : Route 3 6 20 0 2 29 9 :=
  (Route.split 3 6 10 10 0 0 2 0 14 15 9 part1234 part1266)
private theorem part1268 : Route 3 10 20 1 3 28 14 :=
  (Route.bc (Route.split 3 20 4 6 1 0 1 2 5 9 28 (Route.bc part1263) (Route.bc part1267)))
private theorem part1269 : Route 3 18 20 3 5 26 24 :=
  (Route.bc (Route.split 3 20 8 10 2 1 2 3 10 14 26 (Route.bc part1264) (Route.bc part1268)))
private theorem part1270 : Route 3 10 10 2 6 12 12 :=
  (Route.split 3 10 4 6 1 1 1 5 5 7 12 (Route.bc part537) (Route.bc part699))
private theorem part1271 : Route 3 10 20 3 9 26 11 :=
  (Route.split 3 10 10 10 1 2 3 6 14 12 11 (Route.bc part1235) part1270)
private theorem part1272 : Route 3 20 20 4 12 25 25 :=
  (Route.split 3 20 10 10 3 1 9 3 11 14 25 (Route.bc part1271) (Route.bc part1268))
private theorem part1273 : Route 3 20 38 7 17 49 22 :=
  (Route.split 3 20 18 20 3 4 5 12 24 25 22 (Route.bc part1269) part1272)
private theorem part1274 : Route 5 20 38 11 13 81 38 :=
  (Route.ab (Route.bc (Route.split 20 38 2 3 4 7 32 49 16 22 13 (Route.bc (Route.ab part1260)) (Route.bc (Route.ab part1273)))))
private theorem part1275 : Route 2 3 9 1 0 8 2 :=
  (Route.split 2 3 4 5 1 0 0 0 3 5 2 part261 part540)
private theorem part1276 : Route 2 3 9 0 0 9 3 :=
  (Route.split 2 3 4 5 0 0 0 0 4 5 3 part583 part540)
private theorem part1277 : Route 2 6 9 1 0 8 5 :=
  (Route.bc (Route.split 2 9 3 3 1 0 0 0 2 3 8 (Route.bc part1275) (Route.bc part1276)))
private theorem part1278 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part595) (Route.bc part595)))
private theorem part1279 : Route 2 6 9 0 3 8 6 :=
  (Route.bc (Route.split 2 9 2 4 0 0 1 2 2 4 8 (Route.bc part595) (Route.bc part1278)))
private theorem part1280 : Route 2 6 18 1 3 16 5 :=
  (Route.split 2 6 9 9 1 0 0 3 8 8 5 part1277 part1279)
private theorem part1281 : Route 2 12 18 2 6 15 10 :=
  (Route.bc (Route.split 2 18 6 6 1 1 3 3 5 5 15 (Route.bc part1280) (Route.bc part1280)))
private theorem part1282 : Route 3 4 12 1 1 16 5 :=
  (Route.split 3 4 6 6 0 1 0 1 9 7 5 part1099 part536)
private theorem part1283 : Route 3 8 12 2 2 15 10 :=
  (Route.bc (Route.split 3 12 4 4 1 1 1 1 5 5 15 (Route.bc part1282) (Route.bc part1282)))
private theorem part1284 : Route 3 10 12 1 3 16 14 :=
  (Route.split 3 10 6 6 0 1 0 3 9 7 14 (Route.bc part1266) (Route.bc part969))
private theorem part1285 : Route 3 12 18 3 5 24 14 :=
  (Route.split 3 12 8 10 2 1 2 3 10 14 14 (Route.bc part1283) (Route.bc part1284))
private theorem part1286 : Route 5 12 18 5 3 39 24 :=
  (Route.ab (Route.bc (Route.split 12 18 2 3 2 3 15 24 10 14 3 (Route.bc (Route.ab part1281)) (Route.bc (Route.ab part1285)))))
private theorem part1287 : Route 5 18 20 6 4 43 38 :=
  (Route.split 5 18 8 12 1 5 1 3 19 24 38 (Route.bc part1240) (Route.bc part1286))
private theorem part1288 : Route 2 5 6 0 0 6 5 :=
  (Route.split 2 5 3 3 0 0 0 0 3 3 5 (Route.bc part540) (Route.bc part540))
private theorem part1289 : Route 2 6 10 0 0 10 6 :=
  (Route.split 2 6 5 5 0 0 0 0 5 5 6 (Route.bc part1288) (Route.bc part1288))
private theorem part1290 : Route 5 6 10 0 0 25 15 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 0 0 10 15 6 9 0 (Route.bc (Route.ab part1289)) (Route.bc (Route.ab part1266)))))
private theorem part1291 : Route 5 10 10 0 0 25 25 :=
  (Route.split 5 10 4 6 0 0 0 0 10 15 25 (Route.bc (Route.ab part1205)) (Route.bc part1290))
private theorem part1292 : Route 5 10 11 0 3 26 25 :=
  (Route.split 5 10 5 6 0 0 3 0 11 15 25 (Route.bc part1199) (Route.bc part1290))
private theorem part1293 : Route 5 10 21 0 3 51 25 :=
  (Route.split 5 10 10 11 0 0 0 3 25 26 25 part1291 part1292)
private theorem part1294 : Route 5 7 10 4 2 20 12 :=
  (Route.split 5 7 4 6 2 2 0 2 8 12 12 (Route.bc (Route.ab part673)) (Route.bc part835))
private theorem part1295 : Route 5 10 13 6 2 25 18 :=
  (Route.split 5 10 6 7 2 4 0 2 13 12 18 (Route.bc part1241) (Route.bc part1294))
private theorem part1296 : Route 5 10 21 7 3 44 17 :=
  (Route.split 5 10 8 13 1 6 1 2 19 25 17 (Route.bc part1217) part1295)
private theorem part1297 : Route 5 20 21 7 6 44 42 :=
  (Route.bc (Route.split 5 21 10 10 0 7 3 3 25 17 44 (Route.bc part1293) (Route.bc part1296)))
private theorem part1298 : Route 5 20 39 13 10 82 36 :=
  (Route.split 5 20 18 21 6 7 4 6 38 44 36 (Route.bc part1287) part1297)
private theorem part1299 : Route 5 20 77 24 23 163 25 :=
  (Route.split 5 20 38 39 11 13 13 10 81 82 25 part1274 part1298)
private theorem part1300 : Route 5 38 77 46 45 141 47 :=
  (Route.bc (Route.split 5 77 18 20 22 24 22 23 22 25 141 (Route.bc part1249) (Route.bc part1299)))
private theorem part1301 : Route 5 76 77 92 90 95 94 :=
  (Route.bc (Route.split 5 77 38 38 46 46 45 45 47 47 95 (Route.bc part1300) (Route.bc part1300)))
private theorem part1302 : Route 2 5 13 1 30 0 4 :=
  (Route.split 2 5 6 7 0 1 15 15 0 0 4 part860 part666)
private theorem part1303 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part72) part93)
private theorem part1304 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part1303)) (Route.bc (Route.ab part1303)))))
private theorem part1305 : Route 2 3 10 0 17 2 2 :=
  (Route.split 2 3 5 5 0 0 7 10 2 0 2 part309 part1304)
private theorem part1306 : Route 2 5 10 0 25 2 4 :=
  (Route.bc (Route.split 2 10 2 3 0 0 8 17 2 2 2 (Route.bc (Route.ab part539)) (Route.bc part1305)))
private theorem part1307 : Route 4 5 10 0 25 2 9 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 0 0 0 2 5 4 25 (Route.bc (Route.ab part1195)) (Route.bc (Route.ab part1306)))))
private theorem part1308 : Route 5 8 10 0 2 25 19 :=
  (Route.bc (Route.split 5 10 4 4 0 0 0 2 10 9 25 (Route.bc (Route.ab part1205)) (Route.bc (Route.ab part1307))))
private theorem part1309 : Route 5 8 13 0 5 31 19 :=
  (Route.split 5 8 3 10 0 0 3 2 6 25 19 (Route.bc (Route.ab part1132)) part1308)
private theorem part1310 : Route 5 10 13 1 5 30 23 :=
  (Route.bc (Route.split 5 13 2 8 1 0 0 5 4 19 30 (Route.bc (Route.ab part1302)) (Route.bc part1309)))
private theorem part1311 : Route 5 10 21 2 6 49 22 :=
  (Route.split 5 10 8 13 1 1 1 5 19 30 22 (Route.bc part1217) part1310)
private theorem part1312 : Route 5 20 21 9 9 42 39 :=
  (Route.bc (Route.split 5 21 10 10 7 2 3 6 17 22 42 (Route.bc part1296) (Route.bc part1311)))
private theorem part1313 : Route 5 21 38 15 15 77 36 :=
  (Route.split 5 21 18 20 6 9 6 9 38 39 36 (Route.bc part1246) (Route.bc part1312))
private theorem part1314 : Route 2 5 11 1 25 0 4 :=
  (Route.split 2 5 5 6 1 0 10 15 0 0 4 part663 part860)
private theorem part1315 : Route 4 5 11 2 24 0 8 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 1 1 0 0 4 4 24 (Route.bc (Route.ab part1314)) (Route.bc (Route.ab part1314)))))
private theorem part1316 : Route 5 6 11 3 0 23 12 :=
  (Route.bc (Route.split 5 11 2 4 1 2 0 0 4 8 23 (Route.bc (Route.ab part1314)) (Route.bc (Route.ab part1315))))
private theorem part1317 : Route 5 11 11 6 3 20 20 :=
  (Route.split 5 11 5 6 3 3 3 0 8 12 20 (Route.bc part671) (Route.bc part1316))
private theorem part1318 : Route 5 11 21 6 6 45 20 :=
  (Route.split 5 11 10 11 0 6 3 3 25 20 20 (Route.bc part1292) part1317)
private theorem part1319 : Route 5 21 21 6 9 45 45 :=
  (Route.split 5 21 10 11 0 6 3 6 25 20 45 (Route.bc part1293) (Route.bc part1318))
private theorem part1320 : Route 5 21 39 12 15 83 39 :=
  (Route.split 5 21 18 21 6 6 6 9 38 45 39 (Route.bc part1246) part1319)
private theorem part1321 : Route 5 21 77 27 30 160 24 :=
  (Route.split 5 21 38 39 15 12 15 15 77 83 24 part1313 part1320)
private theorem part1322 : Route 5 39 77 49 52 138 46 :=
  (Route.bc (Route.split 5 77 18 21 22 27 22 30 22 24 138 (Route.bc part1249) (Route.bc part1321)))
private theorem part1323 : Route 5 77 77 95 97 92 93 :=
  (Route.bc (Route.split 5 77 38 39 46 49 45 52 47 46 92 (Route.bc part1300) (Route.bc part1322)))
private theorem part1324 : Route 5 77 153 187 187 187 0 :=
  (Route.split 5 77 76 77 92 95 90 97 94 93 0 (Route.bc part1301) (Route.bc part1323))
private theorem part1325 : Route 5 153 154 374 374 0 0 :=
  (Route.split 5 153 77 77 187 187 187 187 0 0 0 (Route.bc part1324) (Route.bc part1324))
private theorem part1326 : Route 10 153 154 748 0 0 0 :=
  (Route.ab (Route.bc (Route.split 153 154 5 5 374 374 0 0 0 0 0 (Route.bc (Route.ab part1325)) (Route.bc (Route.ab part1325)))))
theorem route_10_153_154 : Route 10 153 154 748 0 0 0 := part1326
private theorem part1327 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part301 part301)
private theorem part1328 : Route 2 3 15 0 21 1 3 :=
  (Route.split 2 3 7 8 0 0 9 12 1 0 3 part302 part1327)
private theorem part1329 : Route 2 4 7 0 14 0 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 7 7 2 2 0 (Route.bc (Route.ab part1093)) (Route.bc (Route.ab part1093))))
private theorem part1330 : Route 2 4 4 1 6 0 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 3 3 1 2 0 (Route.bc (Route.ab part486)) (Route.bc (Route.ab part248))))
private theorem part1331 : Route 2 4 8 1 14 0 3 :=
  (Route.split 2 4 4 4 0 1 8 6 0 0 3 part1146 part1330)
private theorem part1332 : Route 2 4 15 1 28 0 3 :=
  (Route.split 2 4 7 8 0 1 14 14 0 0 3 part1329 part1331)
private theorem part1333 : Route 2 7 15 1 49 0 6 :=
  (Route.bc (Route.split 2 15 3 4 0 1 21 28 3 3 0 (Route.bc part1328) (Route.bc part1332)))
private theorem part1334 : Route 4 7 15 2 48 0 12 :=
  (Route.ab (Route.bc (Route.split 7 15 2 2 1 1 0 0 6 6 48 (Route.bc (Route.ab part1333)) (Route.bc (Route.ab part1333)))))
private theorem part1335 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part157)))))
private theorem part1336 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part1335)) (Route.bc part158))
private theorem part1337 : Route 3 5 7 1 2 6 8 :=
  (Route.split 3 5 3 4 0 1 1 1 3 3 8 (Route.bc part1196) (Route.bc part1336))
private theorem part1338 : Route 3 5 8 2 2 6 7 :=
  (Route.split 3 5 4 4 1 1 1 1 3 3 7 (Route.bc part1336) (Route.bc part1336))
private theorem part1339 : Route 3 5 15 3 4 12 6 :=
  (Route.split 3 5 7 8 1 2 2 2 6 6 6 part1337 part1338)
private theorem part1340 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 2 2 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part288))))
private theorem part1341 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part1007)) (Route.bc (Route.ab part1007)))
private theorem part1342 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part5 part4)
private theorem part1343 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part481)) (Route.bc (Route.ab part481))))
private theorem part1344 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part1342) (Route.bc part1343))
private theorem part1345 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part1344)) (Route.bc (Route.ab part1341)))))
private theorem part1346 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part1341)) (Route.bc (Route.ab part1345)))
private theorem part1347 : Route 4 5 7 2 3 13 5 :=
  (Route.split 4 5 3 4 1 1 3 0 4 9 5 (Route.bc (Route.ab part1340)) (Route.bc part1346))
private theorem part1348 : Route 4 5 8 2 0 18 5 :=
  (Route.split 4 5 4 4 1 1 0 0 9 9 5 (Route.bc part1346) (Route.bc part1346))
private theorem part1349 : Route 4 5 15 4 3 31 3 :=
  (Route.split 4 5 7 8 2 2 3 0 13 18 3 part1347 part1348)
private theorem part1350 : Route 5 7 15 7 43 0 9 :=
  (Route.bc (Route.split 5 15 3 4 3 4 12 31 6 3 0 (Route.bc (Route.ab part1339)) (Route.bc (Route.ab part1349))))
private theorem part1351 : Route 7 9 15 9 0 41 21 :=
  (Route.bc (Route.split 7 15 4 5 2 7 0 0 12 9 41 (Route.bc (Route.ab part1334)) (Route.bc (Route.ab part1350))))
private theorem part1352 : Route 2 4 5 0 10 0 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 2 2 0 (Route.bc (Route.ab part533)) (Route.bc (Route.ab part533))))
private theorem part1353 : Route 2 4 10 0 20 0 4 :=
  (Route.split 2 4 5 5 0 0 10 10 0 0 4 part1352 part1352)
private theorem part1354 : Route 2 7 10 0 35 0 7 :=
  (Route.bc (Route.split 2 10 3 4 0 0 15 20 3 4 0 (Route.bc part1261) (Route.bc part1353)))
private theorem part1355 : Route 4 7 10 0 35 0 14 :=
  (Route.ab (Route.bc (Route.split 7 10 2 2 0 0 0 0 7 7 35 (Route.bc (Route.ab part1354)) (Route.bc (Route.ab part1354)))))
private theorem part1356 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part417 part10)
private theorem part1357 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part1356) (Route.bc part1356)))
private theorem part1358 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part1356) (Route.bc part1357)))
private theorem part1359 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part11) part15)
private theorem part1360 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part26) part33)
private theorem part1361 : Route 3 3 5 2 1 3 3 :=
  (Route.bc (Route.split 3 5 1 2 0 2 0 1 2 1 3 (Route.bc (Route.ab part1359)) (Route.bc (Route.ab part1360))))
private theorem part1362 : Route 3 4 5 2 7 1 3 :=
  (Route.bc (Route.split 3 5 1 3 0 2 4 3 0 3 1 (Route.bc (Route.ab part1358)) (Route.bc (Route.ab part1361))))
private theorem part1363 : Route 3 5 7 3 12 6 0 :=
  (Route.split 3 5 3 4 1 2 5 7 3 3 0 (Route.bc (Route.ab part205)) (Route.bc part1362))
private theorem part1364 : Route 3 3 5 0 0 10 3 :=
  (Route.split 3 3 2 3 0 0 0 0 4 6 3 (Route.bc (Route.ab part893)) (Route.bc part879))
private theorem part1365 : Route 3 4 5 0 10 0 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 5 3 3 0 (Route.bc (Route.ab part540)) (Route.bc (Route.ab part540))))
private theorem part1366 : Route 3 5 7 0 20 9 0 :=
  (Route.split 3 5 3 4 0 0 10 10 3 6 0 (Route.bc (Route.ab part1364)) (Route.bc part1365))
private theorem part1367 : Route 3 7 10 3 32 0 6 :=
  (Route.split 3 7 5 5 3 0 12 20 0 0 6 (Route.bc part1363) (Route.bc part1366))
private theorem part1368 : Route 5 7 10 3 32 0 13 :=
  (Route.ab (Route.bc (Route.split 7 10 2 3 0 3 0 0 7 6 32 (Route.bc (Route.ab part1354)) (Route.bc (Route.ab part1367)))))
private theorem part1369 : Route 7 9 10 3 0 32 27 :=
  (Route.bc (Route.split 7 10 4 5 0 3 0 0 14 13 32 (Route.bc (Route.ab part1355)) (Route.bc (Route.ab part1368))))
private theorem part1370 : Route 7 9 20 6 0 64 24 :=
  (Route.split 7 9 10 10 3 3 0 0 32 32 24 part1369 part1369)
private theorem part1371 : Route 7 9 35 15 0 105 15 :=
  (Route.split 7 9 15 20 9 6 0 0 41 64 15 part1351 part1370)
private theorem part1372 : Route 7 18 35 30 0 90 30 :=
  (Route.bc (Route.split 7 35 9 9 15 15 0 0 15 15 90 (Route.bc part1371) (Route.bc part1371)))
private theorem part1373 : Route 7 35 36 60 0 60 60 :=
  (Route.split 7 35 18 18 30 30 0 0 30 30 60 (Route.bc part1372) (Route.bc part1372))
private theorem part1374 : Route 7 36 70 120 0 120 0 :=
  (Route.split 7 36 35 35 60 60 0 0 60 60 0 (Route.bc part1373) (Route.bc part1373))
private theorem part1375 : Route 7 70 72 240 0 0 0 :=
  (Route.split 7 70 36 36 120 120 0 0 0 0 0 (Route.bc part1374) (Route.bc part1374))
theorem route_7_70_72 : Route 7 70 72 240 0 0 0 := part1375
private theorem part1376 : Route 3 4 7 1 12 9 0 :=
  (Route.split 3 4 3 4 0 1 3 9 6 3 0 (Route.bc (Route.ab part449)) (Route.bc part1345))
private theorem part1377 : Route 4 6 7 2 18 11 0 :=
  (Route.bc (Route.split 4 7 3 3 1 1 9 9 0 0 11 (Route.bc (Route.ab part1376)) (Route.bc (Route.ab part1376))))
private theorem part1378 : Route 4 7 9 3 27 0 10 :=
  (Route.split 4 7 3 6 1 2 9 18 0 0 10 (Route.bc (Route.ab part1376)) (Route.bc part1377))
private theorem part1379 : Route 7 8 9 6 0 24 20 :=
  (Route.bc (Route.split 7 9 4 4 3 3 0 0 10 10 24 (Route.bc (Route.ab part1378)) (Route.bc (Route.ab part1378))))
private theorem part1380 : Route 7 9 12 9 0 30 21 :=
  (Route.split 7 9 4 8 3 6 0 0 10 20 21 (Route.bc (Route.ab part1378)) (Route.bc part1379))
private theorem part1381 : Route 7 9 20 15 0 50 15 :=
  (Route.split 7 9 8 12 6 9 0 0 20 30 15 (Route.bc part1379) part1380)
private theorem part1382 : Route 3 5 10 0 5 15 6 :=
  (Route.split 3 5 4 6 0 0 2 3 6 9 6 (Route.bc part526) part766)
private theorem part1383 : Route 2 4 10 2 16 0 2 :=
  (Route.bc (Route.split 2 10 2 2 1 1 8 8 1 1 0 (Route.bc (Route.ab part574)) (Route.bc (Route.ab part574))))
private theorem part1384 : Route 1 2 5 1 4 0 0 :=
  (Route.split 1 2 2 3 0 1 2 2 0 0 0 part5 part25)
private theorem part1385 : Route 2 2 5 2 0 3 0 :=
  (Route.bc (Route.split 2 5 1 1 1 1 0 0 0 0 3 (Route.bc (Route.ab part1384)) (Route.bc (Route.ab part1384))))
private theorem part1386 : Route 2 3 5 3 0 2 0 :=
  (Route.bc (Route.split 2 5 1 2 1 2 0 0 0 0 2 (Route.bc (Route.ab part1384)) (Route.bc part1385)))
private theorem part1387 : Route 3 4 5 3 5 0 3 :=
  (Route.bc (Route.split 3 5 2 2 0 3 3 2 3 0 0 (Route.bc (Route.ab part365)) (Route.bc (Route.ab part1386))))
private theorem part1388 : Route 3 4 10 3 15 0 3 :=
  (Route.split 3 4 5 5 3 0 5 10 0 0 3 part1387 part1365)
private theorem part1389 : Route 4 5 10 5 0 13 5 :=
  (Route.bc (Route.split 4 10 2 3 2 3 0 0 2 3 13 (Route.bc (Route.ab part1383)) (Route.bc (Route.ab part1388))))
private theorem part1390 : Route 5 7 10 5 28 0 11 :=
  (Route.bc (Route.split 5 10 3 4 0 5 15 13 6 5 0 (Route.bc (Route.ab part1382)) (Route.bc (Route.ab part1389))))
private theorem part1391 : Route 7 10 10 10 0 22 23 :=
  (Route.split 7 10 5 5 5 5 0 0 11 11 23 (Route.bc (Route.ab part1390)) (Route.bc (Route.ab part1390)))
private theorem part1392 : Route 2 6 10 2 3 7 4 :=
  (Route.split 2 6 5 5 1 1 3 0 3 4 4 (Route.bc part975) (Route.bc part764))
private theorem part1393 : Route 2 10 10 3 5 6 7 :=
  (Route.bc (Route.split 2 10 4 6 1 2 2 3 3 4 6 (Route.bc part575) (Route.bc part1392)))
private theorem part1394 : Route 4 10 10 6 2 13 13 :=
  (Route.ab (Route.bc (Route.split 10 10 2 2 3 3 7 6 6 7 2 (Route.bc (Route.ab (Route.bc part1393))) (Route.bc (Route.ab part1393)))))
private theorem part1395 : Route 7 10 10 8 0 25 25 :=
  (Route.ab (Route.bc (Route.split 10 10 3 4 2 6 12 13 12 13 0 (Route.bc (Route.ab part1270)) (Route.bc (Route.ab part1394)))))
private theorem part1396 : Route 7 10 20 18 0 47 15 :=
  (Route.split 7 10 10 10 10 8 0 0 22 25 15 part1391 part1395)
private theorem part1397 : Route 7 19 20 33 0 32 30 :=
  (Route.bc (Route.split 7 20 9 10 15 18 0 0 15 15 32 (Route.bc part1381) (Route.bc part1396)))
private theorem part1398 : Route 2 4 9 1 16 0 3 :=
  (Route.split 2 4 4 5 1 0 6 10 0 0 3 part1330 part1352)
private theorem part1399 : Route 2 7 9 1 28 0 6 :=
  (Route.bc (Route.split 2 9 3 4 0 1 12 16 3 3 0 (Route.bc part645) (Route.bc part1398)))
private theorem part1400 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part129)))
private theorem part1401 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part26)))
private theorem part1402 : Route 2 4 6 1 10 0 3 :=
  (Route.split 2 4 3 3 0 1 6 4 0 0 3 (Route.bc part1400) (Route.bc part1401))
private theorem part1403 : Route 2 4 11 1 20 0 3 :=
  (Route.split 2 4 5 6 0 1 10 10 0 0 3 part1352 part1402)
private theorem part1404 : Route 2 7 11 1 35 0 6 :=
  (Route.bc (Route.split 2 11 3 4 0 1 15 20 3 3 0 (Route.bc part649) (Route.bc part1403)))
private theorem part1405 : Route 2 7 20 2 63 0 5 :=
  (Route.split 2 7 9 11 1 1 28 35 0 0 5 part1399 part1404)
private theorem part1406 : Route 3 7 8 2 24 0 8 :=
  (Route.split 3 7 4 4 1 1 12 12 0 0 8 (Route.bc part1376) (Route.bc part1376))
private theorem part1407 : Route 3 7 12 3 36 0 7 :=
  (Route.split 3 7 4 8 1 2 12 24 0 0 7 (Route.bc part1376) part1406)
private theorem part1408 : Route 3 7 20 5 60 0 5 :=
  (Route.split 3 7 8 12 2 3 24 36 0 0 5 part1406 part1407)
private theorem part1409 : Route 5 7 20 7 58 0 10 :=
  (Route.ab (Route.bc (Route.split 7 20 2 3 2 5 0 0 5 5 58 (Route.bc (Route.ab part1405)) (Route.bc (Route.ab part1408)))))
private theorem part1410 : Route 7 10 20 14 0 51 20 :=
  (Route.bc (Route.split 7 20 5 5 7 7 0 0 10 10 51 (Route.bc (Route.ab part1409)) (Route.bc (Route.ab part1409))))
private theorem part1411 : Route 7 20 20 32 0 33 35 :=
  (Route.bc (Route.split 7 20 10 10 18 14 0 0 15 20 33 (Route.bc part1396) (Route.bc part1410)))
private theorem part1412 : Route 7 20 39 65 0 65 0 :=
  (Route.split 7 20 19 20 33 32 0 0 30 35 0 (Route.bc part1397) (Route.bc part1411))
private theorem part1413 : Route 7 39 40 130 0 0 0 :=
  (Route.split 7 39 20 20 65 65 0 0 0 0 0 (Route.bc part1412) (Route.bc part1412))
theorem route_7_39_40 : Route 7 39 40 130 0 0 0 := part1413

end RectangularH3.SplitRoute26
