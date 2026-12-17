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
private theorem part4 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part3))
private theorem part5 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part6 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part7 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part5 part6)
private theorem part8 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part7)
private theorem part9 : Route 1 2 3 1 3 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 1 0 0 0 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part8))))
private theorem part10 : Route 1 3 3 1 5 0 0 :=
  (Route.split 1 3 1 2 0 1 2 3 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part9))
private theorem part11 : Route 2 3 3 1 5 0 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 0 1 5 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part4)))))
private theorem part12 : Route 3 3 3 1 1 1 5 :=
  (Route.split 3 3 1 2 0 1 0 1 1 0 5 (Route.bc (Route.ab part4)) (Route.bc (Route.ab (Route.bc part11))))
private theorem part13 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part14 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part13))
private theorem part15 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part6)
private theorem part16 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part15)
private theorem part17 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part16) (Route.bc (Route.ab part2))))
private theorem part18 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part19 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part5)
private theorem part20 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part19) (Route.bc part1))
private theorem part21 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part18)))
private theorem part22 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part18)) (Route.ab part21))
private theorem part23 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part17)) (Route.bc part22)))
private theorem part24 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part23))))
private theorem part25 : Route 3 3 6 2 3 9 0 :=
  (Route.split 3 3 3 3 1 1 1 2 5 4 0 (Route.bc part12) (Route.bc (Route.ab part24)))
private theorem part26 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part8) (Route.bc part2)))
private theorem part27 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part26))
private theorem part28 : Route 3 3 3 2 1 1 3 :=
  (Route.bc (Route.split 3 3 1 2 1 1 0 1 1 2 1 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part23))))
private theorem part29 : Route 3 3 6 3 2 7 0 :=
  (Route.split 3 3 3 3 1 2 1 1 4 3 0 (Route.bc part24) (Route.bc part28))
private theorem part30 : Route 3 6 6 5 16 0 0 :=
  (Route.split 3 6 3 3 2 3 9 7 0 0 0 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part29)))
private theorem part31 : Route 6 6 6 10 0 0 11 :=
  (Route.split 6 6 3 3 5 5 0 0 0 0 11 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30)))
private theorem part32 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part33 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part34 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part33)
private theorem part35 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part34) (Route.bc part34)))
private theorem part36 : Route 2 2 3 0 0 6 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 3 3 0 0 0 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35)))))
private theorem part37 : Route 2 2 6 0 3 9 0 :=
  (Route.split 2 2 3 3 0 0 3 0 3 6 0 part32 part36)
private theorem part38 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab (Route.bc part18))))
private theorem part39 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part38) (Route.bc (Route.ab part21)))
private theorem part40 : Route 2 4 4 2 6 0 1 :=
  (Route.split 2 4 2 2 1 1 3 3 0 0 1 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part39)))
private theorem part41 : Route 2 4 6 3 9 0 0 :=
  (Route.split 2 4 2 4 1 2 3 6 0 0 0 (Route.bc (Route.ab part39)) part40)
private theorem part42 : Route 2 6 6 3 18 0 0 :=
  (Route.split 2 6 2 4 0 3 9 9 0 0 0 (Route.bc (Route.ab part37)) (Route.bc part41))
private theorem part43 : Route 4 6 6 6 15 0 0 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 3 3 0 0 0 0 15 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42)))))
private theorem part44 : Route 6 6 7 11 0 0 10 :=
  (Route.split 6 6 3 4 5 6 0 0 0 0 10 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part43)))
private theorem part45 : Route 6 6 13 21 0 0 0 :=
  (Route.split 6 6 6 7 10 11 0 0 0 0 0 part31 part44)
theorem route_6_6_13 : Route 6 6 13 21 0 0 0 := part45
private theorem part46 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 0 0 2 1 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part27)))))
private theorem part47 : Route 3 3 4 2 1 5 1 :=
  (Route.split 3 3 2 2 1 1 1 0 2 3 1 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part46)))
private theorem part48 : Route 3 3 7 3 2 9 0 :=
  (Route.split 3 3 3 4 1 2 1 1 4 5 0 (Route.bc part24) part47)
private theorem part49 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4)))))
private theorem part50 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part4)) (Route.bc (Route.ab (Route.bc part4))))))
private theorem part51 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part50)))
private theorem part52 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part18)
private theorem part53 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part52))))
private theorem part54 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part53) (Route.bc part32))
private theorem part55 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part18 part20)
private theorem part56 : Route 2 2 4 2 0 2 0 :=
  (Route.split 2 2 2 2 1 1 0 0 1 1 0 part21 part21)
private theorem part57 : Route 2 3 4 3 0 1 0 :=
  (Route.bc (Route.split 2 4 1 2 1 2 0 0 0 0 1 (Route.bc (Route.ab part55)) (Route.bc part56)))
private theorem part58 : Route 3 4 4 3 3 0 3 :=
  (Route.bc (Route.split 3 4 2 2 0 3 2 1 3 0 0 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part57))))
private theorem part59 : Route 3 4 7 3 4 9 0 :=
  (Route.split 3 4 3 4 0 3 1 3 6 3 0 (Route.bc part51) (Route.bc part58))
private theorem part60 : Route 3 7 7 6 6 0 6 :=
  (Route.split 3 7 3 4 3 3 2 4 0 0 6 (Route.bc part48) (Route.bc part59))
private theorem part61 : Route 6 7 7 12 0 0 12 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 6 6 0 0 6 6 0 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part60)))))
private theorem part62 : Route 6 7 14 24 0 0 0 :=
  (Route.split 6 7 7 7 12 12 0 0 0 0 0 part61 part61)
theorem route_6_7_14 : Route 6 7 14 24 0 0 0 := part62
private theorem part63 : Route 1 2 3 0 4 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 3 1 0 1 0 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part16))))
private theorem part64 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part63))))
private theorem part65 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part26)))))
private theorem part66 : Route 2 3 4 1 2 1 3 :=
  (Route.split 2 3 2 2 0 1 1 1 1 0 3 (Route.bc part64) (Route.bc part65))
private theorem part67 : Route 2 3 7 2 4 1 2 :=
  (Route.split 2 3 3 4 1 1 2 2 0 1 2 part46 part66)
private theorem part68 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part52)) (Route.bc part32))
private theorem part69 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part20)
private theorem part70 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part69))))
private theorem part71 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part70) (Route.bc part32))
private theorem part72 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part68 part71)
private theorem part73 : Route 2 6 7 3 10 0 4 :=
  (Route.bc (Route.split 2 7 3 3 2 1 4 6 2 2 0 (Route.bc part67) (Route.bc part72)))
private theorem part74 : Route 4 6 7 6 7 0 8 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 3 3 0 0 4 4 7 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part73)))))
private theorem part75 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part18)) part38)
private theorem part76 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 1 0 1 1 1 2 1 (Route.bc part22) (Route.bc part75))
private theorem part77 : Route 2 3 6 2 3 4 0 :=
  (Route.split 2 3 2 4 1 1 1 2 1 3 0 (Route.bc part22) part76)
private theorem part78 : Route 2 4 6 2 6 4 0 :=
  (Route.split 2 4 3 3 1 1 3 3 2 2 0 (Route.bc part71) (Route.bc part71))
private theorem part79 : Route 2 6 7 4 9 0 2 :=
  (Route.split 2 6 3 4 2 2 3 6 0 0 2 (Route.bc part77) (Route.bc part78))
private theorem part80 : Route 4 6 7 7 6 0 6 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 4 3 0 0 2 4 6 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part73)))))
private theorem part81 : Route 6 7 8 13 0 14 0 :=
  (Route.split 6 7 4 4 6 7 0 0 8 6 0 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part80)))
private theorem part82 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part33 part1)
private theorem part83 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part82) (Route.bc part82)))
private theorem part84 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part38) (Route.bc part38))
private theorem part85 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part84))))
private theorem part86 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part3) (Route.bc part69))
private theorem part87 : Route 2 3 4 2 5 0 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 1 0 0 0 0 5 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part86)))))
private theorem part88 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 2 2 0 2 2 0 1 0 5 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part87)))
private theorem part89 : Route 3 4 4 2 2 2 4 :=
  (Route.bc (Route.split 3 4 2 2 1 1 1 1 2 2 2 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part71))))
private theorem part90 : Route 4 4 6 4 3 9 0 :=
  (Route.split 4 4 3 3 2 2 1 2 5 4 0 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part89)))
private theorem part91 : Route 2 4 6 2 12 1 0 :=
  (Route.split 2 4 3 3 0 2 7 5 1 0 0 (Route.bc part85) (Route.bc part87))
private theorem part92 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part93 : Route 2 2 6 0 4 8 0 :=
  (Route.split 2 2 3 3 0 0 2 2 4 4 0 part92 part92)
private theorem part94 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part38) part39)
private theorem part95 : Route 2 4 6 1 13 3 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 8 5 0 0 3 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part94))))
private theorem part96 : Route 4 4 6 3 4 11 0 :=
  (Route.bc (Route.split 4 6 2 2 2 1 1 3 0 0 11 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part95))))
private theorem part97 : Route 4 6 8 7 20 0 0 :=
  (Route.split 4 6 4 4 4 3 9 11 0 0 0 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part96)))
private theorem part98 : Route 6 8 8 14 0 0 13 :=
  (Route.split 6 8 4 4 7 7 0 0 0 0 13 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part97)))
private theorem part99 : Route 6 8 15 27 0 0 0 :=
  (Route.split 6 8 7 8 13 14 0 0 0 0 0 (Route.bc part81) part98)
theorem route_6_8_15 : Route 6 8 15 27 0 0 0 := part99
private theorem part100 : Route 2 3 4 1 3 0 3 :=
  (Route.split 2 3 2 2 1 0 1 2 0 0 3 (Route.bc part65) (Route.bc part92))
private theorem part101 : Route 3 4 4 2 1 2 5 :=
  (Route.bc (Route.split 3 4 2 2 1 1 0 1 3 2 2 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part71))))
private theorem part102 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part13)) (Route.bc part22))
private theorem part103 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part92)) part102)
private theorem part104 : Route 3 4 5 2 2 6 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 1 1 1 1 6 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103))))
private theorem part105 : Route 3 4 9 4 3 11 0 :=
  (Route.split 3 4 4 5 2 2 1 2 5 6 0 (Route.bc part101) part104)
private theorem part106 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part75)) part50)
private theorem part107 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 3 1 1 7 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part106))))
private theorem part108 : Route 3 4 9 3 6 12 0 :=
  (Route.split 3 4 4 5 2 1 2 4 5 7 0 (Route.bc part88) part107)
private theorem part109 : Route 3 8 9 7 9 8 0 :=
  (Route.bc (Route.split 3 9 4 4 4 3 3 6 0 0 8 (Route.bc part105) (Route.bc part108)))
private theorem part110 : Route 3 8 9 8 6 7 0 :=
  (Route.bc (Route.split 3 9 4 4 4 4 3 3 0 0 7 (Route.bc part105) (Route.bc part105)))
private theorem part111 : Route 3 9 16 15 15 0 0 :=
  (Route.split 3 9 8 8 7 8 9 6 0 0 0 (Route.bc part109) (Route.bc part110))
private theorem part112 : Route 6 9 16 30 0 0 0 :=
  (Route.ab (Route.bc (Route.split 9 16 3 3 15 15 0 0 0 0 0 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part111)))))
theorem route_6_9_16 : Route 6 9 16 30 0 0 0 := part112
private theorem part113 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part13) (Route.bc part13))
private theorem part114 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part71))))
private theorem part115 : Route 3 4 6 2 6 8 0 :=
  (Route.split 3 4 3 3 1 1 3 3 4 4 0 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part114)))
private theorem part116 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part69)) (Route.bc part32))
private theorem part117 : Route 2 3 6 1 9 3 0 :=
  (Route.split 2 3 3 3 0 1 6 3 1 2 0 part50 (Route.bc part116))
private theorem part118 : Route 2 3 6 2 8 1 0 :=
  (Route.split 2 3 3 3 1 1 5 3 0 1 0 part11 part102)
private theorem part119 : Route 3 4 6 3 4 7 0 :=
  (Route.bc (Route.split 3 6 2 2 1 2 3 1 0 0 7 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part118))))
private theorem part120 : Route 3 6 8 5 10 0 5 :=
  (Route.split 3 6 4 4 2 3 6 4 0 0 5 (Route.bc part115) (Route.bc part119))
private theorem part121 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part69))
private theorem part122 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part121)) part114)
private theorem part123 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 1 0 1 2 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part17)))))
private theorem part124 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part123)))
private theorem part125 : Route 3 3 5 1 2 4 4 :=
  (Route.split 3 3 2 3 0 1 1 1 2 2 4 (Route.bc (Route.ab part124)) part24)
private theorem part126 : Route 3 5 6 3 7 7 0 :=
  (Route.split 3 5 3 3 2 1 3 4 3 4 0 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part125)))
private theorem part127 : Route 3 6 9 5 13 0 5 :=
  (Route.split 3 6 4 5 2 3 6 7 0 0 5 (Route.bc part115) (Route.bc part126))
private theorem part128 : Route 3 6 17 10 23 0 0 :=
  (Route.split 3 6 8 9 5 5 10 13 0 0 0 part120 part127)
private theorem part129 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part21 part38)
private theorem part130 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18)))
private theorem part131 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part130 part38)
private theorem part132 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc part129) (Route.bc part131)))
private theorem part133 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part33) (Route.bc part33))
private theorem part134 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part133)) part32)
private theorem part135 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part39)))
private theorem part136 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part83)))))
private theorem part137 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part129)))
private theorem part138 : Route 4 4 4 2 1 3 7 :=
  (Route.split 4 4 2 2 1 1 0 1 2 1 7 (Route.bc (Route.ab part135)) (Route.bc (Route.ab part137)))
private theorem part139 : Route 4 4 6 3 5 10 0 :=
  (Route.split 4 4 2 4 1 2 2 3 3 7 0 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part138)))
private theorem part140 : Route 4 6 7 5 18 0 3 :=
  (Route.split 4 6 3 4 2 3 8 10 0 0 3 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part139)))
private theorem part141 : Route 6 7 8 10 0 6 13 :=
  (Route.split 6 7 4 4 5 5 0 0 3 3 13 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part140)))
private theorem part142 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part13) part14)
private theorem part143 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part142)) (Route.bc (Route.ab part142)))))
private theorem part144 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part70) part116)
private theorem part145 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 2 0 1 4 1 3 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part144))))
private theorem part146 : Route 3 5 7 4 2 8 1 :=
  (Route.split 3 5 3 4 2 2 1 1 3 5 1 (Route.bc part122) (Route.bc part145))
private theorem part147 : Route 3 7 9 7 6 1 5 :=
  (Route.split 3 7 4 5 3 4 4 2 0 1 5 (Route.bc part59) (Route.bc part146))
private theorem part148 : Route 3 4 7 3 3 8 1 :=
  (Route.split 3 4 3 4 1 2 1 2 4 4 1 (Route.bc part114) (Route.bc part89))
private theorem part149 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part92)) (Route.bc part22))
private theorem part150 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part68)))
private theorem part151 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part149)) (Route.bc part150))
private theorem part152 : Route 3 5 7 3 4 8 2 :=
  (Route.split 3 5 3 4 2 1 1 3 3 5 2 (Route.bc part122) (Route.bc part151))
private theorem part153 : Route 3 7 9 6 7 3 5 :=
  (Route.split 3 7 4 5 3 3 3 4 1 2 5 (Route.bc part148) (Route.bc part152))
private theorem part154 : Route 6 7 9 13 0 4 10 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 7 6 1 3 5 5 0 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part153)))))
private theorem part155 : Route 6 7 17 23 0 10 0 :=
  (Route.split 6 7 8 9 10 13 0 0 6 4 0 part141 part154)
private theorem part156 : Route 6 10 17 33 0 0 0 :=
  (Route.bc (Route.split 6 17 3 7 10 23 0 0 0 0 0 (Route.bc (Route.ab part128)) (Route.bc part155)))
theorem route_6_10_17 : Route 6 10 17 33 0 0 0 := part156
private theorem part157 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part49 part102)
private theorem part158 : Route 2 3 11 2 16 2 0 :=
  (Route.split 2 3 5 6 1 1 7 9 1 1 0 part103 part157)
private theorem part159 : Route 3 4 11 4 4 14 0 :=
  (Route.bc (Route.split 3 11 2 2 2 2 2 2 0 0 14 (Route.bc (Route.ab part158)) (Route.bc (Route.ab part158))))
private theorem part160 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14)))))
private theorem part161 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part68))))
private theorem part162 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part160)) (Route.bc part161))
private theorem part163 : Route 2 2 3 2 0 1 0 :=
  (Route.bc (Route.split 2 3 1 1 1 1 0 0 0 0 1 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part69))))
private theorem part164 : Route 2 3 3 3 0 0 0 :=
  (Route.split 2 3 1 2 1 2 0 0 0 0 0 (Route.bc (Route.ab part69)) (Route.bc part163))
private theorem part165 : Route 3 3 4 3 1 3 0 :=
  (Route.split 3 3 2 2 0 3 1 0 3 0 0 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part164)))
private theorem part166 : Route 3 3 6 3 2 6 0 :=
  (Route.split 3 3 2 4 0 3 1 1 3 3 0 (Route.bc (Route.ab part68)) part165)
private theorem part167 : Route 3 3 11 3 3 15 0 :=
  (Route.split 3 3 5 6 0 3 1 2 9 6 0 part162 part166)
private theorem part168 : Route 3 5 11 5 5 13 0 :=
  (Route.bc (Route.split 3 11 2 3 2 3 2 3 0 0 13 (Route.bc (Route.ab part158)) (Route.bc part167)))
private theorem part169 : Route 3 9 11 9 9 9 0 :=
  (Route.bc (Route.split 3 11 4 5 4 5 4 5 0 0 9 (Route.bc part159) (Route.bc part168)))
private theorem part170 : Route 6 9 11 18 0 18 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 9 9 9 9 0 0 0 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169)))))
private theorem part171 : Route 6 11 18 36 0 0 0 :=
  (Route.split 6 11 9 9 18 18 0 0 0 0 0 (Route.bc part170) (Route.bc part170))
theorem route_6_11_18 : Route 6 11 18 36 0 0 0 := part171
private theorem part172 : Route 3 3 8 2 2 6 3 :=
  (Route.split 3 3 4 4 1 1 1 1 3 3 3 part114 part114)
private theorem part173 : Route 1 3 3 0 2 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 0 0 2 1 1 1 (Route.bc part16) (Route.bc part17)))
private theorem part174 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part17)))))
private theorem part175 : Route 2 3 3 1 1 2 2 :=
  (Route.split 2 3 1 2 0 1 0 1 1 1 2 (Route.bc (Route.ab part52)) (Route.bc part174))
private theorem part176 : Route 3 3 3 1 1 3 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 2 0 1 1 2 2 2 1 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part175)))))
private theorem part177 : Route 3 3 7 2 2 6 3 :=
  (Route.split 3 3 3 4 1 1 1 1 3 3 3 part176 part114)
private theorem part178 : Route 3 3 11 3 3 9 2 :=
  (Route.split 3 3 4 7 1 2 1 2 3 6 2 part114 part177)
private theorem part179 : Route 3 3 19 5 5 15 0 :=
  (Route.split 3 3 8 11 2 3 2 3 6 9 0 part172 part178)
private theorem part180 : Route 3 6 19 10 30 0 0 :=
  (Route.bc (Route.split 3 19 3 3 5 5 15 15 0 0 0 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part179))))
private theorem part181 : Route 6 6 19 20 0 20 0 :=
  (Route.bc (Route.split 6 19 3 3 10 10 0 0 0 0 20 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part180))))
private theorem part182 : Route 6 12 19 40 0 0 0 :=
  (Route.bc (Route.split 6 19 6 6 20 20 0 0 0 0 0 (Route.bc part181) (Route.bc part181)))
theorem route_6_12_19 : Route 6 12 19 40 0 0 0 := part182
private theorem part183 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part49 part149)
private theorem part184 : Route 2 3 13 2 20 2 0 :=
  (Route.split 2 3 6 7 1 1 9 11 1 1 0 part157 part183)
private theorem part185 : Route 3 3 6 1 2 9 2 :=
  (Route.split 3 3 3 3 1 0 1 1 4 5 2 (Route.bc part24) (Route.bc part161))
private theorem part186 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 0 1 1 0 3 3 2 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part46)))
private theorem part187 : Route 3 3 7 2 2 10 1 :=
  (Route.split 3 3 3 4 1 1 1 1 4 6 1 (Route.bc part24) part186)
private theorem part188 : Route 3 3 13 3 4 19 0 :=
  (Route.split 3 3 6 7 1 2 2 2 9 10 0 part185 part187)
private theorem part189 : Route 3 5 13 5 6 17 0 :=
  (Route.bc (Route.split 3 13 2 3 2 3 2 4 0 0 17 (Route.bc (Route.ab part184)) (Route.bc part188)))
private theorem part190 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part32) part68)
private theorem part191 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part116)))
private theorem part192 : Route 3 4 5 3 1 3 3 :=
  (Route.split 3 4 2 3 1 2 1 0 1 2 3 (Route.bc (Route.ab part149)) (Route.bc part191))
private theorem part193 : Route 3 5 6 3 2 6 3 :=
  (Route.split 3 5 2 4 0 3 1 1 3 3 3 (Route.bc (Route.ab part190)) (Route.bc part192))
private theorem part194 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part6 part15)
private theorem part195 : Route 1 2 3 0 1 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 0 2 (Route.bc part194) (Route.bc part2)))
private theorem part196 : Route 2 3 3 0 4 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 2 2 1 2 1 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part75))))
private theorem part197 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part6)) part1)
private theorem part198 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part197) (Route.bc part2)))
private theorem part199 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part2) (Route.bc part198))
private theorem part200 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part6 (Route.ab part7))
private theorem part201 : Route 1 2 3 1 2 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part200)))
private theorem part202 : Route 1 3 3 1 3 0 1 :=
  (Route.split 1 3 1 2 0 1 1 2 0 0 1 (Route.bc part2) (Route.bc part201))
private theorem part203 : Route 2 3 3 1 3 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 0 0 2 1 3 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part202)))))
private theorem part204 : Route 3 3 4 1 1 6 3 :=
  (Route.split 3 3 2 2 0 1 1 0 3 3 3 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part203)))
private theorem part205 : Route 3 3 7 2 2 10 2 :=
  (Route.split 3 3 3 4 1 1 1 1 4 6 2 (Route.bc part176) part204)
private theorem part206 : Route 3 5 7 3 3 9 3 :=
  (Route.bc (Route.split 3 7 2 3 1 2 1 2 1 2 9 (Route.bc (Route.ab part183)) (Route.bc part205)))
private theorem part207 : Route 3 5 13 6 5 15 0 :=
  (Route.split 3 5 6 7 3 3 2 3 6 9 0 part193 part206)
private theorem part208 : Route 5 6 13 11 32 0 0 :=
  (Route.bc (Route.split 5 13 3 3 5 6 17 15 0 0 0 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part207))))
private theorem part209 : Route 6 10 13 22 0 21 0 :=
  (Route.bc (Route.split 6 13 5 5 11 11 0 0 0 0 21 (Route.bc (Route.ab part208)) (Route.bc (Route.ab part208))))
private theorem part210 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part116))))
private theorem part211 : Route 3 3 6 1 1 6 4 :=
  (Route.split 3 3 3 3 0 1 1 0 3 3 4 part161 part210)
private theorem part212 : Route 3 3 10 2 2 9 3 :=
  (Route.split 3 3 4 6 1 1 1 1 3 6 3 part114 part211)
private theorem part213 : Route 2 2 3 1 2 2 0 :=
  (Route.bc (Route.split 2 3 1 1 0 1 2 0 0 0 2 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part69))))
private theorem part214 : Route 2 3 3 1 4 0 2 :=
  (Route.split 2 3 1 2 0 1 2 2 0 0 2 (Route.bc (Route.ab part198)) (Route.bc part213))
private theorem part215 : Route 3 3 5 1 1 5 4 :=
  (Route.split 3 3 2 3 1 0 0 1 2 3 4 (Route.bc (Route.ab part214)) part161)
private theorem part216 : Route 3 3 10 3 2 8 2 :=
  (Route.split 3 3 5 5 2 1 1 1 3 5 2 part122 part215)
private theorem part217 : Route 3 6 10 5 4 6 5 :=
  (Route.bc (Route.split 3 10 3 3 2 3 2 2 3 2 6 (Route.bc part212) (Route.bc part216)))
private theorem part218 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part198)) (Route.bc part32))
private theorem part219 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part218)) part161)
private theorem part220 : Route 3 5 7 3 2 8 3 :=
  (Route.split 3 5 3 4 0 3 1 1 5 3 3 (Route.bc part219) (Route.bc part192))
private theorem part221 : Route 3 7 10 6 6 5 5 :=
  (Route.split 3 7 5 5 3 3 4 2 2 3 5 (Route.bc part152) (Route.bc part220))
private theorem part222 : Route 3 10 13 11 10 10 0 :=
  (Route.split 3 10 6 7 5 6 4 6 5 5 0 (Route.bc part217) (Route.bc part221))
private theorem part223 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part68)))
private theorem part224 : Route 3 3 8 3 2 10 0 :=
  (Route.split 3 3 4 4 3 0 1 1 3 7 0 part165 part223)
private theorem part225 : Route 3 3 13 3 3 19 0 :=
  (Route.split 3 3 5 8 0 3 1 2 9 10 0 part162 part224)
private theorem part226 : Route 3 5 13 5 5 17 0 :=
  (Route.bc (Route.split 3 13 2 3 2 3 2 3 0 0 17 (Route.bc (Route.ab part184)) (Route.bc part225)))
private theorem part227 : Route 3 10 13 10 11 12 0 :=
  (Route.bc (Route.split 3 13 5 5 5 5 6 5 0 0 12 (Route.bc part189) (Route.bc part226)))
private theorem part228 : Route 6 10 13 21 0 22 0 :=
  (Route.ab (Route.bc (Route.split 10 13 3 3 11 10 10 12 0 0 0 (Route.bc (Route.ab part222)) (Route.bc (Route.ab part227)))))
private theorem part229 : Route 6 13 20 43 0 0 0 :=
  (Route.split 6 13 10 10 22 21 0 0 0 0 0 (Route.bc part209) (Route.bc part228))
theorem route_6_13_20 : Route 6 13 20 43 0 0 0 := part229
private theorem part230 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part113)))))
private theorem part231 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part230))))
private theorem part232 : Route 3 4 6 2 2 5 5 :=
  (Route.split 3 4 3 3 1 1 1 1 2 3 5 (Route.bc part186) (Route.bc part204))
private theorem part233 : Route 3 4 10 3 3 8 4 :=
  (Route.split 3 4 4 6 1 2 1 2 3 5 4 part231 part232)
private theorem part234 : Route 3 7 10 5 5 6 7 :=
  (Route.bc (Route.split 3 10 3 4 2 3 2 3 3 4 6 (Route.bc part212) (Route.bc part233)))
private theorem part235 : Route 3 10 14 11 11 12 0 :=
  (Route.split 3 10 7 7 6 5 6 5 5 7 0 (Route.bc part221) (Route.bc part234))
private theorem part236 : Route 2 3 5 1 5 0 3 :=
  (Route.split 2 3 2 3 0 1 2 3 0 0 3 (Route.bc part92) part203)
private theorem part237 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 2 3 0 1 2 3 1 0 2 (Route.bc part123) part116)
private theorem part238 : Route 3 4 5 2 1 4 5 :=
  (Route.bc (Route.split 3 5 2 2 1 1 0 1 3 2 4 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part237))))
private theorem part239 : Route 3 5 7 3 2 9 3 :=
  (Route.split 3 5 3 4 1 2 1 1 4 5 3 (Route.bc part215) (Route.bc part238))
private theorem part240 : Route 3 4 7 2 2 10 2 :=
  (Route.bc (Route.split 3 7 2 2 1 1 1 1 1 1 10 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part183))))
private theorem part241 : Route 3 6 7 3 3 9 3 :=
  (Route.bc (Route.split 3 7 2 4 1 2 1 2 1 2 9 (Route.bc (Route.ab part183)) (Route.bc part240)))
private theorem part242 : Route 3 7 11 6 5 6 6 :=
  (Route.split 3 7 5 6 3 3 2 3 3 3 6 (Route.bc part239) (Route.bc part241))
private theorem part243 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part161 part161)
private theorem part244 : Route 3 4 6 3 3 3 3 :=
  (Route.split 3 4 2 4 1 2 1 2 1 2 3 (Route.bc (Route.ab part149)) part89)
private theorem part245 : Route 3 6 7 3 5 8 3 :=
  (Route.split 3 6 3 4 0 3 2 3 5 3 3 (Route.bc part243) (Route.bc part244))
private theorem part246 : Route 3 7 11 6 7 6 5 :=
  (Route.split 3 7 5 6 3 3 2 5 3 3 5 (Route.bc part220) (Route.bc part245))
private theorem part247 : Route 3 11 14 12 12 11 0 :=
  (Route.split 3 11 7 7 6 6 5 7 6 5 0 (Route.bc part242) (Route.bc part246))
private theorem part248 : Route 3 14 21 23 23 0 0 :=
  (Route.split 3 14 10 11 11 12 11 12 0 0 0 (Route.bc part235) (Route.bc part247))
private theorem part249 : Route 6 14 21 46 0 0 0 :=
  (Route.ab (Route.bc (Route.split 14 21 3 3 23 23 0 0 0 0 0 (Route.bc (Route.ab part248)) (Route.bc (Route.ab part248)))))
theorem route_6_14_21 : Route 6 14 21 46 0 0 0 := part249
private theorem part250 : Route 3 4 7 2 2 6 5 :=
  (Route.split 3 4 3 4 1 1 1 1 3 3 5 (Route.bc part204) part231)
private theorem part251 : Route 3 4 11 3 3 9 4 :=
  (Route.split 3 4 4 7 1 2 1 2 3 6 4 part231 part250)
private theorem part252 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part68 part116)
private theorem part253 : Route 3 4 6 2 2 5 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 1 2 2 5 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part252))))
private theorem part254 : Route 3 4 11 3 5 9 3 :=
  (Route.split 3 4 5 6 1 2 3 2 4 5 3 part151 part253)
private theorem part255 : Route 3 8 11 6 8 6 7 :=
  (Route.bc (Route.split 3 11 4 4 3 3 3 5 4 3 6 (Route.bc part251) (Route.bc part254)))
private theorem part256 : Route 3 11 15 12 13 13 0 :=
  (Route.split 3 11 7 8 6 6 5 8 6 7 0 (Route.bc part242) (Route.bc part255))
private theorem part257 : Route 3 3 6 1 2 6 4 :=
  (Route.split 3 3 3 3 0 1 1 1 3 3 4 part161 part176)
private theorem part258 : Route 3 6 7 3 4 8 4 :=
  (Route.split 3 6 3 4 1 2 2 2 4 4 4 (Route.bc part257) (Route.bc part253))
private theorem part259 : Route 3 7 11 6 6 7 5 :=
  (Route.split 3 7 5 6 3 3 2 4 3 4 5 (Route.bc part220) (Route.bc part258))
private theorem part260 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 1 3 2 5 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part237))))
private theorem part261 : Route 3 5 8 3 3 10 3 :=
  (Route.split 3 5 4 4 1 2 2 1 5 5 3 (Route.bc part260) (Route.bc part238))
private theorem part262 : Route 2 3 3 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part199)))))
private theorem part263 : Route 3 3 4 1 0 6 3 :=
  (Route.split 3 3 2 2 0 1 0 0 4 2 3 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part116)))
private theorem part264 : Route 3 4 6 2 1 5 5 :=
  (Route.split 3 4 3 3 1 1 0 1 3 2 5 (Route.bc part263) (Route.bc part186))
private theorem part265 : Route 3 6 8 4 3 9 3 :=
  (Route.split 3 6 4 4 2 2 2 1 4 5 3 (Route.bc part253) (Route.bc part264))
private theorem part266 : Route 3 8 11 7 6 6 6 :=
  (Route.split 3 8 5 6 3 4 3 3 3 3 6 (Route.bc part261) (Route.bc part265))
private theorem part267 : Route 3 11 15 13 12 11 0 :=
  (Route.split 3 11 7 8 6 7 6 6 5 6 0 (Route.bc part259) (Route.bc part266))
private theorem part268 : Route 6 11 15 25 0 24 0 :=
  (Route.ab (Route.bc (Route.split 11 15 3 3 12 13 13 11 0 0 0 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part267)))))
private theorem part269 : Route 3 3 7 1 2 11 2 :=
  (Route.split 3 3 3 4 0 1 1 1 5 6 2 (Route.bc part161) part186)
private theorem part270 : Route 3 5 7 2 3 10 3 :=
  (Route.bc (Route.split 3 7 2 3 1 1 1 2 1 2 10 (Route.bc (Route.ab part183)) (Route.bc part269)))
private theorem part271 : Route 5 6 7 5 18 0 6 :=
  (Route.bc (Route.split 5 7 3 3 3 2 8 10 3 3 0 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part270))))
private theorem part272 : Route 3 6 7 3 3 8 4 :=
  (Route.split 3 6 3 4 1 2 1 2 4 4 4 (Route.bc part211) (Route.bc part253))
private theorem part273 : Route 6 6 7 6 0 17 7 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 3 3 8 9 4 3 0 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part241)))))
private theorem part274 : Route 6 7 11 11 0 13 12 :=
  (Route.split 6 7 5 6 5 6 0 0 6 7 12 (Route.bc (Route.ab part271)) (Route.bc part273))
private theorem part275 : Route 4 5 6 3 8 10 0 :=
  (Route.split 4 5 3 3 1 2 5 3 5 5 0 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part145)))
private theorem part276 : Route 5 6 8 6 20 0 5 :=
  (Route.split 5 6 4 4 3 3 10 10 0 0 5 (Route.bc (Route.ab part275)) (Route.bc (Route.ab part275)))
private theorem part277 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part68) (Route.bc part116))
private theorem part278 : Route 3 4 6 2 10 5 0 :=
  (Route.bc (Route.split 3 6 2 2 1 1 5 5 0 0 5 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part277))))
private theorem part279 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part82) (Route.bc part83)))
private theorem part280 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part76)))))
private theorem part281 : Route 3 3 4 2 1 3 2 :=
  (Route.split 3 3 2 2 1 1 0 1 2 1 2 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part102)))
private theorem part282 : Route 3 4 6 3 9 3 0 :=
  (Route.split 3 4 3 3 1 2 6 3 1 2 0 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part281)))
private theorem part283 : Route 4 6 6 5 8 0 7 :=
  (Route.split 4 6 3 3 2 3 5 3 0 0 7 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part282)))
private theorem part284 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part32 part92)
private theorem part285 : Route 2 4 6 0 14 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 7 0 0 5 (Route.bc (Route.ab part284)) (Route.bc (Route.ab part284))))
private theorem part286 : Route 4 4 6 1 8 13 0 :=
  (Route.bc (Route.split 4 6 2 2 1 0 3 5 0 0 13 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part285))))
private theorem part287 : Route 4 6 6 2 11 0 12 :=
  (Route.split 4 6 2 4 1 1 3 8 0 0 12 (Route.bc (Route.ab part95)) (Route.bc part286))
private theorem part288 : Route 6 6 8 7 0 19 6 :=
  (Route.split 6 6 4 4 5 2 0 0 7 12 6 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part287)))
private theorem part289 : Route 6 8 11 13 0 11 13 :=
  (Route.split 6 8 5 6 6 7 0 0 5 6 13 (Route.bc (Route.ab part276)) (Route.bc part288))
private theorem part290 : Route 6 11 15 24 0 25 0 :=
  (Route.split 6 11 7 8 11 13 0 0 12 13 0 (Route.bc part274) (Route.bc part289))
private theorem part291 : Route 6 15 22 49 0 0 0 :=
  (Route.split 6 15 11 11 25 24 0 0 0 0 0 (Route.bc part268) (Route.bc part290))
theorem route_6_15_22 : Route 6 15 22 49 0 0 0 := part291
private theorem part292 : Route 1 3 5 0 6 0 2 :=
  (Route.split 1 3 2 3 0 0 2 4 0 0 2 (Route.bc part13) part199)
private theorem part293 : Route 2 3 5 0 6 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 6 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part292)))))
private theorem part294 : Route 3 4 5 0 1 6 7 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 0 3 4 6 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part293))))
private theorem part295 : Route 3 5 8 3 2 10 3 :=
  (Route.split 3 5 4 4 0 3 1 1 7 3 3 (Route.bc part294) (Route.bc part192))
private theorem part296 : Route 3 5 6 3 3 3 5 :=
  (Route.split 3 5 2 4 1 2 1 2 1 2 5 (Route.bc (Route.ab part103)) (Route.bc part104))
private theorem part297 : Route 3 6 8 3 5 10 3 :=
  (Route.split 3 6 3 5 0 3 2 3 5 5 3 (Route.bc part243) (Route.bc part296))
private theorem part298 : Route 3 8 11 6 7 6 7 :=
  (Route.split 3 8 5 6 3 3 2 5 3 3 7 (Route.bc part295) (Route.bc part297))
private theorem part299 : Route 3 5 6 2 2 5 6 :=
  (Route.bc (Route.split 3 6 2 3 1 1 1 1 2 4 5 (Route.bc (Route.ab part252)) (Route.bc part211)))
private theorem part300 : Route 3 6 8 3 3 10 4 :=
  (Route.split 3 6 3 5 1 2 1 2 4 6 4 (Route.bc part211) (Route.bc part299))
private theorem part301 : Route 3 8 12 7 6 7 6 :=
  (Route.split 3 8 6 6 4 3 3 3 3 4 6 (Route.bc part265) (Route.bc part300))
private theorem part302 : Route 3 8 23 13 13 13 0 :=
  (Route.split 3 8 11 12 6 7 7 6 6 7 0 part298 part301)
private theorem part303 : Route 3 16 23 26 26 0 0 :=
  (Route.bc (Route.split 3 23 8 8 13 13 13 13 0 0 0 (Route.bc part302) (Route.bc part302)))
private theorem part304 : Route 6 16 23 52 0 0 0 :=
  (Route.ab (Route.bc (Route.split 16 23 3 3 26 26 0 0 0 0 0 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part303)))))
theorem route_6_16_23 : Route 6 16 23 52 0 0 0 := part304
private theorem part305 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part32) (Route.bc part32))
private theorem part306 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part149)))
private theorem part307 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part305)) part306)
private theorem part308 : Route 3 4 12 3 3 12 3 :=
  (Route.split 3 4 6 6 1 2 1 2 7 5 3 part307 part253)
private theorem part309 : Route 3 4 8 2 2 6 5 :=
  (Route.split 3 4 4 4 1 1 1 1 3 3 5 part231 part231)
private theorem part310 : Route 3 4 12 3 3 9 4 :=
  (Route.split 3 4 4 8 1 2 1 2 3 6 4 part231 part309)
private theorem part311 : Route 4 6 12 6 21 0 7 :=
  (Route.bc (Route.split 4 12 3 3 3 3 12 9 3 4 0 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part310))))
private theorem part312 : Route 6 8 12 12 0 15 14 :=
  (Route.bc (Route.split 6 12 4 4 6 6 0 0 7 7 15 (Route.bc (Route.ab part311)) (Route.bc (Route.ab part311))))
private theorem part313 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab (Route.bc part14))))))
private theorem part314 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part313))))
private theorem part315 : Route 3 3 5 0 3 7 3 :=
  (Route.split 3 3 2 3 0 0 1 2 3 4 3 (Route.bc (Route.ab part68)) (Route.bc part314))
private theorem part316 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part3) part121)
private theorem part317 : Route 2 3 5 2 7 0 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 1 0 0 0 0 7 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part316)))))
private theorem part318 : Route 3 3 5 3 0 6 0 :=
  (Route.bc (Route.split 3 5 1 2 1 2 0 0 0 0 6 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part317))))
private theorem part319 : Route 3 5 6 3 13 3 0 :=
  (Route.split 3 5 3 3 0 3 7 6 3 0 0 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part318)))
private theorem part320 : Route 3 3 6 1 6 9 0 :=
  (Route.split 3 3 3 3 1 0 3 3 4 5 0 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part161)))
private theorem part321 : Route 3 5 6 2 14 5 0 :=
  (Route.bc (Route.split 3 6 2 3 1 1 5 9 0 0 5 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part320))))
private theorem part322 : Route 5 6 6 5 8 0 11 :=
  (Route.split 5 6 3 3 3 2 3 5 0 0 11 (Route.bc (Route.ab part319)) (Route.bc (Route.ab part321)))
private theorem part323 : Route 5 6 6 4 10 0 12 :=
  (Route.bc (Route.split 5 6 3 3 2 2 5 5 6 6 0 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part299))))
private theorem part324 : Route 5 6 12 9 18 0 7 :=
  (Route.split 5 6 6 6 5 4 8 10 0 0 7 part322 part323)
private theorem part325 : Route 6 9 12 15 0 12 14 :=
  (Route.bc (Route.split 6 12 4 5 6 9 0 0 7 7 12 (Route.bc (Route.ab part311)) (Route.bc (Route.ab part324))))
private theorem part326 : Route 6 12 17 27 0 28 0 :=
  (Route.split 6 12 8 9 12 15 0 0 14 14 0 (Route.bc part312) (Route.bc part325))
private theorem part327 : Route 3 3 8 0 2 14 3 :=
  (Route.split 3 3 4 4 0 0 1 1 7 7 3 part223 part223)
private theorem part328 : Route 2 3 3 2 3 0 0 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 1 0 0 0 0 3 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part121)))))
private theorem part329 : Route 3 3 3 3 0 0 2 :=
  (Route.split 3 3 1 2 1 2 0 0 0 0 2 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part328)))
private theorem part330 : Route 3 3 5 3 1 5 0 :=
  (Route.split 3 3 2 3 0 3 1 0 3 2 0 (Route.bc (Route.ab part68)) (Route.bc part329))
private theorem part331 : Route 3 3 9 3 2 12 0 :=
  (Route.split 3 3 4 5 0 3 1 1 7 5 0 part223 part330)
private theorem part332 : Route 3 3 17 3 4 26 0 :=
  (Route.split 3 3 8 9 0 3 2 2 14 12 0 part327 part331)
private theorem part333 : Route 3 3 4 1 1 5 3 :=
  (Route.split 3 3 2 2 1 0 0 1 2 3 3 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part196)))
private theorem part334 : Route 3 3 8 2 1 11 2 :=
  (Route.split 3 3 4 4 1 1 1 0 5 6 2 part333 part263)
private theorem part335 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part3) (Route.bc part17))
private theorem part336 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part305))))
private theorem part337 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part2)) (Route.bc part17))
private theorem part338 : Route 3 3 3 1 1 3 3 :=
  (Route.split 3 3 1 2 0 1 1 0 1 2 3 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part116)))
private theorem part339 : Route 3 3 5 2 1 5 2 :=
  (Route.split 3 3 2 3 1 1 0 1 2 3 2 (Route.bc (Route.ab part116)) part338)
private theorem part340 : Route 3 3 9 2 2 11 2 :=
  (Route.split 3 3 4 5 0 2 1 1 6 5 2 part336 part339)
private theorem part341 : Route 3 3 17 4 3 22 0 :=
  (Route.split 3 3 8 9 2 2 1 2 11 11 0 part334 part340)
private theorem part342 : Route 3 6 17 7 48 0 0 :=
  (Route.bc (Route.split 3 17 3 3 3 4 26 22 0 0 0 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part341))))
private theorem part343 : Route 6 6 17 14 0 41 0 :=
  (Route.bc (Route.split 6 17 3 3 7 7 0 0 0 0 41 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part342))))
private theorem part344 : Route 6 12 17 28 0 27 0 :=
  (Route.bc (Route.split 6 17 6 6 14 14 0 0 0 0 27 (Route.bc part343) (Route.bc part343)))
private theorem part345 : Route 6 17 24 55 0 0 0 :=
  (Route.split 6 17 12 12 27 28 0 0 0 0 0 (Route.bc part326) (Route.bc part344))
theorem route_6_17_24 : Route 6 17 24 55 0 0 0 := part345
private theorem part346 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part32) part218)
private theorem part347 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part346))))
private theorem part348 : Route 3 4 9 2 2 12 3 :=
  (Route.split 3 4 4 5 1 1 1 1 5 7 3 (Route.bc part306) part347)
private theorem part349 : Route 3 5 9 3 3 11 3 :=
  (Route.split 3 5 3 6 0 3 1 2 5 6 3 (Route.bc part219) part193)
private theorem part350 : Route 3 9 9 5 5 6 9 :=
  (Route.split 3 9 4 5 2 3 2 3 3 3 9 (Route.bc part348) (Route.bc part349))
private theorem part351 : Route 3 9 13 7 7 9 7 :=
  (Route.split 3 9 4 9 2 5 2 5 3 6 7 (Route.bc part348) part350)
private theorem part352 : Route 3 4 6 1 1 6 6 :=
  (Route.split 3 4 3 3 0 1 1 0 3 3 6 (Route.bc part223) (Route.bc part263))
private theorem part353 : Route 3 6 9 3 3 12 4 :=
  (Route.split 3 6 4 5 1 2 1 2 6 6 4 (Route.bc part352) (Route.bc part299))
private theorem part354 : Route 3 4 7 2 1 6 5 :=
  (Route.split 3 4 3 4 1 1 0 1 3 3 5 (Route.bc part263) part231)
private theorem part355 : Route 3 3 5 1 2 7 2 :=
  (Route.split 3 3 2 3 0 1 1 1 3 4 2 (Route.bc (Route.ab part68)) (Route.bc part24))
private theorem part356 : Route 3 5 7 2 3 6 6 :=
  (Route.split 3 5 3 4 1 1 2 1 2 4 6 (Route.bc part355) (Route.bc part347))
private theorem part357 : Route 3 7 9 4 4 11 4 :=
  (Route.split 3 7 4 5 2 2 1 3 5 6 4 (Route.bc part354) (Route.bc part356))
private theorem part358 : Route 3 9 13 7 7 8 8 :=
  (Route.split 3 9 6 7 3 4 3 4 4 4 8 (Route.bc part353) (Route.bc part357))
private theorem part359 : Route 6 9 13 14 0 17 15 :=
  (Route.ab (Route.bc (Route.split 9 13 3 3 7 7 9 8 7 8 0 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part358)))))
private theorem part360 : Route 6 9 25 29 0 29 0 :=
  (Route.split 6 9 12 13 15 14 0 0 12 17 0 part325 part359)
private theorem part361 : Route 6 18 25 58 0 0 0 :=
  (Route.bc (Route.split 6 25 9 9 29 29 0 0 0 0 0 (Route.bc part360) (Route.bc part360)))
theorem route_6_18_25 : Route 6 18 25 58 0 0 0 := part361
private theorem part362 : Route 3 3 7 2 4 10 0 :=
  (Route.split 3 3 3 4 1 1 2 2 4 6 0 (Route.bc (Route.ab part24)) part280)
private theorem part363 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part6)))
private theorem part364 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 1 (Route.bc part7) (Route.bc part363))
private theorem part365 : Route 1 2 3 1 1 0 1 :=
  (Route.split 1 2 1 2 0 1 0 1 0 0 1 (Route.bc part33) part364)
private theorem part366 : Route 2 2 3 1 1 1 2 :=
  (Route.bc (Route.split 2 3 1 1 0 1 1 0 1 1 1 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part365))))
private theorem part367 : Route 2 3 3 1 2 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 2 1 (Route.bc (Route.ab part17)) (Route.bc part366)))
private theorem part368 : Route 2 3 7 2 4 6 0 :=
  (Route.split 2 3 3 4 1 1 2 2 3 3 0 (Route.bc part367) part76)
private theorem part369 : Route 3 4 7 4 12 2 0 :=
  (Route.bc (Route.split 3 7 2 2 2 2 6 6 0 0 2 (Route.bc (Route.ab part368)) (Route.bc (Route.ab part368))))
private theorem part370 : Route 3 7 7 6 22 0 0 :=
  (Route.split 3 7 3 4 2 4 10 12 0 0 0 (Route.bc (Route.ab part362)) (Route.bc part369))
private theorem part371 : Route 4 4 4 2 2 2 7 :=
  (Route.split 4 4 2 2 1 1 1 1 1 1 7 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part137)))
private theorem part372 : Route 4 4 7 4 3 12 0 :=
  (Route.split 4 4 3 4 2 2 1 2 5 7 0 (Route.bc (Route.ab part88)) (Route.bc part371))
private theorem part373 : Route 4 7 7 7 21 0 0 :=
  (Route.split 4 7 3 4 3 4 9 12 0 0 0 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part372)))
private theorem part374 : Route 7 7 7 13 0 0 15 :=
  (Route.split 7 7 3 4 6 7 0 0 0 0 15 (Route.bc (Route.ab part370)) (Route.bc (Route.ab part373)))
private theorem part375 : Route 1 3 7 1 11 1 0 :=
  (Route.split 1 3 3 4 1 0 5 6 0 1 0 part10 part335)
private theorem part376 : Route 1 1 7 0 2 5 0 :=
  (Route.split 1 1 3 4 0 0 1 1 2 3 0 part2 part82)
private theorem part377 : Route 1 2 7 0 10 2 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 5 5 0 0 2 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part376))))
private theorem part378 : Route 1 2 7 1 5 1 0 :=
  (Route.split 1 2 3 4 0 1 2 3 1 0 0 part17 part55)
private theorem part379 : Route 1 4 7 1 15 1 0 :=
  (Route.bc (Route.split 1 7 2 2 0 1 10 5 0 0 1 (Route.bc part377) (Route.bc part378)))
private theorem part380 : Route 1 7 7 2 26 0 0 :=
  (Route.split 1 7 3 4 1 1 11 15 0 0 0 (Route.bc part375) (Route.bc part379))
private theorem part381 : Route 2 7 7 4 24 0 0 :=
  (Route.ab (Route.bc (Route.split 7 7 1 1 2 2 0 0 0 0 24 (Route.bc (Route.ab part380)) (Route.bc (Route.ab part380)))))
private theorem part382 : Route 4 7 7 8 20 0 0 :=
  (Route.ab (Route.bc (Route.split 7 7 2 2 4 4 0 0 0 0 20 (Route.bc (Route.ab part381)) (Route.bc (Route.ab part381)))))
private theorem part383 : Route 7 7 8 15 0 0 13 :=
  (Route.split 7 7 4 4 7 8 0 0 0 0 13 (Route.bc (Route.ab part373)) (Route.bc (Route.ab part382)))
private theorem part384 : Route 7 7 15 28 0 0 0 :=
  (Route.split 7 7 7 8 13 15 0 0 0 0 0 part374 part383)
theorem route_7_7_15 : Route 7 7 15 28 0 0 0 := part384
private theorem part385 : Route 3 4 4 2 6 1 2 :=
  (Route.bc (Route.split 3 4 2 2 1 1 3 3 1 1 1 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part76))))
private theorem part386 : Route 3 4 7 3 12 3 0 :=
  (Route.split 3 4 3 4 1 2 6 6 1 2 0 (Route.bc (Route.ab part280)) (Route.bc part385))
private theorem part387 : Route 2 3 4 1 2 4 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 2 1 (Route.bc part75) (Route.bc part366))
private theorem part388 : Route 3 4 4 2 7 1 2 :=
  (Route.bc (Route.split 3 4 2 2 1 1 3 4 1 1 1 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part387))))
private theorem part389 : Route 3 4 7 3 13 3 0 :=
  (Route.split 3 4 3 4 1 2 6 7 1 2 0 (Route.bc (Route.ab part280)) (Route.bc part388))
private theorem part390 : Route 3 7 8 6 25 0 0 :=
  (Route.split 3 7 4 4 3 3 12 13 0 0 0 (Route.bc part386) (Route.bc part389))
private theorem part391 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part102)) part314)
private theorem part392 : Route 3 4 5 3 2 1 4 :=
  (Route.split 3 4 2 3 2 1 0 2 0 1 4 (Route.bc (Route.ab part87)) (Route.bc part280))
private theorem part393 : Route 3 5 7 4 6 7 0 :=
  (Route.split 3 5 3 4 1 3 4 2 3 4 0 (Route.bc (Route.ab part391)) (Route.bc part392))
private theorem part394 : Route 3 3 7 3 2 8 0 :=
  (Route.split 3 3 3 4 0 3 1 1 5 3 0 (Route.bc part161) part165)
private theorem part395 : Route 3 7 8 7 8 0 4 :=
  (Route.split 3 7 3 5 3 4 2 6 0 0 4 (Route.bc part394) (Route.bc part393))
private theorem part396 : Route 3 7 13 11 14 0 0 :=
  (Route.split 3 7 5 8 4 7 6 8 0 0 0 (Route.bc part393) part395)
private theorem part397 : Route 1 3 7 0 6 5 0 :=
  (Route.split 1 3 3 4 0 0 3 3 2 3 0 (Route.bc part14) part279)
private theorem part398 : Route 2 3 7 0 6 10 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 5 5 0 0 6 (Route.bc (Route.ab part397)) (Route.bc (Route.ab part397)))))
private theorem part399 : Route 3 3 7 3 3 7 0 :=
  (Route.split 3 3 3 4 0 3 2 1 4 3 0 (Route.bc part314) part165)
private theorem part400 : Route 3 5 7 3 17 3 0 :=
  (Route.bc (Route.split 3 7 2 3 0 3 10 7 0 0 3 (Route.bc (Route.ab part398)) (Route.bc (Route.ab part399))))
private theorem part401 : Route 5 6 7 6 6 14 0 :=
  (Route.bc (Route.split 5 7 3 3 3 3 3 3 0 0 14 (Route.bc (Route.ab part400)) (Route.bc (Route.ab part400))))
private theorem part402 : Route 2 3 5 1 8 2 0 :=
  (Route.split 2 3 2 3 1 0 2 6 1 1 0 (Route.bc (Route.ab part70)) part50)
private theorem part403 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133))))
private theorem part404 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part403) part32)
private theorem part405 : Route 2 2 5 2 1 2 0 :=
  (Route.split 2 2 2 3 1 1 0 1 1 1 0 part21 part22)
private theorem part406 : Route 2 4 5 2 9 1 0 :=
  (Route.bc (Route.split 2 5 2 2 0 2 7 2 0 0 1 (Route.bc (Route.ab part404)) (Route.bc (Route.ab part405))))
private theorem part407 : Route 2 5 7 3 17 0 0 :=
  (Route.split 2 5 3 4 1 2 8 9 0 0 0 (Route.bc part402) (Route.bc part406))
private theorem part408 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part21 part75)
private theorem part409 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part33 part2)
private theorem part410 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part409) (Route.bc part409)))
private theorem part411 : Route 2 2 5 0 2 8 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 0 4 4 0 0 2 (Route.bc (Route.ab part410)) (Route.bc (Route.ab part410)))))
private theorem part412 : Route 2 4 5 1 11 1 1 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 8 1 0 1 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part411))))
private theorem part413 : Route 2 5 7 2 18 2 0 :=
  (Route.split 2 5 3 4 1 1 7 11 1 1 0 (Route.bc part103) (Route.bc part412))
private theorem part414 : Route 4 5 7 5 15 2 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 3 2 0 2 0 0 15 (Route.bc (Route.ab part407)) (Route.bc (Route.ab part413)))))
private theorem part415 : Route 5 7 7 8 5 0 12 :=
  (Route.split 5 7 3 4 3 5 3 2 0 0 12 (Route.bc (Route.ab part400)) (Route.bc (Route.ab part414)))
private theorem part416 : Route 5 7 13 14 11 0 6 :=
  (Route.split 5 7 6 7 6 8 6 5 0 0 6 (Route.bc part401) part415)
private theorem part417 : Route 7 8 13 25 0 0 6 :=
  (Route.bc (Route.split 7 13 3 5 11 14 0 0 0 6 0 (Route.bc (Route.ab part396)) (Route.bc (Route.ab part416))))
private theorem part418 : Route 7 8 16 31 0 0 0 :=
  (Route.split 7 8 3 13 6 25 0 0 0 0 0 (Route.bc (Route.ab part390)) part417)
theorem route_7_8_16 : Route 7 8 16 31 0 0 0 := part418
private theorem part419 : Route 2 4 7 2 13 2 0 :=
  (Route.split 2 4 3 4 1 1 5 8 1 1 0 (Route.bc part149) part137)
private theorem part420 : Route 2 7 9 4 31 0 0 :=
  (Route.split 2 7 4 5 2 2 13 18 0 0 0 (Route.bc part419) (Route.bc part413))
private theorem part421 : Route 4 7 9 8 27 0 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 4 4 0 0 0 0 27 (Route.bc (Route.ab part420)) (Route.bc (Route.ab part420)))))
private theorem part422 : Route 7 8 9 16 0 19 0 :=
  (Route.bc (Route.split 7 9 4 4 8 8 0 0 0 0 19 (Route.bc (Route.ab part421)) (Route.bc (Route.ab part421))))
private theorem part423 : Route 2 3 3 0 2 1 4 :=
  (Route.split 2 3 1 2 0 0 1 1 0 1 4 (Route.bc (Route.ab part3)) (Route.bc part64))
private theorem part424 : Route 2 3 5 0 4 1 4 :=
  (Route.split 2 3 2 3 0 0 2 2 0 1 4 (Route.bc part92) part423)
private theorem part425 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part70) part68)
private theorem part426 : Route 3 4 5 1 3 3 6 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 2 4 2 3 (Route.bc (Route.ab part424)) (Route.bc (Route.ab part425))))
private theorem part427 : Route 3 5 5 3 4 1 5 :=
  (Route.split 3 5 2 3 0 3 3 1 1 0 5 (Route.bc (Route.ab part106)) (Route.bc part330))
private theorem part428 : Route 3 5 9 4 7 11 0 :=
  (Route.split 3 5 4 5 1 3 3 4 6 5 0 (Route.bc part426) (Route.bc part427))
private theorem part429 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part18 part17)
private theorem part430 : Route 1 2 2 0 1 0 2 :=
  (Route.split 1 2 1 1 0 0 1 0 0 0 2 (Route.bc part363) (Route.bc part33))
private theorem part431 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part6 (Route.ab part6))
private theorem part432 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part431)
private theorem part433 : Route 1 2 3 1 2 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 1 1 0 0 (Route.bc part432) (Route.bc (Route.ab part8))))
private theorem part434 : Route 1 2 5 1 3 0 1 :=
  (Route.split 1 2 2 3 0 1 1 2 0 0 1 part430 part433)
private theorem part435 : Route 2 2 5 1 1 3 2 :=
  (Route.bc (Route.split 2 5 1 1 0 1 1 0 1 1 3 (Route.bc (Route.ab part429)) (Route.bc (Route.ab part434))))
private theorem part436 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part2)
private theorem part437 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 1 0 0 0 0 1 0 part19 part16)
private theorem part438 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 1 3 0 0 0 1 (Route.bc (Route.ab part436)) (Route.bc part437)))
private theorem part439 : Route 2 2 5 1 2 3 1 :=
  (Route.bc (Route.split 2 5 1 1 0 1 1 1 1 0 3 (Route.bc (Route.ab part429)) (Route.bc (Route.ab part438))))
private theorem part440 : Route 2 4 5 2 3 2 3 :=
  (Route.bc (Route.split 2 5 2 2 1 1 1 2 2 1 2 (Route.bc part435) (Route.bc part439)))
private theorem part441 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part429)) (Route.bc part408)))
private theorem part442 : Route 2 5 5 2 4 2 3 :=
  (Route.bc (Route.split 2 5 2 3 1 1 2 2 1 2 2 (Route.bc part439) (Route.bc part441)))
private theorem part443 : Route 2 5 9 4 7 6 0 :=
  (Route.split 2 5 4 5 2 2 3 4 3 3 0 (Route.bc part440) (Route.bc part442))
private theorem part444 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part38 part75)
private theorem part445 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part38 part22)
private theorem part446 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part444) (Route.bc part445)))
private theorem part447 : Route 2 3 3 1 1 1 3 :=
  (Route.bc (Route.split 2 3 1 2 1 0 0 1 1 2 1 (Route.bc (Route.ab part365)) (Route.bc part75)))
private theorem part448 : Route 2 3 5 1 2 2 3 :=
  (Route.split 2 3 2 3 0 1 1 1 1 1 3 (Route.bc part64) part447)
private theorem part449 : Route 2 5 5 2 4 1 4 :=
  (Route.bc (Route.split 2 5 2 3 1 1 2 2 1 3 1 (Route.bc part445) (Route.bc part448)))
private theorem part450 : Route 2 5 9 3 8 7 0 :=
  (Route.split 2 5 4 5 1 2 4 4 3 4 0 (Route.bc part446) (Route.bc part449))
private theorem part451 : Route 4 5 9 7 4 13 0 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 4 3 6 7 0 0 4 (Route.bc (Route.ab part443)) (Route.bc (Route.ab part450)))))
private theorem part452 : Route 5 7 9 11 24 0 0 :=
  (Route.bc (Route.split 5 9 3 4 4 7 11 13 0 0 0 (Route.bc (Route.ab part428)) (Route.bc (Route.ab part451))))
private theorem part453 : Route 7 9 9 19 0 0 16 :=
  (Route.split 7 9 4 5 8 11 0 0 0 0 16 (Route.bc (Route.ab part421)) (Route.bc (Route.ab part452)))
private theorem part454 : Route 7 9 17 35 0 0 0 :=
  (Route.split 7 9 8 9 16 19 0 0 0 0 0 (Route.bc part422) part453)
theorem route_7_9_17 : Route 7 9 17 35 0 0 0 := part454
private theorem part455 : Route 3 5 5 2 3 3 6 :=
  (Route.split 3 5 2 3 1 1 1 2 1 2 6 (Route.bc (Route.ab part103)) (Route.bc part355))
private theorem part456 : Route 3 5 9 4 5 5 4 :=
  (Route.split 3 5 4 5 2 2 2 3 2 3 4 (Route.bc part104) part455)
private theorem part457 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part134) (Route.bc part134))
private theorem part458 : Route 4 4 5 3 0 8 3 :=
  (Route.split 4 4 2 3 0 3 0 0 5 3 3 (Route.bc (Route.ab part457)) (Route.bc (Route.ab part58)))
private theorem part459 : Route 3 4 5 1 4 2 6 :=
  (Route.split 3 4 2 3 0 1 2 2 1 1 6 (Route.bc (Route.ab part85)) (Route.bc part280))
private theorem part460 : Route 4 5 5 2 4 3 9 :=
  (Route.bc (Route.split 4 5 2 3 1 1 2 2 3 6 3 (Route.bc (Route.ab part446)) (Route.bc (Route.ab part459))))
private theorem part461 : Route 4 5 9 5 4 6 6 :=
  (Route.split 4 5 4 5 3 2 0 4 3 3 6 (Route.bc part458) part460)
private theorem part462 : Route 5 7 9 9 11 0 10 :=
  (Route.bc (Route.split 5 9 3 4 4 5 5 6 4 6 0 (Route.bc (Route.ab part456)) (Route.bc (Route.ab part461))))
private theorem part463 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part38 part38)
private theorem part464 : Route 2 4 4 1 4 1 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 2 2 2 1 1 (Route.bc part463) (Route.bc (Route.ab part129))))
private theorem part465 : Route 2 3 4 1 6 2 0 :=
  (Route.split 2 3 2 2 0 1 4 2 1 1 0 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part70)))
private theorem part466 : Route 3 4 4 1 4 1 6 :=
  (Route.split 3 4 2 2 0 1 2 2 1 0 6 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part465)))
private theorem part467 : Route 4 4 5 2 2 9 3 :=
  (Route.split 4 4 2 3 1 1 1 1 3 6 3 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part466)))
private theorem part468 : Route 4 5 7 4 15 5 0 :=
  (Route.split 4 5 3 4 2 2 6 9 2 3 0 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part467)))
private theorem part469 : Route 2 4 5 2 4 1 2 :=
  (Route.bc (Route.split 2 5 2 2 1 1 2 2 1 1 1 (Route.bc part445) (Route.bc part445)))
private theorem part470 : Route 2 5 7 3 7 4 0 :=
  (Route.split 2 5 3 4 1 2 3 4 2 2 0 (Route.bc part425) (Route.bc part469))
private theorem part471 : Route 3 5 7 3 7 9 0 :=
  (Route.split 3 5 3 4 2 1 3 4 3 6 0 (Route.bc (Route.ab part122)) (Route.bc part459))
private theorem part472 : Route 5 5 7 6 4 13 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 3 3 4 9 0 0 4 (Route.bc (Route.ab part470)) (Route.bc (Route.ab part471)))))
private theorem part473 : Route 5 7 9 10 9 0 9 :=
  (Route.split 5 7 4 5 4 6 5 4 0 0 9 (Route.bc (Route.ab part468)) (Route.bc part472))
private theorem part474 : Route 5 7 18 19 20 0 0 :=
  (Route.split 5 7 9 9 9 10 11 9 0 0 0 part462 part473)
private theorem part475 : Route 4 5 7 4 16 4 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 2 2 2 2 0 0 16 (Route.bc (Route.ab part413)) (Route.bc (Route.ab part413)))))
private theorem part476 : Route 1 3 4 0 4 2 1 :=
  (Route.split 1 3 2 2 0 0 2 2 1 1 1 (Route.bc part17) (Route.bc part17))
private theorem part477 : Route 1 3 7 1 6 3 0 :=
  (Route.split 1 3 3 4 1 0 2 4 1 2 0 (Route.bc part27) part476)
private theorem part478 : Route 1 3 3 0 3 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 0 1 2 1 1 1 (Route.bc part432) (Route.bc part17)))
private theorem part479 : Route 1 3 4 1 3 2 0 :=
  (Route.split 1 3 2 2 1 0 1 2 1 1 0 (Route.bc part365) (Route.bc part17))
private theorem part480 : Route 1 3 7 1 6 4 0 :=
  (Route.split 1 3 3 4 0 1 3 3 2 2 0 (Route.bc part478) part479)
private theorem part481 : Route 2 3 7 2 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 1 1 3 4 0 0 5 (Route.bc (Route.ab part477)) (Route.bc (Route.ab part480)))))
private theorem part482 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part52) (Route.bc part52))
private theorem part483 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part149))))
private theorem part484 : Route 3 3 7 2 5 9 0 :=
  (Route.split 3 3 3 4 1 1 2 3 4 5 0 (Route.bc (Route.ab part24)) part483)
private theorem part485 : Route 3 5 7 4 16 3 0 :=
  (Route.bc (Route.split 3 7 2 3 2 2 7 9 0 0 3 (Route.bc (Route.ab part481)) (Route.bc (Route.ab part484))))
private theorem part486 : Route 5 5 7 6 5 14 0 :=
  (Route.bc (Route.split 5 7 2 3 2 4 2 3 0 0 14 (Route.bc (Route.ab part413)) (Route.bc (Route.ab part485))))
private theorem part487 : Route 5 7 9 10 9 0 10 :=
  (Route.split 5 7 4 5 4 6 4 5 0 0 10 (Route.bc (Route.ab part475)) (Route.bc part486))
private theorem part488 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part75)))
private theorem part489 : Route 2 3 7 1 7 6 0 :=
  (Route.split 2 3 3 4 1 0 3 4 2 4 0 (Route.bc part116) part488)
private theorem part490 : Route 3 3 3 1 2 2 3 :=
  (Route.split 3 3 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part102)))
private theorem part491 : Route 1 1 3 0 1 2 1 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 1 part6 part431)
private theorem part492 : Route 1 2 3 1 1 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 0 1 0 1 (Route.bc part491) (Route.bc part8)))
private theorem part493 : Route 1 3 3 1 2 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 1 1 1 1 1 1 (Route.bc part491) (Route.bc part492)))
private theorem part494 : Route 2 3 3 1 2 2 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 1 1 2 2 2 (Route.bc (Route.ab part478)) (Route.bc (Route.ab part493)))))
private theorem part495 : Route 3 3 4 2 3 7 1 :=
  (Route.split 3 3 2 2 1 1 2 1 4 3 1 (Route.bc (Route.ab part494)) (Route.bc (Route.ab part367)))
private theorem part496 : Route 3 3 7 3 5 10 0 :=
  (Route.split 3 3 3 4 1 2 2 3 3 7 0 (Route.bc part490) part495)
private theorem part497 : Route 3 5 7 4 16 4 0 :=
  (Route.bc (Route.split 3 7 2 3 1 3 6 10 0 0 4 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part496))))
private theorem part498 : Route 5 5 7 6 6 14 0 :=
  (Route.bc (Route.split 5 7 2 3 2 4 2 4 0 0 14 (Route.bc (Route.ab part413)) (Route.bc (Route.ab part497))))
private theorem part499 : Route 5 7 9 10 10 0 10 :=
  (Route.split 5 7 4 5 4 6 4 6 0 0 10 (Route.bc (Route.ab part475)) (Route.bc part498))
private theorem part500 : Route 5 7 18 20 19 0 0 :=
  (Route.split 5 7 9 9 10 10 9 10 0 0 0 part487 part499)
private theorem part501 : Route 7 10 18 39 0 0 0 :=
  (Route.bc (Route.split 7 18 5 5 19 20 0 0 0 0 0 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part500))))
theorem route_7_10_18 : Route 7 10 18 39 0 0 0 := part501
private theorem part502 : Route 2 3 7 1 10 4 0 :=
  (Route.split 2 3 3 4 1 0 3 7 2 2 0 (Route.bc part116) part85)
private theorem part503 : Route 3 4 7 2 8 9 0 :=
  (Route.bc (Route.split 3 7 2 2 1 1 4 4 0 0 9 (Route.bc (Route.ab part502)) (Route.bc (Route.ab part502))))
private theorem part504 : Route 3 7 9 6 14 0 5 :=
  (Route.split 3 7 4 5 2 4 8 6 0 0 5 (Route.bc part503) (Route.bc part393))
private theorem part505 : Route 2 3 7 1 11 4 0 :=
  (Route.split 2 3 3 4 0 1 5 6 2 2 0 (Route.bc part124) part465)
private theorem part506 : Route 3 4 7 2 8 10 0 :=
  (Route.bc (Route.split 3 7 2 2 1 1 4 4 0 0 10 (Route.bc (Route.ab part505)) (Route.bc (Route.ab part505))))
private theorem part507 : Route 3 7 9 5 15 0 7 :=
  (Route.split 3 7 4 5 2 3 8 7 0 0 7 (Route.bc part506) (Route.bc part471))
private theorem part508 : Route 6 7 9 11 9 0 12 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 6 5 0 0 5 7 9 (Route.bc (Route.ab part504)) (Route.bc (Route.ab part507)))))
private theorem part509 : Route 7 9 11 20 0 22 0 :=
  (Route.split 7 9 5 6 9 11 0 0 10 12 0 (Route.bc (Route.ab part462)) (Route.bc (Route.ab part508)))
private theorem part510 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part53) part68)
private theorem part511 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part50)))
private theorem part512 : Route 3 3 5 0 2 3 6 :=
  (Route.split 3 3 2 3 0 0 1 1 1 2 6 (Route.bc (Route.ab part50)) part511)
private theorem part513 : Route 3 5 5 0 5 3 9 :=
  (Route.bc (Route.split 3 5 2 3 0 0 3 2 3 6 3 (Route.bc (Route.ab part510)) (Route.bc part512)))
private theorem part514 : Route 2 4 5 2 6 0 2 :=
  (Route.bc (Route.split 2 5 2 2 1 1 3 3 1 1 0 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part408))))
private theorem part515 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part53)))
private theorem part516 : Route 3 4 5 3 5 0 3 :=
  (Route.split 3 4 2 3 0 3 4 1 0 0 3 (Route.bc (Route.ab part515)) (Route.bc part165))
private theorem part517 : Route 4 5 5 5 0 3 5 :=
  (Route.bc (Route.split 4 5 2 3 2 3 0 0 2 3 3 (Route.bc (Route.ab part514)) (Route.bc (Route.ab part516))))
private theorem part518 : Route 5 5 7 5 6 14 0 :=
  (Route.split 5 5 3 4 0 5 3 3 9 5 0 (Route.bc (Route.ab part513)) (Route.bc (Route.ab part517)))
private theorem part519 : Route 3 5 6 4 2 5 2 :=
  (Route.split 3 5 2 4 1 3 1 1 2 3 2 (Route.bc (Route.ab part237)) (Route.bc part192))
private theorem part520 : Route 4 5 6 2 4 12 3 :=
  (Route.split 4 5 3 3 1 1 2 2 6 6 3 (Route.bc (Route.ab part459)) (Route.bc (Route.ab part459)))
private theorem part521 : Route 5 6 7 6 17 5 0 :=
  (Route.split 5 6 3 4 4 2 5 12 2 3 0 (Route.bc (Route.ab part519)) (Route.bc (Route.ab part520)))
private theorem part522 : Route 5 7 11 11 31 0 0 :=
  (Route.split 5 7 5 6 5 6 14 17 0 0 0 (Route.bc (Route.ab part518)) (Route.bc part521))
private theorem part523 : Route 7 10 11 22 0 20 0 :=
  (Route.bc (Route.split 7 11 5 5 11 11 0 0 0 0 20 (Route.bc (Route.ab part522)) (Route.bc (Route.ab part522))))
private theorem part524 : Route 7 11 19 42 0 0 0 :=
  (Route.split 7 11 9 10 20 22 0 0 0 0 0 (Route.bc part509) (Route.bc part523))
theorem route_7_11_19 : Route 7 11 19 42 0 0 0 := part524
private theorem part525 : Route 3 4 5 2 5 1 5 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 3 3 2 1 (Route.bc (Route.ab part448)) (Route.bc (Route.ab part441))))
private theorem part526 : Route 3 5 7 3 9 9 0 :=
  (Route.split 3 5 3 4 1 2 4 5 4 5 0 (Route.bc (Route.ab part125)) (Route.bc part525))
private theorem part527 : Route 3 5 7 3 9 8 0 :=
  (Route.bc (Route.split 3 7 2 3 1 2 4 5 0 0 8 (Route.bc (Route.ab part502)) (Route.bc part484)))
private theorem part528 : Route 5 6 7 6 17 6 0 :=
  (Route.bc (Route.split 5 7 3 3 3 3 9 8 0 0 6 (Route.bc (Route.ab part526)) (Route.bc (Route.ab part527))))
private theorem part529 : Route 6 7 10 12 11 0 11 :=
  (Route.split 6 7 5 5 6 6 5 6 0 0 11 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part528)))
private theorem part530 : Route 3 3 5 1 1 3 5 :=
  (Route.split 3 3 2 3 1 0 0 1 1 2 5 (Route.bc (Route.ab part11)) part511)
private theorem part531 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part515)) (Route.bc part483))
private theorem part532 : Route 3 5 7 2 10 10 0 :=
  (Route.split 3 5 3 4 1 1 3 7 5 5 0 (Route.bc (Route.ab part530)) (Route.bc part531))
private theorem part533 : Route 5 6 7 5 18 7 0 :=
  (Route.bc (Route.split 5 7 3 3 3 2 8 10 0 0 7 (Route.bc (Route.ab part527)) (Route.bc (Route.ab part532))))
private theorem part534 : Route 6 7 10 11 12 0 12 :=
  (Route.split 6 7 5 5 5 6 7 5 0 0 12 (Route.bc (Route.ab part533)) (Route.bc (Route.ab part521)))
private theorem part535 : Route 6 7 20 23 23 0 0 :=
  (Route.split 6 7 10 10 12 11 11 12 0 0 0 part529 part534)
private theorem part536 : Route 7 12 20 46 0 0 0 :=
  (Route.bc (Route.split 7 20 6 6 23 23 0 0 0 0 0 (Route.bc (Route.ab part535)) (Route.bc (Route.ab part535))))
theorem route_7_12_20 : Route 7 12 20 46 0 0 0 := part536
private theorem part537 : Route 3 4 6 2 2 8 2 :=
  (Route.split 3 4 3 3 1 1 1 1 4 4 2 (Route.bc part114) (Route.bc part114))
private theorem part538 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part161) (Route.bc part161))
private theorem part539 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part157)) (Route.bc part538)))
private theorem part540 : Route 3 6 9 3 5 6 7 :=
  (Route.split 3 6 4 5 2 1 2 3 2 4 7 (Route.bc part537) (Route.bc part539))
private theorem part541 : Route 3 9 13 9 12 12 0 :=
  (Route.split 3 9 6 7 3 6 5 7 7 5 0 (Route.bc part540) (Route.bc part153))
private theorem part542 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part75) part76)
private theorem part543 : Route 3 4 6 2 10 2 2 :=
  (Route.bc (Route.split 3 6 2 2 1 1 5 5 1 1 2 (Route.bc (Route.ab part542)) (Route.bc (Route.ab part542))))
private theorem part544 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part82))))
private theorem part545 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part55) (Route.bc part544))
private theorem part546 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part134)))
private theorem part547 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part545)) (Route.bc (Route.ab part546)))))
private theorem part548 : Route 3 4 7 2 14 1 2 :=
  (Route.split 3 4 3 4 1 1 5 9 1 0 2 (Route.bc (Route.ab part483)) part547)
private theorem part549 : Route 3 4 13 4 24 3 0 :=
  (Route.split 3 4 6 7 2 2 10 14 2 1 0 part543 part548)
private theorem part550 : Route 4 6 13 8 6 20 0 :=
  (Route.bc (Route.split 4 13 3 3 4 4 3 3 0 0 20 (Route.bc (Route.ab part549)) (Route.bc (Route.ab part549))))
private theorem part551 : Route 4 9 13 12 9 16 0 :=
  (Route.bc (Route.split 4 13 3 6 4 8 3 6 0 0 16 (Route.bc (Route.ab part549)) (Route.bc part550)))
private theorem part552 : Route 7 9 13 21 0 28 0 :=
  (Route.ab (Route.bc (Route.split 9 13 3 4 9 12 12 16 0 0 0 (Route.bc (Route.ab part541)) (Route.bc (Route.ab part551)))))
private theorem part553 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part161) part223)
private theorem part554 : Route 3 3 13 3 4 18 0 :=
  (Route.split 3 3 6 7 3 0 2 2 6 12 0 part166 part553)
private theorem part555 : Route 3 7 13 7 42 0 0 :=
  (Route.bc (Route.split 3 13 3 4 3 4 18 24 0 0 0 (Route.bc (Route.ab part554)) (Route.bc part549)))
private theorem part556 : Route 6 7 13 14 35 0 0 :=
  (Route.ab (Route.bc (Route.split 7 13 3 3 7 7 0 0 0 0 35 (Route.bc (Route.ab part555)) (Route.bc (Route.ab part555)))))
private theorem part557 : Route 7 12 13 28 0 21 0 :=
  (Route.bc (Route.split 7 13 6 6 14 14 0 0 0 0 21 (Route.bc (Route.ab part556)) (Route.bc (Route.ab part556))))
private theorem part558 : Route 7 13 21 49 0 0 0 :=
  (Route.split 7 13 9 12 21 28 0 0 0 0 0 (Route.bc part552) (Route.bc part557))
theorem route_7_13_21 : Route 7 13 21 49 0 0 0 := part558
private theorem part559 : Route 3 5 8 3 4 10 2 :=
  (Route.split 3 5 4 4 2 1 1 3 5 5 2 (Route.bc part145) (Route.bc part151))
private theorem part560 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 3 1 2 1 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part444))))
private theorem part561 : Route 1 2 2 1 2 0 0 :=
  (Route.split 1 2 1 1 1 0 1 1 0 0 0 (Route.bc (Route.ab part7)) (Route.bc part1))
private theorem part562 : Route 1 2 4 1 4 0 0 :=
  (Route.split 1 2 2 2 0 1 2 2 0 0 0 part18 part561)
private theorem part563 : Route 2 3 4 1 3 4 0 :=
  (Route.bc (Route.split 2 4 1 2 1 0 0 3 0 0 4 (Route.bc (Route.ab part562)) (Route.bc part134)))
private theorem part564 : Route 2 4 5 1 6 0 4 :=
  (Route.split 2 4 2 3 0 1 3 3 0 0 4 (Route.bc part134) (Route.bc part563))
private theorem part565 : Route 4 4 5 2 1 5 7 :=
  (Route.bc (Route.split 4 5 2 2 1 1 1 0 3 4 5 (Route.bc (Route.ab part560)) (Route.bc (Route.ab part564))))
private theorem part566 : Route 4 4 5 2 2 5 6 :=
  (Route.bc (Route.split 4 5 2 2 1 1 1 1 3 3 5 (Route.bc (Route.ab part560)) (Route.bc (Route.ab part560))))
private theorem part567 : Route 4 5 8 4 3 13 3 :=
  (Route.split 4 5 4 4 2 2 1 2 7 6 3 (Route.bc part565) (Route.bc part566))
private theorem part568 : Route 5 7 8 7 23 0 5 :=
  (Route.bc (Route.split 5 8 3 4 3 4 10 13 2 3 0 (Route.bc (Route.ab part559)) (Route.bc (Route.ab part567))))
private theorem part569 : Route 5 7 14 12 41 0 0 :=
  (Route.split 5 7 6 8 5 7 18 23 0 0 0 (Route.bc part533) part568)
private theorem part570 : Route 7 10 14 24 0 29 0 :=
  (Route.bc (Route.split 7 14 5 5 12 12 0 0 0 0 29 (Route.bc (Route.ab part569)) (Route.bc (Route.ab part569))))
private theorem part571 : Route 3 4 7 3 2 9 1 :=
  (Route.split 3 4 3 4 1 2 1 1 4 5 1 (Route.bc part114) (Route.bc part101))
private theorem part572 : Route 3 6 7 4 3 8 2 :=
  (Route.bc (Route.split 3 7 2 4 1 3 1 2 1 1 8 (Route.bc (Route.ab part183)) (Route.bc part571)))
private theorem part573 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part52)) (Route.bc part70))
private theorem part574 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 1 0 0 3 2 1 2 part573 part68)
private theorem part575 : Route 3 4 6 2 6 2 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 3 2 2 2 (Route.bc (Route.ab part574)) (Route.bc (Route.ab part574))))
private theorem part576 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part131))))
private theorem part577 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part457)) (Route.bc (Route.ab part576))))
private theorem part578 : Route 4 4 6 1 2 7 8 :=
  (Route.split 4 4 2 4 1 0 1 1 1 6 8 (Route.bc (Route.ab part137)) part577)
private theorem part579 : Route 4 6 7 3 4 12 5 :=
  (Route.split 4 6 3 4 2 1 2 2 4 8 5 (Route.bc (Route.ab part575)) (Route.bc part578))
private theorem part580 : Route 6 7 7 7 20 0 7 :=
  (Route.bc (Route.split 6 7 3 4 4 3 8 12 2 5 0 (Route.bc (Route.ab part572)) (Route.bc (Route.ab part579))))
private theorem part581 : Route 3 6 7 3 12 8 0 :=
  (Route.bc (Route.split 3 7 2 4 1 2 4 8 0 0 8 (Route.bc (Route.ab part502)) (Route.bc part503)))
private theorem part582 : Route 2 3 7 1 7 7 0 :=
  (Route.split 2 3 3 4 1 0 3 4 3 4 0 (Route.bc part203) part488)
private theorem part583 : Route 2 3 7 1 6 7 0 :=
  (Route.split 2 3 3 4 0 1 3 3 3 4 0 (Route.bc part68) part563)
private theorem part584 : Route 2 6 7 2 13 6 0 :=
  (Route.bc (Route.split 2 7 3 3 1 1 7 6 0 0 6 (Route.bc part582) (Route.bc part583)))
private theorem part585 : Route 4 6 7 4 11 12 0 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 2 2 6 6 0 0 11 (Route.bc (Route.ab part584)) (Route.bc (Route.ab part584)))))
private theorem part586 : Route 6 7 7 7 20 0 8 :=
  (Route.split 6 7 3 4 3 4 8 12 0 0 8 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part585)))
private theorem part587 : Route 7 7 12 14 0 15 13 :=
  (Route.split 7 7 6 6 7 7 0 0 7 8 13 (Route.bc (Route.ab part580)) (Route.bc (Route.ab part586)))
private theorem part588 : Route 3 4 4 1 8 1 3 :=
  (Route.split 3 4 2 2 0 1 4 4 1 0 3 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part563)))
private theorem part589 : Route 4 4 6 2 2 6 7 :=
  (Route.split 4 4 3 3 1 1 1 1 3 3 7 (Route.bc (Route.ab part588)) (Route.bc (Route.ab part588)))
private theorem part590 : Route 4 6 7 4 11 11 0 :=
  (Route.split 4 6 3 4 2 2 5 6 4 7 0 (Route.bc (Route.ab part253)) (Route.bc (Route.ab part589)))
private theorem part591 : Route 6 7 7 7 19 0 8 :=
  (Route.split 6 7 3 4 3 4 8 11 0 0 8 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part590)))
private theorem part592 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part116)) part314)
private theorem part593 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part116)) part592)
private theorem part594 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part279)))))
private theorem part595 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 2 2 0 1 6 3 0 1 2 (Route.bc (Route.ab part594)) (Route.bc (Route.ab part76)))
private theorem part596 : Route 3 4 7 2 15 2 1 :=
  (Route.split 3 4 3 4 1 1 6 9 1 1 1 (Route.bc (Route.ab part280)) part595)
private theorem part597 : Route 3 7 7 4 22 0 3 :=
  (Route.bc (Route.split 3 7 3 4 2 2 7 15 2 1 0 (Route.bc (Route.ab part593)) (Route.bc part596)))
private theorem part598 : Route 6 7 7 8 18 0 6 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 4 4 0 0 3 3 18 (Route.bc (Route.ab part597)) (Route.bc (Route.ab part597)))))
private theorem part599 : Route 7 7 12 15 0 14 11 :=
  (Route.split 7 7 6 6 7 8 0 0 8 6 11 (Route.bc (Route.ab part591)) (Route.bc (Route.ab part598)))
private theorem part600 : Route 7 12 14 29 0 24 0 :=
  (Route.split 7 12 7 7 14 15 0 0 13 11 0 (Route.bc part587) (Route.bc part599))
private theorem part601 : Route 7 14 22 53 0 0 0 :=
  (Route.split 7 14 10 12 24 29 0 0 0 0 0 (Route.bc part570) (Route.bc part600))
theorem route_7_14_22 : Route 7 14 22 53 0 0 0 := part601
private theorem part602 : Route 2 3 4 0 7 1 2 :=
  (Route.split 2 3 2 2 0 0 3 4 1 0 2 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part92)))
private theorem part603 : Route 3 4 5 1 2 4 6 :=
  (Route.split 3 4 2 3 0 1 1 1 2 2 6 (Route.bc (Route.ab part602)) (Route.bc part186))
private theorem part604 : Route 4 5 7 3 9 13 0 :=
  (Route.split 4 5 3 4 1 2 4 5 6 7 0 (Route.bc (Route.ab part603)) (Route.bc (Route.ab part565)))
private theorem part605 : Route 5 7 7 6 21 0 6 :=
  (Route.split 5 7 3 4 3 3 8 13 0 0 6 (Route.bc (Route.ab part527)) (Route.bc (Route.ab part604)))
private theorem part606 : Route 7 7 11 13 0 14 14 :=
  (Route.split 7 7 5 6 6 7 0 0 6 8 14 (Route.bc (Route.ab part605)) (Route.bc (Route.ab part586)))
private theorem part607 : Route 3 4 6 1 3 4 6 :=
  (Route.split 3 4 3 3 0 1 1 2 3 1 6 (Route.bc part223) (Route.bc part280))
private theorem part608 : Route 3 4 11 3 4 7 4 :=
  (Route.split 3 4 5 6 2 1 1 3 3 4 4 part145 part607)
private theorem part609 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part130 part75)
private theorem part610 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part609) (Route.bc part408)))
private theorem part611 : Route 4 4 5 2 1 6 6 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 3 3 3 3 1 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part610)))))
private theorem part612 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part75 part75)
private theorem part613 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part75 part70)
private theorem part614 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 4 2 1 1 (Route.bc (Route.ab part612)) (Route.bc (Route.ab part613))))
private theorem part615 : Route 4 4 6 2 2 7 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 1 1 3 3 7 (Route.bc (Route.ab part614)) (Route.bc (Route.ab part614))))
private theorem part616 : Route 4 4 11 4 3 13 4 :=
  (Route.split 4 4 5 6 2 2 1 2 6 7 4 part611 part615)
private theorem part617 : Route 4 7 11 7 20 0 8 :=
  (Route.bc (Route.split 4 11 3 4 3 4 7 13 4 4 0 (Route.bc (Route.ab part608)) (Route.bc (Route.ab part616))))
private theorem part618 : Route 7 8 11 14 0 13 16 :=
  (Route.bc (Route.split 7 11 4 4 7 7 0 0 8 8 13 (Route.bc (Route.ab part617)) (Route.bc (Route.ab part617))))
private theorem part619 : Route 7 11 15 27 0 30 0 :=
  (Route.split 7 11 7 8 13 14 0 0 14 16 0 (Route.bc part606) (Route.bc part618))
private theorem part620 : Route 6 7 8 8 22 0 7 :=
  (Route.split 6 7 4 4 4 4 11 11 0 0 7 (Route.bc (Route.ab part590)) (Route.bc (Route.ab part590)))
private theorem part621 : Route 6 7 15 15 42 0 0 :=
  (Route.split 6 7 7 8 7 8 20 22 0 0 0 part586 part620)
private theorem part622 : Route 7 12 15 30 0 27 0 :=
  (Route.bc (Route.split 7 15 6 6 15 15 0 0 0 0 27 (Route.bc (Route.ab part621)) (Route.bc (Route.ab part621))))
private theorem part623 : Route 7 15 23 57 0 0 0 :=
  (Route.split 7 15 11 12 27 30 0 0 0 0 0 (Route.bc part619) (Route.bc part622))
theorem route_7_15_23 : Route 7 15 23 57 0 0 0 := part623
private theorem part624 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc part223) (Route.bc part223))
private theorem part625 : Route 3 6 9 3 5 12 3 :=
  (Route.split 3 6 4 5 0 3 2 3 7 5 3 (Route.bc part624) (Route.bc part296))
private theorem part626 : Route 2 4 5 2 9 0 1 :=
  (Route.split 2 4 2 3 1 1 3 6 0 0 1 (Route.bc (Route.ab part39)) (Route.bc part465))
private theorem part627 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part149)))
private theorem part628 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part457)) (Route.bc (Route.ab part627)))
private theorem part629 : Route 4 5 6 3 1 6 8 :=
  (Route.split 4 5 2 4 2 1 0 1 1 5 8 (Route.bc (Route.ab part626)) (Route.bc part628))
private theorem part630 : Route 4 6 9 5 3 14 4 :=
  (Route.split 4 6 4 5 2 3 2 1 6 8 4 (Route.bc part615) (Route.bc part629))
private theorem part631 : Route 6 7 9 8 26 0 7 :=
  (Route.bc (Route.split 6 9 3 4 3 5 12 14 3 4 0 (Route.bc (Route.ab part625)) (Route.bc (Route.ab part630))))
private theorem part632 : Route 6 7 16 15 45 0 0 :=
  (Route.split 6 7 7 9 7 8 19 26 0 0 0 part591 part631)
private theorem part633 : Route 7 12 16 30 0 30 0 :=
  (Route.bc (Route.split 7 16 6 6 15 15 0 0 0 0 30 (Route.bc (Route.ab part632)) (Route.bc (Route.ab part632))))
private theorem part634 : Route 7 16 24 60 0 0 0 :=
  (Route.split 7 16 12 12 30 30 0 0 0 0 0 (Route.bc part633) (Route.bc part633))
theorem route_7_16_24 : Route 7 16 24 60 0 0 0 := part634
private theorem part635 : Route 3 4 7 2 13 6 0 :=
  (Route.bc (Route.split 3 7 2 2 1 1 7 6 0 0 6 (Route.bc (Route.ab part582)) (Route.bc (Route.ab part489))))
private theorem part636 : Route 3 7 8 4 26 0 4 :=
  (Route.split 3 7 4 4 2 2 13 13 0 0 4 (Route.bc part635) (Route.bc part635))
private theorem part637 : Route 2 3 3 0 1 2 4 :=
  (Route.split 2 3 1 2 0 0 0 1 1 1 4 (Route.bc (Route.ab part63)) (Route.bc part64))
private theorem part638 : Route 3 3 4 1 4 6 0 :=
  (Route.split 3 3 2 2 1 0 2 2 2 4 0 (Route.bc (Route.ab part573)) (Route.bc (Route.ab part637)))
private theorem part639 : Route 3 3 7 1 7 11 0 :=
  (Route.split 3 3 3 4 0 1 3 4 5 6 0 (Route.bc (Route.ab part161)) part638)
private theorem part640 : Route 3 5 7 2 17 6 0 :=
  (Route.bc (Route.split 3 7 2 3 1 1 6 11 0 0 6 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part639))))
private theorem part641 : Route 3 7 9 4 30 0 4 :=
  (Route.split 3 7 4 5 2 2 13 17 0 0 4 (Route.bc part635) (Route.bc part640))
private theorem part642 : Route 3 7 17 8 56 0 0 :=
  (Route.split 3 7 8 9 4 4 26 30 0 0 0 part636 part641)
private theorem part643 : Route 6 7 17 16 48 0 0 :=
  (Route.ab (Route.bc (Route.split 7 17 3 3 8 8 0 0 0 0 48 (Route.bc (Route.ab part642)) (Route.bc (Route.ab part642)))))
private theorem part644 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part92)))
private theorem part645 : Route 2 3 8 1 13 1 1 :=
  (Route.split 2 3 4 4 0 1 8 5 0 1 1 part644 part149)
private theorem part646 : Route 3 4 8 2 2 12 2 :=
  (Route.bc (Route.split 3 8 2 2 1 1 1 1 1 1 12 (Route.bc (Route.ab part645)) (Route.bc (Route.ab part645))))
private theorem part647 : Route 3 6 8 3 3 11 3 :=
  (Route.bc (Route.split 3 8 2 4 1 2 1 2 1 2 11 (Route.bc (Route.ab part645)) (Route.bc part646)))
private theorem part648 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part134) part457)
private theorem part649 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 0 1 0 1 5 3 8 (Route.bc (Route.ab part648)) (Route.bc (Route.ab part614))))
private theorem part650 : Route 4 6 8 3 3 14 6 :=
  (Route.split 4 6 4 4 1 2 1 2 8 6 6 (Route.bc part649) (Route.bc part615))
private theorem part651 : Route 6 7 8 6 25 0 9 :=
  (Route.bc (Route.split 6 8 3 4 3 3 11 14 3 6 0 (Route.bc (Route.ab part647)) (Route.bc (Route.ab part650))))
private theorem part652 : Route 6 6 7 6 9 16 0 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 3 3 8 8 0 0 9 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part581)))))
private theorem part653 : Route 6 7 9 9 24 0 6 :=
  (Route.split 6 7 3 6 3 6 8 16 0 0 6 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part652)))
private theorem part654 : Route 6 7 17 15 49 0 0 :=
  (Route.split 6 7 8 9 6 9 25 24 0 0 0 part651 part653)
private theorem part655 : Route 7 12 17 31 0 33 0 :=
  (Route.bc (Route.split 7 17 6 6 16 15 0 0 0 0 33 (Route.bc (Route.ab part643)) (Route.bc (Route.ab part654))))
private theorem part656 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part38) (Route.ab (Route.bc part38)))
private theorem part657 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part656) (Route.bc (Route.ab part134)))
private theorem part658 : Route 2 4 8 1 16 1 2 :=
  (Route.split 2 4 4 4 0 1 8 8 1 0 2 part657 part135)
private theorem part659 : Route 2 7 8 2 29 0 3 :=
  (Route.bc (Route.split 2 8 3 4 1 1 13 16 1 2 0 (Route.bc part645) (Route.bc part658)))
private theorem part660 : Route 2 6 7 2 20 3 0 :=
  (Route.bc (Route.split 2 7 3 3 1 1 10 10 0 0 3 (Route.bc part502) (Route.bc part502)))
private theorem part661 : Route 2 7 9 3 30 0 2 :=
  (Route.split 2 7 3 6 1 2 10 20 0 0 2 (Route.bc part502) (Route.bc part660))
private theorem part662 : Route 2 7 17 5 59 0 0 :=
  (Route.split 2 7 8 9 2 3 29 30 0 0 0 part659 part661)
private theorem part663 : Route 4 7 17 10 54 0 0 :=
  (Route.ab (Route.bc (Route.split 7 17 2 2 5 5 0 0 0 0 54 (Route.bc (Route.ab part662)) (Route.bc (Route.ab part662)))))
private theorem part664 : Route 7 7 17 18 0 46 0 :=
  (Route.bc (Route.split 7 17 3 4 8 10 0 0 0 0 46 (Route.bc (Route.ab part642)) (Route.bc (Route.ab part663))))
private theorem part665 : Route 7 13 17 33 0 31 0 :=
  (Route.bc (Route.split 7 17 6 7 15 18 0 0 0 0 31 (Route.bc (Route.ab part654)) (Route.bc part664)))
private theorem part666 : Route 7 17 25 64 0 0 0 :=
  (Route.split 7 17 12 13 31 33 0 0 0 0 0 (Route.bc part655) (Route.bc part665))
theorem route_7_17_25 : Route 7 17 25 64 0 0 0 := part666
private theorem part667 : Route 3 4 7 2 12 6 0 :=
  (Route.bc (Route.split 3 7 2 2 1 1 6 6 0 0 6 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part489))))
private theorem part668 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part669 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part2 part668)
private theorem part670 : Route 1 2 7 0 8 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part669)) (Route.bc (Route.ab part669))))
private theorem part671 : Route 1 3 7 0 12 3 0 :=
  (Route.split 1 3 3 4 0 0 6 6 1 2 0 (Route.bc part4) part482)
private theorem part672 : Route 1 5 7 0 20 3 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 8 12 0 0 3 (Route.bc part670) (Route.bc part671)))
private theorem part673 : Route 2 2 7 0 5 9 0 :=
  (Route.split 2 2 3 4 0 0 2 3 4 5 0 part92 part134)
private theorem part674 : Route 2 5 7 1 19 4 0 :=
  (Route.bc (Route.split 2 7 2 3 0 1 9 10 0 0 4 (Route.bc (Route.ab part673)) (Route.bc part502)))
private theorem part675 : Route 3 5 7 1 19 7 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 3 4 0 0 19 (Route.bc (Route.ab part672)) (Route.bc (Route.ab part674)))))
private theorem part676 : Route 3 7 9 3 31 0 5 :=
  (Route.split 3 7 4 5 2 1 12 19 0 0 5 (Route.bc part667) (Route.bc part675))
private theorem part677 : Route 6 7 9 6 28 0 10 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 3 3 0 0 5 5 28 (Route.bc (Route.ab part676)) (Route.bc (Route.ab part676)))))
private theorem part678 : Route 7 9 12 14 0 17 20 :=
  (Route.split 7 9 6 6 6 8 0 0 10 7 20 (Route.bc (Route.ab part677)) (Route.bc (Route.ab part631)))
private theorem part679 : Route 3 7 9 4 29 0 4 :=
  (Route.split 3 7 4 5 2 2 12 17 0 0 4 (Route.bc part667) (Route.bc part640))
private theorem part680 : Route 6 7 9 8 25 0 8 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 4 4 0 0 4 4 25 (Route.bc (Route.ab part679)) (Route.bc (Route.ab part679)))))
private theorem part681 : Route 7 9 12 17 0 14 16 :=
  (Route.split 7 9 6 6 8 9 0 0 8 6 16 (Route.bc (Route.ab part680)) (Route.bc (Route.ab part653)))
private theorem part682 : Route 7 12 18 31 0 36 0 :=
  (Route.split 7 12 9 9 14 17 0 0 20 16 0 (Route.bc part678) (Route.bc part681))
private theorem part683 : Route 3 4 7 2 2 5 5 :=
  (Route.split 3 4 3 4 1 1 1 1 2 3 5 (Route.bc part186) part231)
private theorem part684 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part75 part131)
private theorem part685 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part70 part131)
private theorem part686 : Route 2 4 7 1 10 1 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 5 5 2 1 1 (Route.bc (Route.ab part684)) (Route.bc (Route.ab part685))))
private theorem part687 : Route 4 4 7 2 2 9 6 :=
  (Route.bc (Route.split 4 7 2 2 1 1 1 1 3 3 9 (Route.bc (Route.ab part686)) (Route.bc (Route.ab part686))))
private theorem part688 : Route 4 7 7 4 14 0 11 :=
  (Route.bc (Route.split 4 7 3 4 2 2 5 9 5 6 0 (Route.bc (Route.ab part683)) (Route.bc (Route.ab part687))))
private theorem part689 : Route 4 5 7 2 18 8 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 4 4 0 0 18 (Route.bc (Route.ab part674)) (Route.bc (Route.ab part674)))))
private theorem part690 : Route 5 7 7 3 15 0 17 :=
  (Route.split 5 7 3 4 1 2 7 8 0 0 17 (Route.bc (Route.ab part675)) (Route.bc (Route.ab part689)))
private theorem part691 : Route 7 7 9 7 0 28 11 :=
  (Route.split 7 7 4 5 4 3 0 0 11 17 11 (Route.bc (Route.ab part688)) (Route.bc (Route.ab part690)))
private theorem part692 : Route 3 4 9 3 3 12 1 :=
  (Route.split 3 4 4 5 1 2 1 2 6 6 1 (Route.bc part231) part104)
private theorem part693 : Route 3 7 9 6 5 9 1 :=
  (Route.bc (Route.split 3 9 3 4 3 3 2 3 0 1 9 (Route.bc part331) (Route.bc part692)))
private theorem part694 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part75 part129)
private theorem part695 : Route 2 4 7 1 4 4 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 2 2 1 2 4 (Route.bc part694) (Route.bc part684)))
private theorem part696 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 3 4 1 0 0 3 2 2 2 part573 part54)
private theorem part697 : Route 2 5 7 1 5 4 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 2 3 2 2 4 (Route.bc part684) (Route.bc part696)))
private theorem part698 : Route 2 7 9 2 9 7 3 :=
  (Route.split 2 7 4 5 1 1 4 5 3 4 3 (Route.bc part695) (Route.bc part697))
private theorem part699 : Route 2 4 7 2 2 4 2 :=
  (Route.bc (Route.split 2 7 2 2 1 1 1 1 1 1 4 (Route.bc part685) (Route.bc part685)))
private theorem part700 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part75) part313)
private theorem part701 : Route 2 5 7 1 6 5 3 :=
  (Route.split 2 5 3 4 0 1 4 2 2 3 3 (Route.bc part700) (Route.bc part610))
private theorem part702 : Route 2 7 9 3 8 5 3 :=
  (Route.split 2 7 4 5 2 1 2 6 2 3 3 (Route.bc part699) (Route.bc part701))
private theorem part703 : Route 4 7 9 5 6 12 6 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 2 3 7 5 3 3 6 (Route.bc (Route.ab part698)) (Route.bc (Route.ab part702)))))
private theorem part704 : Route 7 7 9 11 0 21 7 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 6 5 9 12 1 6 0 (Route.bc (Route.ab part693)) (Route.bc (Route.ab part703)))))
private theorem part705 : Route 7 7 18 18 0 49 0 :=
  (Route.split 7 7 9 9 7 11 0 0 28 21 0 part691 part704)
private theorem part706 : Route 7 14 18 36 0 31 0 :=
  (Route.bc (Route.split 7 18 7 7 18 18 0 0 0 0 31 (Route.bc part705) (Route.bc part705)))
private theorem part707 : Route 7 18 26 67 0 0 0 :=
  (Route.split 7 18 12 14 31 36 0 0 0 0 0 (Route.bc part682) (Route.bc part706))
theorem route_7_18_26 : Route 7 18 26 67 0 0 0 := part707
private theorem part708 : Route 2 2 2 1 0 1 2 :=
  (Route.bc (Route.split 2 2 1 1 1 0 0 0 1 1 1 (Route.bc (Route.ab part364)) (Route.bc (Route.ab part18))))
private theorem part709 : Route 2 2 4 1 2 4 0 :=
  (Route.split 2 2 2 2 1 0 1 1 2 2 0 (Route.bc (Route.ab part708)) (Route.bc part38))
private theorem part710 : Route 2 4 4 1 5 0 4 :=
  (Route.split 2 4 2 2 0 1 3 2 0 0 4 (Route.bc part134) (Route.bc part709))
private theorem part711 : Route 4 4 4 1 1 5 8 :=
  (Route.bc (Route.split 4 4 2 2 1 0 0 1 4 4 5 (Route.bc (Route.ab part710)) (Route.bc (Route.ab part576))))
private theorem part712 : Route 4 4 7 2 9 13 0 :=
  (Route.split 4 4 3 4 1 1 4 5 5 8 0 (Route.bc (Route.ab part306)) (Route.bc (Route.ab part711)))
private theorem part713 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part92)) part313)
private theorem part714 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part32) part116)
private theorem part715 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part713)) (Route.bc (Route.ab part714))))
private theorem part716 : Route 2 2 3 1 0 3 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 2 1 (Route.bc (Route.ab part18)) (Route.bc part708))
private theorem part717 : Route 2 3 4 1 1 2 3 :=
  (Route.split 2 3 2 2 0 1 1 0 1 1 3 (Route.bc part64) (Route.bc part716))
private theorem part718 : Route 2 4 5 1 2 5 2 :=
  (Route.split 2 4 2 3 0 1 1 1 2 3 2 (Route.bc part131) (Route.bc part717))
private theorem part719 : Route 4 4 5 2 1 10 4 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 5 5 2 2 1 (Route.bc (Route.ab part718)) (Route.bc (Route.ab part718)))))
private theorem part720 : Route 4 5 7 3 16 8 0 :=
  (Route.split 4 5 3 4 1 2 6 10 4 4 0 (Route.bc (Route.ab part715)) (Route.bc (Route.ab part719)))
private theorem part721 : Route 4 7 9 5 29 0 6 :=
  (Route.split 4 7 4 5 2 3 13 16 0 0 6 (Route.bc (Route.ab part712)) (Route.bc part720))
private theorem part722 : Route 7 7 9 8 0 26 11 :=
  (Route.bc (Route.split 7 9 3 4 3 5 0 0 5 6 26 (Route.bc (Route.ab part676)) (Route.bc (Route.ab part721))))
private theorem part723 : Route 7 9 13 16 0 18 18 :=
  (Route.split 7 9 6 7 8 8 0 0 7 11 18 (Route.bc (Route.ab part631)) (Route.bc part722))
private theorem part724 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part68)) (Route.bc part161))
private theorem part725 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part103)) (Route.bc part724))
private theorem part726 : Route 4 5 5 3 1 5 7 :=
  (Route.bc (Route.split 4 5 2 3 2 1 0 1 2 5 5 (Route.bc (Route.ab part514)) (Route.bc (Route.ab part531))))
private theorem part727 : Route 5 5 7 4 9 14 0 :=
  (Route.split 5 5 3 4 1 3 4 5 7 7 0 (Route.bc (Route.ab part725)) (Route.bc (Route.ab part726)))
private theorem part728 : Route 3 5 5 2 1 3 7 :=
  (Route.bc (Route.split 3 5 2 3 0 2 0 1 4 3 3 (Route.bc (Route.ab part143)) (Route.bc part122)))
private theorem part729 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part609)) (Route.bc (Route.ab part609))))
private theorem part730 : Route 4 5 5 1 2 7 9 :=
  (Route.bc (Route.split 4 5 2 3 0 1 1 1 4 5 7 (Route.bc (Route.ab part729)) (Route.bc (Route.ab part531))))
private theorem part731 : Route 5 5 7 3 10 16 0 :=
  (Route.split 5 5 3 4 2 1 3 7 7 9 0 (Route.bc (Route.ab part728)) (Route.bc (Route.ab part730)))
private theorem part732 : Route 5 7 10 7 30 0 6 :=
  (Route.split 5 7 5 5 4 3 14 16 0 0 6 (Route.bc (Route.ab part727)) (Route.bc (Route.ab part731)))
private theorem part733 : Route 3 3 7 2 6 8 0 :=
  (Route.split 3 3 3 4 1 1 3 3 3 5 0 (Route.bc (Route.ab part338)) part483)
private theorem part734 : Route 3 5 7 3 14 5 0 :=
  (Route.bc (Route.split 3 7 2 3 1 2 6 8 0 0 5 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part733))))
private theorem part735 : Route 3 7 10 4 33 0 4 :=
  (Route.split 3 7 5 5 1 3 19 14 0 0 4 (Route.bc part675) (Route.bc part734))
private theorem part736 : Route 7 8 10 11 0 26 10 :=
  (Route.bc (Route.split 7 10 3 5 4 7 0 0 4 6 26 (Route.bc (Route.ab part735)) (Route.bc (Route.ab part732))))
private theorem part737 : Route 7 10 13 18 0 16 19 :=
  (Route.split 7 10 5 8 7 11 0 0 6 10 19 (Route.bc (Route.ab part732)) (Route.bc part736))
private theorem part738 : Route 7 13 19 34 0 37 0 :=
  (Route.split 7 13 9 10 16 18 0 0 18 19 0 (Route.bc part723) (Route.bc part737))
private theorem part739 : Route 3 4 5 2 9 1 2 :=
  (Route.split 3 4 2 3 1 1 4 5 0 1 2 (Route.bc (Route.ab part563)) (Route.bc (Route.ab part483)))
private theorem part740 : Route 4 5 7 3 2 7 8 :=
  (Route.split 4 5 3 4 2 1 1 1 2 5 8 (Route.bc (Route.ab part739)) (Route.bc part628))
private theorem part741 : Route 5 7 7 5 13 0 14 :=
  (Route.bc (Route.split 5 7 3 4 2 3 6 7 6 8 0 (Route.bc (Route.ab part356)) (Route.bc (Route.ab part740))))
private theorem part742 : Route 7 7 9 9 0 25 9 :=
  (Route.split 7 7 4 5 4 5 0 0 11 14 9 (Route.bc (Route.ab part688)) (Route.bc (Route.ab part741)))
private theorem part743 : Route 7 7 9 9 0 25 10 :=
  (Route.bc (Route.split 7 9 3 4 4 5 0 0 4 6 25 (Route.bc (Route.ab part641)) (Route.bc (Route.ab part721))))
private theorem part744 : Route 7 9 14 18 0 19 16 :=
  (Route.split 7 9 7 7 9 9 0 0 9 10 16 (Route.bc part742) (Route.bc part743))
private theorem part745 : Route 6 7 10 8 29 0 8 :=
  (Route.ab (Route.bc (Route.split 7 10 3 3 4 4 0 0 4 4 29 (Route.bc (Route.ab part735)) (Route.bc (Route.ab part735)))))
private theorem part746 : Route 7 10 14 19 0 18 18 :=
  (Route.split 7 10 6 8 8 11 0 0 8 10 18 (Route.bc (Route.ab part745)) (Route.bc part736))
private theorem part747 : Route 7 14 19 37 0 34 0 :=
  (Route.split 7 14 9 10 18 19 0 0 16 18 0 (Route.bc part744) (Route.bc part746))
private theorem part748 : Route 7 19 27 71 0 0 0 :=
  (Route.split 7 19 13 14 34 37 0 0 0 0 0 (Route.bc part738) (Route.bc part747))
theorem route_7_19_27 : Route 7 19 27 71 0 0 0 := part748
private theorem part749 : Route 4 4 8 4 4 4 5 :=
  (Route.split 4 4 4 4 2 2 2 2 2 2 5 part371 part371)
private theorem part750 : Route 2 2 9 1 4 4 1 :=
  (Route.split 2 2 4 5 0 1 2 2 2 2 1 part463 part445)
private theorem part751 : Route 2 4 9 2 8 3 2 :=
  (Route.bc (Route.split 2 9 2 2 1 1 4 4 1 1 3 (Route.bc part750) (Route.bc part750)))
private theorem part752 : Route 2 2 4 1 0 4 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 2 1 part130 (Route.bc part708))
private theorem part753 : Route 2 4 4 1 3 1 4 :=
  (Route.split 2 4 2 2 0 1 3 0 0 1 4 (Route.bc part134) (Route.bc part752))
private theorem part754 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part363)))
private theorem part755 : Route 2 2 2 0 1 1 3 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 3 (Route.bc (Route.ab part754)) (Route.bc (Route.ab (Route.bc part754))))
private theorem part756 : Route 2 2 5 1 2 2 2 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 2 part755 part366)
private theorem part757 : Route 2 4 5 2 4 1 3 :=
  (Route.bc (Route.split 2 5 2 2 1 1 2 2 2 1 1 (Route.bc part756) (Route.bc part445)))
private theorem part758 : Route 2 4 9 3 7 2 2 :=
  (Route.split 2 4 4 5 1 2 3 4 1 1 2 part753 part757)
private theorem part759 : Route 4 4 9 5 5 5 4 :=
  (Route.bc (Route.split 4 9 2 2 2 3 3 2 2 2 5 (Route.bc (Route.ab part751)) (Route.bc (Route.ab part758))))
private theorem part760 : Route 4 4 17 9 9 9 0 :=
  (Route.split 4 4 8 9 4 5 4 5 4 5 0 part749 part759)
private theorem part761 : Route 4 8 17 18 18 0 0 :=
  (Route.bc (Route.split 4 17 4 4 9 9 9 9 0 0 0 (Route.bc part760) (Route.bc part760)))
private theorem part762 : Route 8 8 17 36 0 0 0 :=
  (Route.bc (Route.split 8 17 4 4 18 18 0 0 0 0 0 (Route.bc (Route.ab part761)) (Route.bc (Route.ab part761))))
theorem route_8_8_17 : Route 8 8 17 36 0 0 0 := part762
private theorem part763 : Route 2 4 4 0 4 2 4 :=
  (Route.split 2 4 2 2 0 0 2 2 1 1 4 (Route.bc part84) (Route.bc part84))
private theorem part764 : Route 4 4 5 2 3 9 2 :=
  (Route.split 4 4 2 3 0 2 2 1 4 5 2 (Route.bc (Route.ab part763)) (Route.bc (Route.ab part88)))
private theorem part765 : Route 4 4 9 4 5 16 0 :=
  (Route.split 4 4 4 5 2 2 2 3 7 9 0 (Route.bc part371) part764)
private theorem part766 : Route 4 5 9 6 5 14 0 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 3 3 7 7 0 0 5 (Route.bc (Route.ab part450)) (Route.bc (Route.ab part450)))))
private theorem part767 : Route 4 9 9 10 10 0 10 :=
  (Route.split 4 9 4 5 4 6 5 5 0 0 10 (Route.bc part765) (Route.bc part766))
private theorem part768 : Route 4 9 18 20 20 0 0 :=
  (Route.split 4 9 9 9 10 10 10 10 0 0 0 part767 part767)
private theorem part769 : Route 8 9 18 40 0 0 0 :=
  (Route.ab (Route.bc (Route.split 9 18 4 4 20 20 0 0 0 0 0 (Route.bc (Route.ab part768)) (Route.bc (Route.ab part768)))))
theorem route_8_9_18 : Route 8 9 18 40 0 0 0 := part769
private theorem part770 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part444) (Route.bc part425)))
private theorem part771 : Route 4 5 5 3 3 3 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 2 2 1 4 4 3 (Route.bc (Route.ab part770)) (Route.bc (Route.ab part449)))))
private theorem part772 : Route 2 3 5 1 3 1 3 :=
  (Route.split 2 3 2 3 1 0 1 2 0 1 3 (Route.bc part65) part423)
private theorem part773 : Route 2 5 5 1 6 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 1 3 3 2 3 1 (Route.bc (Route.ab part444)) (Route.bc part772)))
private theorem part774 : Route 2 5 5 2 5 1 3 :=
  (Route.bc (Route.split 2 5 2 3 1 1 2 3 1 2 1 (Route.bc part445) (Route.bc part425)))
private theorem part775 : Route 4 5 5 3 4 2 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 2 1 1 5 3 4 (Route.bc (Route.ab part773)) (Route.bc (Route.ab part774)))))
private theorem part776 : Route 4 5 10 6 7 5 5 :=
  (Route.split 4 5 5 5 3 3 3 4 3 2 5 part771 part775)
private theorem part777 : Route 4 5 19 11 11 11 0 :=
  (Route.split 4 5 9 10 5 6 4 7 6 5 0 part461 part776)
private theorem part778 : Route 4 10 19 22 22 0 0 :=
  (Route.bc (Route.split 4 19 5 5 11 11 11 11 0 0 0 (Route.bc part777) (Route.bc part777)))
private theorem part779 : Route 8 10 19 44 0 0 0 :=
  (Route.ab (Route.bc (Route.split 10 19 4 4 22 22 0 0 0 0 0 (Route.bc (Route.ab part778)) (Route.bc (Route.ab part778)))))
theorem route_8_10_19 : Route 8 10 19 44 0 0 0 := part779
private theorem part780 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part781 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part780)
private theorem part782 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part781) (Route.bc (Route.ab part16))))
private theorem part783 : Route 2 3 4 0 3 5 1 :=
  (Route.split 2 3 1 3 0 0 0 3 2 3 1 (Route.bc (Route.ab part782)) (Route.bc part68))
private theorem part784 : Route 2 4 5 0 6 1 5 :=
  (Route.split 2 4 2 3 0 0 3 3 0 1 5 (Route.bc part134) (Route.bc part783))
private theorem part785 : Route 3 4 5 2 4 2 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 2 2 2 2 (Route.bc (Route.ab part425)) (Route.bc (Route.ab part425))))
private theorem part786 : Route 4 5 5 2 3 4 9 :=
  (Route.bc (Route.split 4 5 2 3 0 2 1 2 5 4 4 (Route.bc (Route.ab part784)) (Route.bc (Route.ab part785))))
private theorem part787 : Route 3 4 5 2 4 1 5 :=
  (Route.split 3 4 2 3 1 1 2 2 0 1 5 (Route.bc (Route.ab part465)) (Route.bc part280))
private theorem part788 : Route 4 5 6 4 3 9 2 :=
  (Route.split 4 5 3 3 2 2 2 1 4 5 2 (Route.bc (Route.ab part785)) (Route.bc (Route.ab part787)))
private theorem part789 : Route 4 5 11 6 6 18 0 :=
  (Route.split 4 5 5 6 2 4 3 3 9 9 0 (Route.bc part786) part788)
private theorem part790 : Route 4 10 11 12 12 12 0 :=
  (Route.bc (Route.split 4 11 5 5 6 6 6 6 0 0 12 (Route.bc part789) (Route.bc part789)))
private theorem part791 : Route 4 11 20 24 24 0 0 :=
  (Route.split 4 11 10 10 12 12 12 12 0 0 0 (Route.bc part790) (Route.bc part790))
private theorem part792 : Route 8 11 20 48 0 0 0 :=
  (Route.ab (Route.bc (Route.split 11 20 4 4 24 24 0 0 0 0 0 (Route.bc (Route.ab part791)) (Route.bc (Route.ab part791)))))
theorem route_8_11_20 : Route 8 11 20 48 0 0 0 := part792
private theorem part793 : Route 1 3 4 0 4 3 0 :=
  (Route.split 1 3 2 2 0 0 1 3 2 1 0 (Route.bc part782) (Route.bc part52))
private theorem part794 : Route 3 3 4 0 4 7 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 0 3 4 0 1 4 (Route.bc (Route.ab part793)) (Route.bc (Route.ab part488)))))
private theorem part795 : Route 3 4 5 0 6 2 7 :=
  (Route.split 3 4 2 3 0 0 2 4 1 1 7 (Route.bc (Route.ab part85)) (Route.bc part794))
private theorem part796 : Route 4 5 6 2 4 11 4 :=
  (Route.split 4 5 3 3 0 2 2 2 7 4 4 (Route.bc (Route.ab part795)) (Route.bc (Route.ab part785)))
private theorem part797 : Route 4 6 10 6 7 6 7 :=
  (Route.split 4 6 5 5 2 4 4 3 4 2 7 (Route.bc part796) (Route.bc part788))
private theorem part798 : Route 2 2 6 1 2 3 1 :=
  (Route.split 2 2 3 3 1 0 1 1 1 2 1 part22 part75)
private theorem part799 : Route 2 4 6 2 6 1 2 :=
  (Route.bc (Route.split 2 6 2 2 1 1 3 3 1 1 1 (Route.bc (Route.ab part798)) (Route.bc (Route.ab part798))))
private theorem part800 : Route 4 6 6 3 3 5 10 :=
  (Route.bc (Route.split 4 6 2 4 2 1 1 2 2 8 5 (Route.bc (Route.ab part799)) (Route.bc part578)))
private theorem part801 : Route 4 6 11 7 6 7 6 :=
  (Route.split 4 6 5 6 4 3 3 3 2 5 6 (Route.bc part788) part800)
private theorem part802 : Route 4 6 21 13 13 13 0 :=
  (Route.split 4 6 10 11 6 7 7 6 6 7 0 part797 part801)
private theorem part803 : Route 4 12 21 26 26 0 0 :=
  (Route.bc (Route.split 4 21 6 6 13 13 13 13 0 0 0 (Route.bc part802) (Route.bc part802)))
private theorem part804 : Route 8 12 21 52 0 0 0 :=
  (Route.ab (Route.bc (Route.split 12 21 4 4 26 26 0 0 0 0 0 (Route.bc (Route.ab part803)) (Route.bc (Route.ab part803)))))
theorem route_8_12_21 : Route 8 12 21 52 0 0 0 := part804
private theorem part805 : Route 4 4 5 2 2 4 7 :=
  (Route.split 4 4 2 3 1 1 1 1 1 3 7 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part588)))
private theorem part806 : Route 4 5 7 4 4 11 2 :=
  (Route.split 4 5 3 4 2 2 2 2 4 7 2 (Route.bc (Route.ab part785)) (Route.bc part805))
private theorem part807 : Route 4 7 11 7 8 7 8 :=
  (Route.split 4 7 5 6 4 3 4 4 2 5 8 (Route.bc part806) (Route.bc part579))
private theorem part808 : Route 4 11 13 14 14 14 0 :=
  (Route.split 4 11 6 7 7 7 6 8 6 8 0 (Route.bc part801) (Route.bc part807))
private theorem part809 : Route 8 11 13 28 0 28 0 :=
  (Route.ab (Route.bc (Route.split 11 13 4 4 14 14 14 14 0 0 0 (Route.bc (Route.ab part808)) (Route.bc (Route.ab part808)))))
private theorem part810 : Route 8 13 22 56 0 0 0 :=
  (Route.split 8 13 11 11 28 28 0 0 0 0 0 (Route.bc part809) (Route.bc part809))
theorem route_8_13_22 : Route 8 13 22 56 0 0 0 := part810
private theorem part811 : Route 4 4 6 3 1 5 6 :=
  (Route.split 4 4 2 4 1 2 0 1 2 3 6 (Route.bc (Route.ab part135)) part138)
private theorem part812 : Route 4 6 7 5 3 10 3 :=
  (Route.split 4 6 3 4 2 3 2 1 4 6 3 (Route.bc (Route.ab part575)) (Route.bc part811))
private theorem part813 : Route 4 7 12 8 7 8 7 :=
  (Route.split 4 7 6 6 5 3 3 4 3 5 7 (Route.bc part812) (Route.bc part579))
private theorem part814 : Route 4 7 23 15 15 15 0 :=
  (Route.split 4 7 11 12 7 8 8 7 7 8 0 part807 part813)
private theorem part815 : Route 4 14 23 30 30 0 0 :=
  (Route.bc (Route.split 4 23 7 7 15 15 15 15 0 0 0 (Route.bc part814) (Route.bc part814)))
private theorem part816 : Route 8 14 23 60 0 0 0 :=
  (Route.ab (Route.bc (Route.split 14 23 4 4 30 30 0 0 0 0 0 (Route.bc (Route.ab part815)) (Route.bc (Route.ab part815)))))
theorem route_8_14_23 : Route 8 14 23 60 0 0 0 := part816
private theorem part817 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part75) (Route.bc part75))
private theorem part818 : Route 2 3 8 1 4 7 1 :=
  (Route.split 2 3 4 4 1 0 2 2 3 4 1 part76 part817)
private theorem part819 : Route 3 4 8 2 14 3 2 :=
  (Route.bc (Route.split 3 8 2 2 1 1 7 7 1 1 3 (Route.bc (Route.ab part818)) (Route.bc (Route.ab part818))))
private theorem part820 : Route 3 4 15 4 28 4 0 :=
  (Route.split 3 4 7 8 2 2 14 14 1 3 0 part548 part819)
private theorem part821 : Route 4 6 15 8 8 24 0 :=
  (Route.bc (Route.split 4 15 3 3 4 4 4 4 0 0 24 (Route.bc (Route.ab part820)) (Route.bc (Route.ab part820))))
private theorem part822 : Route 4 12 15 16 16 16 0 :=
  (Route.bc (Route.split 4 15 6 6 8 8 8 8 0 0 16 (Route.bc part821) (Route.bc part821)))
private theorem part823 : Route 4 15 24 32 32 0 0 :=
  (Route.split 4 15 12 12 16 16 16 16 0 0 0 (Route.bc part822) (Route.bc part822))
private theorem part824 : Route 8 15 24 64 0 0 0 :=
  (Route.ab (Route.bc (Route.split 15 24 4 4 32 32 0 0 0 0 0 (Route.bc (Route.ab part823)) (Route.bc (Route.ab part823)))))
theorem route_8_15_24 : Route 8 15 24 64 0 0 0 := part824
private theorem part825 : Route 4 4 12 4 4 12 5 :=
  (Route.split 4 4 6 6 2 2 2 2 6 6 5 part589 part589)
private theorem part826 : Route 1 2 3 0 2 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 1 1 0 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16))))
private theorem part827 : Route 1 2 2 1 2 0 1 :=
  (Route.bc (Route.split 1 2 1 1 0 1 1 1 1 0 0 (Route.bc part431) (Route.bc (Route.ab part7))))
private theorem part828 : Route 1 2 4 1 3 0 1 :=
  (Route.split 1 2 2 2 0 1 1 2 0 0 1 part430 part827)
private theorem part829 : Route 1 2 7 1 5 0 1 :=
  (Route.split 1 2 3 4 0 1 2 3 0 0 1 part826 part828)
private theorem part830 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part18 part18)
private theorem part831 : Route 1 2 7 0 6 1 1 :=
  (Route.split 1 2 3 4 0 0 2 4 1 0 1 part17 part830)
private theorem part832 : Route 2 2 7 1 1 5 2 :=
  (Route.bc (Route.split 2 7 1 1 1 0 0 1 1 1 5 (Route.bc (Route.ab part829)) (Route.bc (Route.ab part831))))
private theorem part833 : Route 2 2 4 1 1 3 1 :=
  (Route.split 2 2 2 2 1 0 0 1 2 1 1 (Route.bc part708) part38)
private theorem part834 : Route 2 2 7 1 2 5 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 3 1 part75 part833)
private theorem part835 : Route 2 4 7 2 3 4 3 :=
  (Route.bc (Route.split 2 7 2 2 1 1 1 2 2 1 4 (Route.bc part832) (Route.bc part834)))
private theorem part836 : Route 4 4 7 3 2 8 6 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 2 1 4 4 3 3 2 (Route.bc (Route.ab part835)) (Route.bc (Route.ab part695)))))
private theorem part837 : Route 4 4 13 5 4 14 4 :=
  (Route.split 4 4 6 7 2 3 2 2 6 8 4 part589 part836)
private theorem part838 : Route 4 4 25 9 8 26 0 :=
  (Route.split 4 4 12 13 4 5 4 4 12 14 0 part825 part837)
private theorem part839 : Route 2 2 12 1 3 8 1 :=
  (Route.split 2 2 6 6 0 1 2 1 4 4 1 part612 part613)
private theorem part840 : Route 2 2 13 1 4 8 1 :=
  (Route.split 2 2 6 7 0 1 2 2 4 4 1 part612 part694)
private theorem part841 : Route 2 2 25 2 7 16 0 :=
  (Route.split 2 2 12 13 1 1 3 4 8 8 0 part839 part840)
private theorem part842 : Route 2 4 25 4 14 14 0 :=
  (Route.bc (Route.split 2 25 2 2 2 2 7 7 0 0 14 (Route.bc part841) (Route.bc part841)))
private theorem part843 : Route 2 2 3 1 0 2 2 :=
  (Route.bc (Route.split 2 3 1 1 1 0 0 0 1 1 2 (Route.bc (Route.ab part433)) (Route.bc (Route.ab part52))))
private theorem part844 : Route 2 3 4 1 0 4 2 :=
  (Route.split 2 3 2 2 1 0 0 0 2 2 2 (Route.bc part843) (Route.bc part53))
private theorem part845 : Route 2 4 6 1 3 3 4 :=
  (Route.split 2 4 3 3 0 1 3 0 1 2 4 (Route.bc part783) (Route.bc part844))
private theorem part846 : Route 2 4 12 2 6 6 3 :=
  (Route.split 2 4 6 6 1 1 3 3 3 3 3 part845 part845)
private theorem part847 : Route 2 2 3 0 1 2 3 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 1 2 1 2 (Route.bc (Route.ab part826)) (Route.bc (Route.ab part17))))
private theorem part848 : Route 1 2 4 1 2 0 1 :=
  (Route.split 1 2 2 2 1 0 1 1 0 0 1 part364 part430)
private theorem part849 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part15))
private theorem part850 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part849 part18)
private theorem part851 : Route 2 2 4 1 1 2 2 :=
  (Route.bc (Route.split 2 4 1 1 1 0 0 1 1 1 2 (Route.bc (Route.ab part848)) (Route.bc (Route.ab part850))))
private theorem part852 : Route 2 2 7 1 2 4 2 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 2 part847 part851)
private theorem part853 : Route 2 4 7 2 4 3 3 :=
  (Route.bc (Route.split 2 7 2 2 1 1 2 2 1 2 3 (Route.bc part694) (Route.bc part852)))
private theorem part854 : Route 2 4 13 3 7 6 2 :=
  (Route.split 2 4 6 7 1 2 3 4 3 3 2 part845 part853)
private theorem part855 : Route 2 4 25 5 13 12 0 :=
  (Route.split 2 4 12 13 2 3 6 7 6 6 0 part846 part854)
private theorem part856 : Route 4 4 25 9 9 26 0 :=
  (Route.ab (Route.bc (Route.split 4 25 2 2 4 5 14 12 0 0 9 (Route.bc (Route.ab part842)) (Route.bc (Route.ab part855)))))
private theorem part857 : Route 4 8 25 18 17 17 0 :=
  (Route.bc (Route.split 4 25 4 4 9 9 8 9 0 0 17 (Route.bc part838) (Route.bc part856)))
private theorem part858 : Route 2 4 6 1 4 3 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 2 2 2 1 3 (Route.bc part612) (Route.bc part798)))
private theorem part859 : Route 4 4 6 2 3 6 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 3 3 3 3 3 (Route.bc (Route.ab part858)) (Route.bc (Route.ab part858)))))
private theorem part860 : Route 4 4 12 4 5 13 4 :=
  (Route.split 4 4 6 6 2 2 3 2 6 7 4 part859 part615)
private theorem part861 : Route 1 1 4 0 2 3 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 2 0 part1 part363)
private theorem part862 : Route 1 2 4 0 5 2 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 2 3 0 0 2 (Route.bc part668) (Route.bc (Route.ab part861))))
private theorem part863 : Route 2 3 4 0 5 5 0 :=
  (Route.bc (Route.split 2 4 1 2 0 0 2 3 0 0 5 (Route.bc (Route.ab part862)) (Route.bc part134)))
private theorem part864 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part70)))
private theorem part865 : Route 3 4 4 1 8 0 4 :=
  (Route.split 3 4 2 2 0 1 5 3 0 0 4 (Route.bc (Route.ab part863)) (Route.bc (Route.ab part864)))
private theorem part866 : Route 4 4 6 2 1 7 7 :=
  (Route.split 4 4 3 3 1 1 1 0 3 4 7 (Route.bc (Route.ab part588)) (Route.bc (Route.ab part865)))
private theorem part867 : Route 4 4 12 4 3 13 5 :=
  (Route.split 4 4 6 6 2 2 2 1 6 7 5 part589 part866)
private theorem part868 : Route 4 8 12 8 8 9 9 :=
  (Route.bc (Route.split 4 12 4 4 4 4 5 3 4 5 9 (Route.bc part860) (Route.bc part867)))
private theorem part869 : Route 4 6 8 4 5 13 4 :=
  (Route.split 4 6 4 4 2 2 3 2 6 7 4 (Route.bc part859) (Route.bc part589))
private theorem part870 : Route 4 4 7 3 1 7 6 :=
  (Route.split 4 4 3 4 1 2 0 1 4 3 6 (Route.bc (Route.ab part865)) part138)
private theorem part871 : Route 4 4 7 2 3 8 6 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 1 1 4 4 3 3 3 (Route.bc (Route.ab part695)) (Route.bc (Route.ab part695)))))
private theorem part872 : Route 4 7 8 5 4 12 5 :=
  (Route.split 4 7 4 4 3 2 1 3 6 6 5 (Route.bc part870) (Route.bc part871))
private theorem part873 : Route 4 8 13 9 9 9 8 :=
  (Route.split 4 8 6 7 4 5 5 4 4 5 8 (Route.bc part869) (Route.bc part872))
private theorem part874 : Route 4 8 25 17 17 18 0 :=
  (Route.split 4 8 12 13 8 9 8 9 9 9 0 part868 part873)
private theorem part875 : Route 4 16 25 35 34 0 0 :=
  (Route.bc (Route.split 4 25 8 8 18 17 17 17 0 0 0 (Route.bc part857) (Route.bc part874)))
private theorem part876 : Route 4 5 6 3 2 5 8 :=
  (Route.split 4 5 2 4 2 1 1 1 0 5 8 (Route.bc (Route.ab part406)) (Route.bc part628))
private theorem part877 : Route 4 6 9 5 5 14 3 :=
  (Route.split 4 6 4 5 2 3 3 2 6 8 3 (Route.bc part859) (Route.bc part876))
private theorem part878 : Route 4 6 16 8 9 26 0 :=
  (Route.split 4 6 7 9 3 5 4 5 12 14 0 part579 part877)
private theorem part879 : Route 4 12 16 16 18 18 0 :=
  (Route.bc (Route.split 4 16 6 6 8 8 9 9 0 0 18 (Route.bc part878) (Route.bc part878)))
private theorem part880 : Route 4 7 16 10 8 24 0 :=
  (Route.split 4 7 8 8 5 5 4 4 12 12 0 part872 part872)
private theorem part881 : Route 4 13 16 18 17 16 0 :=
  (Route.bc (Route.split 4 16 6 7 8 10 9 8 0 0 16 (Route.bc part878) (Route.bc part880)))
private theorem part882 : Route 4 16 25 34 35 0 0 :=
  (Route.split 4 16 12 13 16 18 18 17 0 0 0 (Route.bc part879) (Route.bc part881))
private theorem part883 : Route 8 16 25 69 0 0 0 :=
  (Route.ab (Route.bc (Route.split 16 25 4 4 35 34 0 0 0 0 0 (Route.bc (Route.ab part875)) (Route.bc (Route.ab part882)))))
theorem route_8_16_25 : Route 8 16 25 69 0 0 0 := part883
private theorem part884 : Route 2 2 13 1 3 9 1 :=
  (Route.split 2 2 6 7 1 0 1 2 4 5 1 part613 part684)
private theorem part885 : Route 2 4 13 2 6 8 2 :=
  (Route.bc (Route.split 2 13 2 2 1 1 3 3 1 1 8 (Route.bc part884) (Route.bc part884)))
private theorem part886 : Route 2 4 8 2 4 4 2 :=
  (Route.split 2 4 4 4 1 1 2 2 2 2 2 part132 part132)
private theorem part887 : Route 2 4 13 3 6 7 1 :=
  (Route.split 2 4 5 8 1 2 2 4 3 4 1 part610 part886)
private theorem part888 : Route 2 8 13 5 12 5 3 :=
  (Route.bc (Route.split 2 13 4 4 2 3 6 6 2 1 5 (Route.bc part885) (Route.bc part887)))
private theorem part889 : Route 4 8 13 10 7 10 6 :=
  (Route.ab (Route.bc (Route.split 8 13 2 2 5 5 5 5 3 3 7 (Route.bc (Route.ab part888)) (Route.bc (Route.ab part888)))))
private theorem part890 : Route 4 4 6 2 1 5 8 :=
  (Route.split 4 4 3 3 1 1 1 0 2 3 8 (Route.bc (Route.ab part595)) (Route.bc (Route.ab part547)))
private theorem part891 : Route 2 2 6 0 3 3 2 :=
  (Route.split 2 2 3 3 0 0 1 2 2 1 2 part75 (Route.ab part75))
private theorem part892 : Route 2 4 6 1 6 2 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 3 3 2 1 2 (Route.bc part891) (Route.bc (Route.ab part798))))
private theorem part893 : Route 4 4 6 2 4 5 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 2 2 3 3 5 (Route.bc (Route.ab part892)) (Route.bc (Route.ab part892))))
private theorem part894 : Route 4 6 8 4 5 14 3 :=
  (Route.split 4 6 4 4 2 2 1 4 8 6 3 (Route.bc part890) (Route.bc part893))
private theorem part895 : Route 3 4 4 0 8 2 4 :=
  (Route.split 3 4 2 2 0 0 4 4 1 1 4 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part488)))
private theorem part896 : Route 3 4 8 1 17 2 3 :=
  (Route.split 3 4 4 4 1 0 9 8 0 2 3 part547 part895)
private theorem part897 : Route 4 4 4 2 2 3 6 :=
  (Route.bc (Route.split 4 4 2 2 1 1 1 1 3 3 3 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part464))))
private theorem part898 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part136)))
private theorem part899 : Route 4 4 4 0 1 5 10 :=
  (Route.split 4 4 2 2 0 0 0 1 3 2 10 (Route.bc (Route.ab part546)) (Route.bc (Route.ab part898)))
private theorem part900 : Route 4 4 8 2 3 16 3 :=
  (Route.split 4 4 4 4 2 0 2 1 6 10 3 (Route.bc part897) (Route.bc part899))
private theorem part901 : Route 4 7 8 3 5 15 6 :=
  (Route.bc (Route.split 4 8 3 4 1 2 2 3 3 3 15 (Route.bc (Route.ab part896)) (Route.bc part900)))
private theorem part902 : Route 4 8 13 7 10 9 11 :=
  (Route.split 4 8 6 7 4 3 5 5 3 6 11 (Route.bc part894) (Route.bc part901))
private theorem part903 : Route 8 8 13 17 0 19 17 :=
  (Route.ab (Route.bc (Route.split 8 13 4 4 10 7 10 9 6 11 0 (Route.bc (Route.ab part889)) (Route.bc (Route.ab part902)))))
private theorem part904 : Route 2 3 5 0 2 6 2 :=
  (Route.split 2 3 2 3 0 0 1 1 2 4 2 (Route.bc part75) (Route.bc part637))
private theorem part905 : Route 2 3 5 1 2 5 1 :=
  (Route.split 2 3 2 3 0 1 1 1 2 3 1 (Route.bc part75) (Route.bc part447))
private theorem part906 : Route 2 5 6 1 4 3 5 :=
  (Route.split 2 5 3 3 0 1 2 2 2 1 5 (Route.bc part904) (Route.bc part905))
private theorem part907 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part17)) (Route.bc part75)))
private theorem part908 : Route 2 3 6 1 2 4 2 :=
  (Route.split 2 3 3 3 1 0 0 2 2 2 2 part573 part907)
private theorem part909 : Route 2 5 6 2 3 3 3 :=
  (Route.bc (Route.split 2 6 2 3 1 1 1 2 1 2 3 (Route.bc part613) (Route.bc part908)))
private theorem part910 : Route 4 5 6 3 2 6 8 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 2 3 3 5 3 2 (Route.bc (Route.ab part906)) (Route.bc (Route.ab part909)))))
private theorem part911 : Route 4 6 9 5 4 14 4 :=
  (Route.split 4 6 4 5 2 3 2 2 6 8 4 (Route.bc part615) (Route.bc part910))
private theorem part912 : Route 3 4 5 1 9 2 3 :=
  (Route.split 3 4 2 3 0 1 4 5 1 1 3 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part483)))
private theorem part913 : Route 3 4 9 2 18 2 2 :=
  (Route.split 3 4 4 5 1 1 9 9 0 2 2 part547 part912)
private theorem part914 : Route 2 3 9 1 4 9 1 :=
  (Route.split 2 3 4 5 0 1 2 2 4 5 1 part817 part905)
private theorem part915 : Route 3 4 9 2 18 3 2 :=
  (Route.bc (Route.split 3 9 2 2 1 1 9 9 1 1 3 (Route.bc (Route.ab part914)) (Route.bc (Route.ab part914))))
private theorem part916 : Route 4 6 9 4 5 16 4 :=
  (Route.bc (Route.split 4 9 3 3 2 2 2 3 2 2 16 (Route.bc (Route.ab part913)) (Route.bc (Route.ab part915))))
private theorem part917 : Route 6 8 9 9 30 0 8 :=
  (Route.bc (Route.split 6 9 4 4 5 4 14 16 4 4 0 (Route.bc (Route.ab part911)) (Route.bc (Route.ab part916))))
private theorem part918 : Route 2 2 7 0 3 4 2 :=
  (Route.split 2 2 3 4 0 0 1 2 2 2 2 part75 part463)
private theorem part919 : Route 2 4 7 1 8 2 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 4 4 2 1 2 (Route.bc (Route.ab part918)) (Route.bc (Route.ab part694))))
private theorem part920 : Route 2 4 7 2 8 1 2 :=
  (Route.bc (Route.split 2 7 2 2 1 1 4 4 1 1 1 (Route.bc (Route.ab part694)) (Route.bc (Route.ab part694))))
private theorem part921 : Route 2 7 8 3 16 5 0 :=
  (Route.split 2 7 4 4 1 2 8 8 3 2 0 (Route.bc part919) (Route.bc part920))
private theorem part922 : Route 4 7 8 6 13 10 0 :=
  (Route.ab (Route.bc (Route.split 7 8 2 2 3 3 5 5 0 0 13 (Route.bc (Route.ab part921)) (Route.bc (Route.ab part921)))))
private theorem part923 : Route 1 3 8 0 9 5 0 :=
  (Route.split 1 3 4 4 0 0 3 6 3 2 0 part279 part482)
private theorem part924 : Route 2 3 8 0 9 10 0 :=
  (Route.ab (Route.bc (Route.split 3 8 1 1 0 0 5 5 0 0 9 (Route.bc (Route.ab part923)) (Route.bc (Route.ab part923)))))
private theorem part925 : Route 3 3 5 1 5 7 0 :=
  (Route.split 3 3 2 3 1 0 2 3 2 5 0 (Route.bc (Route.ab part573)) (Route.bc (Route.ab part161)))
private theorem part926 : Route 3 3 8 1 8 12 0 :=
  (Route.split 3 3 3 5 0 1 3 5 5 7 0 (Route.bc (Route.ab part161)) part925)
private theorem part927 : Route 3 5 8 1 22 8 0 :=
  (Route.bc (Route.split 3 8 2 3 0 1 10 12 0 0 8 (Route.bc (Route.ab part924)) (Route.bc (Route.ab part926))))
private theorem part928 : Route 4 4 5 1 2 9 5 :=
  (Route.split 4 4 2 3 0 1 1 1 4 5 5 (Route.bc (Route.ab part576)) (Route.bc (Route.ab part627)))
private theorem part929 : Route 2 4 4 0 4 0 6 :=
  (Route.split 2 4 2 2 0 0 2 2 0 0 6 (Route.bc part136) (Route.bc part136))
private theorem part930 : Route 4 4 5 2 1 11 2 :=
  (Route.split 4 4 2 3 0 2 0 1 6 5 2 (Route.bc (Route.ab part929)) (Route.bc (Route.ab part88)))
private theorem part931 : Route 4 5 8 3 20 7 0 :=
  (Route.split 4 5 4 4 1 2 9 11 5 2 0 (Route.bc (Route.ab part928)) (Route.bc (Route.ab part930)))
private theorem part932 : Route 5 7 8 4 15 19 0 :=
  (Route.bc (Route.split 5 8 3 4 1 3 8 7 0 0 19 (Route.bc (Route.ab part927)) (Route.bc (Route.ab part931))))
private theorem part933 : Route 7 8 9 10 29 0 9 :=
  (Route.split 7 8 4 5 6 4 10 19 0 0 9 (Route.bc (Route.ab part922)) (Route.bc (Route.ab part932)))
private theorem part934 : Route 8 9 13 19 0 17 20 :=
  (Route.split 8 9 6 7 9 10 0 0 8 9 20 (Route.bc (Route.ab part917)) (Route.bc (Route.ab part933)))
private theorem part935 : Route 8 13 17 36 0 37 0 :=
  (Route.split 8 13 8 9 17 19 0 0 17 20 0 (Route.bc part903) (Route.bc part934))
private theorem part936 : Route 2 3 4 1 1 3 2 :=
  (Route.split 2 3 2 2 1 0 1 0 1 2 2 (Route.bc part174) (Route.bc part53))
private theorem part937 : Route 2 4 6 1 3 4 3 :=
  (Route.split 2 4 3 3 0 1 2 1 2 2 3 (Route.bc part817) (Route.bc part936))
private theorem part938 : Route 4 4 6 2 2 7 7 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 3 4 4 3 2 (Route.bc (Route.ab part845)) (Route.bc (Route.ab part937)))))
private theorem part939 : Route 4 6 8 4 4 14 5 :=
  (Route.split 4 6 4 4 2 2 2 2 7 7 5 (Route.bc part938) (Route.bc part938))
private theorem part940 : Route 4 6 17 9 8 28 0 :=
  (Route.split 4 6 8 9 4 5 4 4 14 14 0 part939 part911)
private theorem part941 : Route 1 2 4 0 5 0 1 :=
  (Route.split 1 2 2 2 0 0 3 2 0 0 1 part754 part18)
private theorem part942 : Route 2 2 4 0 0 5 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part941)) (Route.bc (Route.ab part941))))
private theorem part943 : Route 2 4 4 0 3 2 5 :=
  (Route.split 2 4 2 2 0 0 0 3 2 0 5 (Route.bc part942) (Route.bc part134))
private theorem part944 : Route 2 4 7 1 3 4 4 :=
  (Route.split 2 4 3 4 1 0 0 3 2 2 4 (Route.bc part844) part943)
private theorem part945 : Route 2 5 7 2 5 3 4 :=
  (Route.bc (Route.split 2 7 2 3 1 1 2 3 2 2 3 (Route.bc part852) (Route.bc part696)))
private theorem part946 : Route 2 7 9 3 8 8 2 :=
  (Route.split 2 7 4 5 1 2 3 5 4 4 2 (Route.bc part944) (Route.bc part945))
private theorem part947 : Route 4 7 9 5 6 15 5 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 3 2 8 7 2 3 6 (Route.bc (Route.ab part946)) (Route.bc (Route.ab part698)))))
private theorem part948 : Route 4 7 17 10 10 27 0 :=
  (Route.split 4 7 8 9 5 5 4 6 12 15 0 part872 part947)
private theorem part949 : Route 4 13 17 19 18 18 0 :=
  (Route.bc (Route.split 4 17 6 7 9 10 8 10 0 0 18 (Route.bc part940) (Route.bc part948)))
private theorem part950 : Route 4 6 8 3 5 14 5 :=
  (Route.split 4 6 4 4 1 2 2 3 8 6 5 (Route.bc part578) (Route.bc part859))
private theorem part951 : Route 4 8 13 8 9 10 9 :=
  (Route.split 4 8 6 7 3 5 5 4 5 5 9 (Route.bc part950) (Route.bc part872))
private theorem part952 : Route 4 7 9 5 5 14 5 :=
  (Route.split 4 7 4 5 2 3 3 2 6 8 5 (Route.bc part871) (Route.bc part740))
private theorem part953 : Route 4 9 13 10 10 8 9 :=
  (Route.split 4 9 6 7 5 5 5 5 3 5 9 (Route.bc part877) (Route.bc part952))
private theorem part954 : Route 4 13 17 18 19 18 0 :=
  (Route.split 4 13 8 9 8 10 9 10 9 9 0 (Route.bc part951) (Route.bc part953))
private theorem part955 : Route 8 13 17 37 0 36 0 :=
  (Route.ab (Route.bc (Route.split 13 17 4 4 19 18 18 18 0 0 0 (Route.bc (Route.ab part949)) (Route.bc (Route.ab part954)))))
private theorem part956 : Route 8 17 26 73 0 0 0 :=
  (Route.split 8 17 13 13 36 37 0 0 0 0 0 (Route.bc part935) (Route.bc part955))
theorem route_8_17_26 : Route 8 17 26 73 0 0 0 := part956
private theorem part957 : Route 6 8 9 10 28 0 6 :=
  (Route.bc (Route.split 6 9 4 4 5 5 14 14 3 3 0 (Route.bc (Route.ab part877)) (Route.bc (Route.ab part877))))
private theorem part958 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part75 part53)
private theorem part959 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part958) (Route.bc part613)))
private theorem part960 : Route 4 4 6 2 1 8 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 4 4 3 3 1 (Route.bc (Route.ab part959)) (Route.bc (Route.ab part959)))))
private theorem part961 : Route 4 6 8 3 15 14 0 :=
  (Route.split 4 6 4 4 2 1 8 7 6 8 0 (Route.bc (Route.ab part960)) (Route.bc (Route.ab part578)))
private theorem part962 : Route 2 3 8 1 8 7 0 :=
  (Route.split 2 3 4 4 0 1 4 4 4 3 0 part488 part864)
private theorem part963 : Route 3 5 8 2 19 7 0 :=
  (Route.bc (Route.split 3 8 2 3 1 1 7 12 0 0 7 (Route.bc (Route.ab part962)) (Route.bc (Route.ab part926))))
private theorem part964 : Route 5 6 8 4 14 17 0 :=
  (Route.bc (Route.split 5 8 3 3 2 2 7 7 0 0 17 (Route.bc (Route.ab part963)) (Route.bc (Route.ab part963))))
private theorem part965 : Route 6 8 9 7 31 0 11 :=
  (Route.split 6 8 4 5 3 4 14 17 0 0 11 (Route.bc (Route.ab part961)) (Route.bc (Route.ab part964)))
private theorem part966 : Route 8 9 12 17 0 17 21 :=
  (Route.split 8 9 6 6 10 7 0 0 6 11 21 (Route.bc (Route.ab part957)) (Route.bc (Route.ab part965)))
private theorem part967 : Route 7 8 9 10 28 0 10 :=
  (Route.bc (Route.split 7 9 4 4 5 5 14 14 5 5 0 (Route.bc (Route.ab part952)) (Route.bc (Route.ab part952))))
private theorem part968 : Route 2 2 8 1 2 5 1 :=
  (Route.split 2 2 4 4 0 1 1 1 3 2 1 part131 part129)
private theorem part969 : Route 2 4 8 2 10 1 2 :=
  (Route.bc (Route.split 2 8 2 2 1 1 5 5 1 1 1 (Route.bc (Route.ab part968)) (Route.bc (Route.ab part968))))
private theorem part970 : Route 2 2 8 0 3 5 2 :=
  (Route.split 2 2 4 4 0 0 2 1 2 3 2 part463 part131)
private theorem part971 : Route 2 4 8 1 10 2 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 5 5 1 2 2 (Route.bc (Route.ab part968)) (Route.bc (Route.ab part970))))
private theorem part972 : Route 2 8 8 3 20 0 5 :=
  (Route.bc (Route.split 2 8 4 4 2 1 10 10 2 3 0 (Route.bc part969) (Route.bc part971)))
private theorem part973 : Route 4 8 8 6 17 0 10 :=
  (Route.ab (Route.bc (Route.split 8 8 2 2 3 3 0 0 5 5 17 (Route.bc (Route.ab part972)) (Route.bc (Route.ab part972)))))
private theorem part974 : Route 4 5 8 2 20 10 0 :=
  (Route.split 4 5 4 4 1 1 10 10 5 5 0 (Route.bc (Route.ab part628)) (Route.bc (Route.ab part628)))
private theorem part975 : Route 2 4 5 1 11 0 2 :=
  (Route.split 2 4 2 3 0 1 5 6 0 0 2 (Route.bc (Route.ab part134)) (Route.bc part465))
private theorem part976 : Route 4 4 5 2 1 10 3 :=
  (Route.bc (Route.split 4 5 2 2 1 1 0 1 2 1 10 (Route.bc (Route.ab part975)) (Route.bc (Route.ab part412))))
private theorem part977 : Route 4 5 8 3 19 8 0 :=
  (Route.split 4 5 4 4 1 2 9 10 5 3 0 (Route.bc (Route.ab part928)) (Route.bc (Route.ab part976)))
private theorem part978 : Route 5 8 8 5 18 0 17 :=
  (Route.split 5 8 4 4 2 3 10 8 0 0 17 (Route.bc (Route.ab part974)) (Route.bc (Route.ab part977)))
private theorem part979 : Route 8 8 9 11 0 27 12 :=
  (Route.split 8 8 4 5 6 5 0 0 10 17 12 (Route.bc (Route.ab part973)) (Route.bc (Route.ab part978)))
private theorem part980 : Route 8 9 15 21 0 22 17 :=
  (Route.split 8 9 7 8 10 11 0 0 10 12 17 (Route.bc (Route.ab part967)) (Route.bc part979))
private theorem part981 : Route 8 9 27 38 0 39 0 :=
  (Route.split 8 9 12 15 17 21 0 0 17 22 0 part966 part980)
private theorem part982 : Route 2 2 3 1 1 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 2 1 0 1 (Route.bc (Route.ab part492)) (Route.bc (Route.ab part13)))))
private theorem part983 : Route 2 2 3 0 0 4 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63))))
private theorem part984 : Route 2 3 4 1 1 3 3 :=
  (Route.split 2 3 2 2 1 0 1 0 1 2 3 (Route.bc part982) (Route.bc part983))
private theorem part985 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part131) (Route.bc part131)))
private theorem part986 : Route 2 4 7 1 3 6 3 :=
  (Route.split 2 4 3 4 1 0 1 2 3 3 3 (Route.bc part984) part985)
private theorem part987 : Route 1 2 3 0 3 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 2 1 0 1 (Route.bc part432) (Route.bc (Route.ab part2))))
private theorem part988 : Route 2 2 3 0 1 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 1 1 3 (Route.bc (Route.ab part987)) (Route.bc (Route.ab part52))))
private theorem part989 : Route 1 3 3 1 1 1 1 :=
  (Route.split 1 3 1 2 0 1 0 1 1 0 1 (Route.bc part194) (Route.bc part26))
private theorem part990 : Route 2 3 3 1 1 2 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 1 1 1 2 1 (Route.bc (Route.ab part989)) (Route.bc (Route.ab part173)))))
private theorem part991 : Route 2 3 5 1 2 5 2 :=
  (Route.split 2 3 2 3 0 1 1 1 2 3 2 (Route.bc part988) (Route.bc part990))
private theorem part992 : Route 2 2 5 1 1 5 1 :=
  (Route.split 2 2 2 3 0 1 0 1 2 3 1 part130 part982)
private theorem part993 : Route 1 2 5 0 6 1 1 :=
  (Route.split 1 2 2 3 0 0 3 3 0 1 1 part754 part987)
private theorem part994 : Route 1 2 5 0 6 0 1 :=
  (Route.split 1 2 2 3 0 0 2 4 0 0 1 part18 part63)
private theorem part995 : Route 2 2 5 0 1 6 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 1 0 1 1 6 (Route.bc (Route.ab part993)) (Route.bc (Route.ab part994))))
private theorem part996 : Route 2 4 5 1 2 5 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 1 1 2 5 (Route.bc part992) (Route.bc part995)))
private theorem part997 : Route 2 5 7 2 4 5 4 :=
  (Route.split 2 5 3 4 1 1 2 2 2 3 4 (Route.bc part991) (Route.bc part996))
private theorem part998 : Route 2 7 9 3 7 7 4 :=
  (Route.split 2 7 4 5 1 2 3 4 3 4 4 (Route.bc part986) (Route.bc part997))
private theorem part999 : Route 2 7 9 2 8 8 3 :=
  (Route.split 2 7 4 5 1 1 3 5 4 4 3 (Route.bc part944) (Route.bc part697))
private theorem part1000 : Route 4 7 9 5 5 15 7 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 3 2 7 8 4 3 5 (Route.bc (Route.ab part998)) (Route.bc (Route.ab part999)))))
private theorem part1001 : Route 7 8 9 10 29 0 12 :=
  (Route.bc (Route.split 7 9 4 4 5 5 15 14 7 5 0 (Route.bc (Route.ab part1000)) (Route.bc (Route.ab part952))))
private theorem part1002 : Route 8 9 14 20 0 21 19 :=
  (Route.split 8 9 7 7 10 10 0 0 12 9 19 (Route.bc (Route.ab part1001)) (Route.bc (Route.ab part933)))
private theorem part1003 : Route 8 9 27 39 0 38 0 :=
  (Route.split 8 9 13 14 19 20 0 0 17 21 0 part934 part1002)
private theorem part1004 : Route 8 18 27 77 0 0 0 :=
  (Route.bc (Route.split 8 27 9 9 38 39 0 0 0 0 0 (Route.bc part981) (Route.bc part1003)))
theorem route_8_18_27 : Route 8 18 27 77 0 0 0 := part1004
private theorem part1005 : Route 3 4 6 1 13 1 3 :=
  (Route.split 3 4 2 4 0 1 4 9 1 0 3 (Route.bc (Route.ab part488)) part547)
private theorem part1006 : Route 3 4 10 2 21 2 2 :=
  (Route.split 3 4 4 6 1 1 8 13 1 1 2 part588 part1005)
private theorem part1007 : Route 2 4 6 0 14 2 2 :=
  (Route.split 2 4 3 3 0 0 7 7 1 1 2 (Route.bc part85) (Route.bc part85))
private theorem part1008 : Route 2 4 6 1 13 0 2 :=
  (Route.split 2 4 2 4 0 1 5 8 0 0 2 (Route.bc (Route.ab part134)) part135)
private theorem part1009 : Route 4 4 6 1 2 13 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 2 0 2 2 13 (Route.bc (Route.ab part1007)) (Route.bc (Route.ab part1008))))
private theorem part1010 : Route 4 4 10 3 3 20 2 :=
  (Route.split 4 4 4 6 2 1 1 2 7 13 2 (Route.bc part138) part1009)
private theorem part1011 : Route 4 7 10 5 5 18 4 :=
  (Route.bc (Route.split 4 10 3 4 2 3 2 3 2 2 18 (Route.bc (Route.ab part1006)) (Route.bc part1010)))
private theorem part1012 : Route 4 6 7 3 3 8 9 :=
  (Route.bc (Route.split 4 7 2 4 1 2 1 2 3 6 8 (Route.bc (Route.ab part686)) (Route.bc part687)))
private theorem part1013 : Route 4 7 10 5 5 15 6 :=
  (Route.split 4 7 4 6 2 3 2 3 6 9 6 (Route.bc part687) (Route.bc part1012))
private theorem part1014 : Route 7 8 10 10 33 0 10 :=
  (Route.bc (Route.split 7 10 4 4 5 5 18 15 4 6 0 (Route.bc (Route.ab part1011)) (Route.bc (Route.ab part1013))))
private theorem part1015 : Route 7 8 19 20 61 0 0 :=
  (Route.split 7 8 9 10 10 10 28 33 0 0 0 part967 part1014)
private theorem part1016 : Route 8 14 19 40 0 41 0 :=
  (Route.bc (Route.split 8 19 7 7 20 20 0 0 0 0 41 (Route.bc (Route.ab part1015)) (Route.bc (Route.ab part1015))))
private theorem part1017 : Route 4 5 7 2 4 8 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 4 4 4 4 4 (Route.bc (Route.ab part697)) (Route.bc (Route.ab part697)))))
private theorem part1018 : Route 4 7 10 5 6 16 5 :=
  (Route.split 4 7 5 5 2 3 4 2 8 8 5 (Route.bc part1017) (Route.bc part740))
private theorem part1019 : Route 4 7 19 10 11 30 0 :=
  (Route.split 4 7 9 10 5 5 5 6 14 16 0 part952 part1018)
private theorem part1020 : Route 2 2 7 0 2 6 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 1 1 1 1 6 (Route.bc (Route.ab part831)) (Route.bc (Route.ab part831))))
private theorem part1021 : Route 2 4 7 1 4 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 2 2 2 1 5 (Route.bc part1020) (Route.bc part834)))
private theorem part1022 : Route 2 5 7 2 4 4 4 :=
  (Route.split 2 5 3 4 1 1 2 2 2 2 4 (Route.bc part991) (Route.bc part718))
private theorem part1023 : Route 2 7 9 3 8 7 3 :=
  (Route.split 2 7 4 5 1 2 4 4 3 4 3 (Route.bc part1021) (Route.bc part1022))
private theorem part1024 : Route 4 7 9 6 5 15 5 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 3 3 8 7 2 3 5 (Route.bc (Route.ab part946)) (Route.bc (Route.ab part1023)))))
private theorem part1025 : Route 4 7 19 11 10 30 0 :=
  (Route.split 4 7 9 10 6 5 5 5 15 15 0 part1024 part1013)
private theorem part1026 : Route 7 8 19 21 60 0 0 :=
  (Route.bc (Route.split 7 19 4 4 10 11 30 30 0 0 0 (Route.bc (Route.ab part1019)) (Route.bc (Route.ab part1025))))
private theorem part1027 : Route 8 14 19 41 0 40 0 :=
  (Route.bc (Route.split 8 19 7 7 20 21 0 0 0 0 40 (Route.bc (Route.ab part1015)) (Route.bc (Route.ab part1026))))
private theorem part1028 : Route 8 19 28 81 0 0 0 :=
  (Route.split 8 19 14 14 40 41 0 0 0 0 0 (Route.bc part1016) (Route.bc part1027))
theorem route_8_19_28 : Route 8 19 28 81 0 0 0 := part1028
private theorem part1029 : Route 4 5 8 3 4 7 8 :=
  (Route.split 4 5 4 4 1 2 1 3 5 2 8 (Route.bc part628) (Route.bc part764))
private theorem part1030 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part53) (Route.bc part70))
private theorem part1031 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 4 4 1 0 0 3 3 2 2 part1030 part54)
private theorem part1032 : Route 2 5 8 2 5 4 3 :=
  (Route.bc (Route.split 2 8 2 3 1 1 2 3 1 2 4 (Route.bc part968) (Route.bc part1031)))
private theorem part1033 : Route 4 5 8 4 3 8 6 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 2 2 4 4 3 3 3 (Route.bc (Route.ab part1032)) (Route.bc (Route.ab part1032)))))
private theorem part1034 : Route 5 8 8 7 15 0 14 :=
  (Route.bc (Route.split 5 8 4 4 3 4 7 8 8 6 0 (Route.bc (Route.ab part1029)) (Route.bc (Route.ab part1033))))
private theorem part1035 : Route 5 8 14 11 29 0 10 :=
  (Route.split 5 8 6 8 4 7 14 15 0 0 10 (Route.bc part964) part1034)
private theorem part1036 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part131 part131)
private theorem part1037 : Route 2 2 15 1 3 11 1 :=
  (Route.split 2 2 7 8 1 0 1 2 5 6 1 part685 part1036)
private theorem part1038 : Route 2 4 15 2 22 2 2 :=
  (Route.bc (Route.split 2 15 2 2 1 1 11 11 1 1 2 (Route.bc (Route.ab part1037)) (Route.bc (Route.ab part1037))))
private theorem part1039 : Route 3 4 10 2 14 2 4 :=
  (Route.split 3 4 5 5 1 1 7 7 1 1 4 part531 part531)
private theorem part1040 : Route 3 4 15 3 21 3 3 :=
  (Route.split 3 4 5 10 1 2 7 14 1 2 3 part531 part1039)
private theorem part1041 : Route 4 5 15 5 5 19 5 :=
  (Route.bc (Route.split 4 15 2 3 2 3 2 3 2 3 19 (Route.bc (Route.ab part1038)) (Route.bc (Route.ab part1040))))
private theorem part1042 : Route 3 4 5 2 9 2 1 :=
  (Route.split 3 4 2 3 1 1 3 6 1 1 1 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part280)))
private theorem part1043 : Route 4 5 7 3 3 6 8 :=
  (Route.split 4 5 3 4 2 1 2 1 1 5 8 (Route.bc (Route.ab part1042)) (Route.bc part628))
private theorem part1044 : Route 4 5 8 2 2 10 9 :=
  (Route.split 4 5 4 4 1 1 1 1 5 5 9 (Route.bc part628) (Route.bc part628))
private theorem part1045 : Route 4 5 15 5 5 16 6 :=
  (Route.split 4 5 7 8 3 2 3 2 6 10 6 part1043 part1044)
private theorem part1046 : Route 5 8 15 10 35 0 11 :=
  (Route.bc (Route.split 5 15 4 4 5 5 19 16 5 6 0 (Route.bc (Route.ab part1041)) (Route.bc (Route.ab part1045))))
private theorem part1047 : Route 5 8 29 21 64 0 0 :=
  (Route.split 5 8 14 15 11 10 29 35 0 0 0 part1035 part1046)
private theorem part1048 : Route 4 5 7 3 3 8 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 2 4 4 4 4 3 (Route.bc (Route.ab part697)) (Route.bc (Route.ab part1022)))))
private theorem part1049 : Route 4 5 14 6 6 16 5 :=
  (Route.split 4 5 7 7 3 3 3 3 8 8 5 part1048 part1048)
private theorem part1050 : Route 4 5 29 11 11 32 0 :=
  (Route.split 4 5 14 15 6 5 6 5 16 16 0 part1049 part1045)
private theorem part1051 : Route 2 5 7 2 4 3 4 :=
  (Route.split 2 5 3 4 1 1 2 2 1 2 4 (Route.bc part905) (Route.bc part718))
private theorem part1052 : Route 4 5 7 3 3 7 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 2 1 3 4 4 4 3 (Route.bc (Route.ab part1051)) (Route.bc (Route.ab part697)))))
private theorem part1053 : Route 4 5 14 6 6 15 5 :=
  (Route.split 4 5 7 7 3 3 3 3 8 7 5 part1048 part1052)
private theorem part1054 : Route 4 5 29 11 11 31 0 :=
  (Route.split 4 5 14 15 6 5 6 5 15 16 0 part1053 part1045)
private theorem part1055 : Route 5 8 29 22 63 0 0 :=
  (Route.bc (Route.split 5 29 4 4 11 11 32 31 0 0 0 (Route.bc (Route.ab part1050)) (Route.bc (Route.ab part1054))))
private theorem part1056 : Route 8 10 29 43 0 42 0 :=
  (Route.bc (Route.split 8 29 5 5 21 22 0 0 0 0 42 (Route.bc (Route.ab part1047)) (Route.bc (Route.ab part1055))))
private theorem part1057 : Route 8 10 29 42 0 43 0 :=
  (Route.bc (Route.split 8 29 5 5 21 21 0 0 0 0 43 (Route.bc (Route.ab part1047)) (Route.bc (Route.ab part1047))))
private theorem part1058 : Route 8 20 29 85 0 0 0 :=
  (Route.bc (Route.split 8 29 10 10 43 42 0 0 0 0 0 (Route.bc part1056) (Route.bc part1057)))
theorem route_8_20_29 : Route 8 20 29 85 0 0 0 := part1058

end RectangularH3.SplitRoute26
