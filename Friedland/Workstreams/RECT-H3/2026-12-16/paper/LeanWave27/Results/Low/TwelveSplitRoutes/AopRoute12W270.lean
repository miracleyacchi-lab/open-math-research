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
private theorem part3 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part4 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part3))
private theorem part5 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab (Route.bc part4))))))
private theorem part6 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part5))))
private theorem part7 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part8 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part7)
private theorem part9 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part8)
private theorem part10 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part9) (Route.bc (Route.ab part2))))
private theorem part11 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part12 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part13 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part12)
private theorem part14 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part13) (Route.bc part1))
private theorem part15 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part11)))
private theorem part16 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part11)) (Route.ab part15))
private theorem part17 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part10)) (Route.bc part16)))
private theorem part18 : Route 3 3 4 1 3 4 2 :=
  (Route.split 3 3 2 2 1 0 1 2 2 2 2 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part5)))
private theorem part19 : Route 3 3 7 1 5 8 2 :=
  (Route.split 3 3 3 4 0 1 2 3 4 4 2 (Route.bc part6) part18)
private theorem part20 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part3)) (Route.bc part16))
private theorem part21 : Route 3 3 4 2 2 2 2 :=
  (Route.split 3 3 2 2 1 1 1 1 1 1 2 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20)))
private theorem part22 : Route 3 3 7 2 4 5 2 :=
  (Route.split 3 3 3 4 0 2 2 2 3 2 2 part6 part21)
private theorem part23 : Route 3 6 7 3 13 3 4 :=
  (Route.bc (Route.split 3 7 3 3 1 2 8 5 2 2 3 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part11)) (Route.bc (Route.ab (Route.bc part11))))
private theorem part25 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part11)) part24)
private theorem part26 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 1 0 1 1 1 2 1 (Route.bc part16) (Route.bc part25))
private theorem part27 : Route 2 3 7 1 5 5 1 :=
  (Route.split 2 3 3 4 0 1 3 2 2 3 1 part5 part26)
private theorem part28 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part29 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part28)
private theorem part30 : Route 1 2 3 0 0 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 1 1 0 (Route.bc part29) (Route.bc part29)))
private theorem part31 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part11)
private theorem part32 : Route 1 3 4 0 3 3 0 :=
  (Route.split 1 3 2 2 0 0 0 3 2 1 0 (Route.bc part30) (Route.bc part31))
private theorem part33 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part26)))))
private theorem part34 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part14)
private theorem part35 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part34))))
private theorem part36 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part37 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part35) (Route.bc part36))
private theorem part38 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part3) (Route.bc part3))
private theorem part39 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part38)))))
private theorem part40 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part39))))
private theorem part41 : Route 3 4 7 2 3 4 5 :=
  (Route.split 3 4 3 4 1 1 2 1 1 3 5 (Route.bc part33) part40)
private theorem part42 : Route 3 6 7 3 8 3 6 :=
  (Route.bc (Route.split 3 7 2 4 1 2 5 3 1 5 3 (Route.bc (Route.ab part27)) (Route.bc part41)))
private theorem part43 : Route 3 7 12 6 21 10 0 :=
  (Route.split 3 7 6 6 3 3 13 8 4 6 0 (Route.bc part23) (Route.bc part42))
private theorem part44 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part2)) (Route.bc part10))
private theorem part45 : Route 3 3 3 1 2 2 3 :=
  (Route.split 3 3 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part20)))
private theorem part46 : Route 2 3 3 0 4 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 1 1 1 1 4 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part44)))))
private theorem part47 : Route 3 3 4 1 3 3 3 :=
  (Route.split 3 3 2 2 0 1 2 1 2 1 3 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part20)))
private theorem part48 : Route 3 3 7 2 5 5 2 :=
  (Route.split 3 3 3 4 1 1 2 3 2 3 2 part45 part47)
private theorem part49 : Route 3 6 7 4 9 3 4 :=
  (Route.bc (Route.split 3 7 3 3 2 2 5 4 2 2 3 (Route.bc part48) (Route.bc part22)))
private theorem part50 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part31)) (Route.bc part36))
private theorem part51 : Route 3 3 3 0 3 3 3 :=
  (Route.split 3 3 1 2 0 0 2 1 0 3 3 (Route.bc (Route.ab (Route.bc part4))) (Route.bc (Route.ab part50)))
private theorem part52 : Route 3 3 7 1 6 7 2 :=
  (Route.split 3 3 3 4 0 1 3 3 3 4 2 part51 part18)
private theorem part53 : Route 3 6 7 3 11 4 4 :=
  (Route.bc (Route.split 3 7 3 3 2 1 4 7 2 2 4 (Route.bc part22) (Route.bc (Route.ab part52))))
private theorem part54 : Route 3 7 12 7 20 8 0 :=
  (Route.split 3 7 6 6 4 3 9 11 4 4 0 (Route.bc part49) (Route.bc part53))
private theorem part55 : Route 6 7 12 13 14 18 0 :=
  (Route.ab (Route.bc (Route.split 7 12 3 3 6 7 10 8 0 0 14 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part54)))))
private theorem part56 : Route 6 7 12 14 13 16 0 :=
  (Route.ab (Route.bc (Route.split 7 12 3 3 7 7 8 8 0 0 13 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part54)))))
private theorem part57 : Route 7 12 12 27 34 0 0 :=
  (Route.split 7 12 6 6 13 14 18 16 0 0 0 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part56)))
private theorem part58 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part35) part50)
private theorem part59 : Route 3 4 5 2 4 2 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 2 2 2 2 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58))))
private theorem part60 : Route 3 4 5 3 3 4 1 :=
  (Route.split 3 4 2 3 1 2 1 2 2 2 1 (Route.bc (Route.ab part37)) (Route.bc part21))
private theorem part61 : Route 4 5 6 5 6 5 1 :=
  (Route.split 4 5 3 3 2 3 2 4 4 1 1 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part60)))
private theorem part62 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part16) part5)
private theorem part63 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part20)) part6)
private theorem part64 : Route 3 5 5 2 6 3 4 :=
  (Route.bc (Route.split 3 5 2 3 1 1 3 3 1 3 3 (Route.bc (Route.ab part62)) (Route.bc part63)))
private theorem part65 : Route 5 5 6 4 7 7 4 :=
  (Route.split 5 5 3 3 2 2 4 3 3 4 4 (Route.bc (Route.ab (Route.bc part64))) (Route.bc (Route.ab part64)))
private theorem part66 : Route 5 6 9 9 12 5 2 :=
  (Route.split 5 6 4 5 5 4 5 7 1 4 2 (Route.bc (Route.ab part61)) (Route.bc part65))
private theorem part67 : Route 2 3 6 1 6 3 1 :=
  (Route.split 2 3 3 3 0 1 3 3 2 1 1 part5 part20)
private theorem part68 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part34)) (Route.bc part36))
private theorem part69 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part50) (Route.bc part68))
private theorem part70 : Route 3 4 6 2 8 5 1 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 5 1 0 5 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part69))))
private theorem part71 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part15 part24)
private theorem part72 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part24) (Route.ab (Route.bc part24)))
private theorem part73 : Route 2 4 4 1 4 2 2 :=
  (Route.split 2 4 2 2 1 0 1 3 1 1 2 (Route.bc part71) (Route.bc part72))
private theorem part74 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part24) (Route.bc part24))
private theorem part75 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 1 0 2 4 1 1 1 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part74))))
private theorem part76 : Route 4 4 4 2 3 3 5 :=
  (Route.split 4 4 2 2 1 1 2 1 1 2 5 (Route.bc (Route.ab (Route.bc part75))) (Route.bc (Route.ab part75)))
private theorem part77 : Route 4 4 6 3 5 7 2 :=
  (Route.split 4 4 2 4 1 2 2 3 2 5 2 (Route.bc (Route.ab part73)) (Route.bc part76))
private theorem part78 : Route 4 6 7 5 10 3 5 :=
  (Route.split 4 6 3 4 2 3 5 5 1 2 5 (Route.bc (Route.ab part70)) (Route.bc part77))
private theorem part79 : Route 3 4 5 2 6 3 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 3 3 1 1 3 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part62))))
private theorem part80 : Route 3 5 7 3 9 5 2 :=
  (Route.split 3 5 3 4 1 2 3 6 3 2 2 (Route.bc part63) (Route.bc part79))
private theorem part81 : Route 2 3 7 2 5 4 0 :=
  (Route.split 2 3 3 4 1 1 3 2 1 3 0 part20 part26)
private theorem part82 : Route 3 5 7 4 8 3 2 :=
  (Route.bc (Route.split 3 7 2 3 2 2 4 4 0 2 3 (Route.bc (Route.ab part81)) (Route.bc part22)))
private theorem part83 : Route 5 6 7 7 8 5 4 :=
  (Route.bc (Route.split 5 7 3 3 3 4 5 3 2 2 5 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part82))))
private theorem part84 : Route 6 7 9 12 8 9 3 :=
  (Route.split 6 7 4 5 5 7 3 5 5 4 3 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part83)))
private theorem part85 : Route 6 9 12 21 13 5 0 :=
  (Route.split 6 9 5 7 9 12 5 8 2 3 0 (Route.bc (Route.ab part66)) (Route.bc part84))
private theorem part86 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31))))
private theorem part87 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part86) (Route.bc part36))
private theorem part88 : Route 3 4 4 1 5 2 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 2 3 3 1 2 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part26))))
private theorem part89 : Route 3 4 6 1 7 7 2 :=
  (Route.split 3 4 2 4 0 1 2 5 3 4 2 (Route.bc (Route.ab part87)) (Route.bc part88))
private theorem part90 : Route 3 5 6 2 8 6 2 :=
  (Route.split 3 5 3 3 1 1 4 4 3 3 2 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63)))
private theorem part91 : Route 3 6 9 3 15 4 5 :=
  (Route.split 3 6 4 5 1 2 7 8 2 2 5 (Route.bc part89) (Route.bc part90))
private theorem part92 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part37))))
private theorem part93 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part34))
private theorem part94 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part93)) part92)
private theorem part95 : Route 3 3 9 3 4 4 2 :=
  (Route.split 3 3 4 5 1 2 3 1 1 3 2 (Route.ab part92) part94)
private theorem part96 : Route 3 3 4 0 3 4 4 :=
  (Route.split 3 3 1 3 0 0 1 2 1 3 4 (Route.bc (Route.ab part44)) part6)
private theorem part97 : Route 3 3 9 1 6 8 3 :=
  (Route.split 3 3 4 5 0 1 3 3 4 4 3 part96 part63)
private theorem part98 : Route 3 6 9 4 12 3 5 :=
  (Route.bc (Route.split 3 9 3 3 3 1 4 8 2 3 3 (Route.bc part95) (Route.bc (Route.ab part97))))
private theorem part99 : Route 3 9 12 7 27 10 0 :=
  (Route.split 3 9 6 6 3 4 15 12 5 5 0 (Route.bc part91) (Route.bc part98))
private theorem part100 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part101 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part100))
private theorem part102 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part101)) (Route.bc (Route.ab (Route.bc part101))))))
private theorem part103 : Route 2 3 6 0 9 4 1 :=
  (Route.split 2 3 3 3 0 0 3 6 3 1 1 (Route.bc part50) part102)
private theorem part104 : Route 3 4 6 0 8 9 2 :=
  (Route.bc (Route.split 3 6 2 2 0 0 4 4 1 1 9 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103))))
private theorem part105 : Route 3 5 6 3 6 6 1 :=
  (Route.split 3 5 2 4 1 2 2 4 2 4 1 (Route.bc (Route.ab part58)) (Route.bc part59))
private theorem part106 : Route 3 6 9 3 14 3 6 :=
  (Route.split 3 6 4 5 0 3 8 6 2 1 6 (Route.bc part104) (Route.bc part105))
private theorem part107 : Route 3 9 12 6 28 12 0 :=
  (Route.split 3 9 6 6 3 3 14 14 6 6 0 (Route.bc part106) (Route.bc part106))
private theorem part108 : Route 6 9 12 13 21 22 0 :=
  (Route.ab (Route.bc (Route.split 9 12 3 3 7 6 10 12 0 0 21 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part107)))))
private theorem part109 : Route 9 12 12 34 27 0 0 :=
  (Route.split 9 12 6 6 21 13 5 22 0 0 0 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part108)))
private theorem part110 : Route 12 12 16 61 0 0 0 :=
  (Route.split 12 12 7 9 27 34 0 0 0 0 0 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part109)))
theorem route_12_12_16 : Route 12 12 16 61 0 0 0 := part110
private theorem part111 : Route 3 6 7 4 8 3 4 :=
  (Route.bc (Route.split 3 7 3 3 2 2 4 4 2 2 3 (Route.bc part22) (Route.bc part22)))
private theorem part112 : Route 3 7 12 7 19 8 0 :=
  (Route.split 3 7 6 6 3 4 11 8 4 4 0 (Route.bc part53) (Route.bc part111))
private theorem part113 : Route 6 7 12 14 12 16 0 :=
  (Route.ab (Route.bc (Route.split 7 12 3 3 7 7 8 8 0 0 12 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part112)))))
private theorem part114 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part50))))
private theorem part115 : Route 3 3 7 1 4 4 4 :=
  (Route.split 3 3 3 4 0 1 1 3 3 1 4 part114 (Route.ab part92))
private theorem part116 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part7)) part1)
private theorem part117 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part116) (Route.bc part2)))
private theorem part118 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part2) (Route.bc part117))
private theorem part119 : Route 2 3 3 0 4 1 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 2 1 4 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part44)))))
private theorem part120 : Route 3 3 4 1 2 4 3 :=
  (Route.split 3 3 2 2 1 0 1 1 1 3 3 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part119)))
private theorem part121 : Route 3 3 7 1 4 7 3 :=
  (Route.split 3 3 3 4 0 1 2 2 3 4 3 part6 part120)
private theorem part122 : Route 3 6 7 2 11 3 7 :=
  (Route.bc (Route.split 3 7 3 3 1 1 4 7 4 3 3 (Route.bc part115) (Route.bc (Route.ab part121))))
private theorem part123 : Route 3 3 4 2 1 3 2 :=
  (Route.split 3 3 2 2 1 1 0 1 2 1 2 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part20)))
private theorem part124 : Route 3 3 7 2 3 6 2 :=
  (Route.split 3 3 3 4 0 2 2 1 3 3 2 part6 part123)
private theorem part125 : Route 3 6 7 3 10 2 6 :=
  (Route.bc (Route.split 3 7 3 3 1 2 4 6 4 2 2 (Route.bc part115) (Route.bc (Route.ab part124))))
private theorem part126 : Route 3 7 12 5 21 13 0 :=
  (Route.split 3 7 6 6 2 3 11 10 7 6 0 (Route.bc part122) (Route.bc part125))
private theorem part127 : Route 6 7 12 12 14 21 0 :=
  (Route.ab (Route.bc (Route.split 7 12 3 3 7 5 8 13 0 0 14 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part126)))))
private theorem part128 : Route 7 12 12 26 37 0 0 :=
  (Route.split 7 12 6 6 14 12 16 21 0 0 0 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part127)))
private theorem part129 : Route 3 4 6 2 6 5 2 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 3 1 1 5 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part67))))
private theorem part130 : Route 4 6 6 3 12 4 5 :=
  (Route.split 4 6 3 3 1 2 7 5 2 2 5 (Route.bc (Route.ab part89)) (Route.bc (Route.ab part129)))
private theorem part131 : Route 3 6 6 3 9 3 4 :=
  (Route.split 3 6 2 4 1 2 3 6 1 2 4 (Route.bc (Route.ab part67)) (Route.bc part129))
private theorem part132 : Route 3 3 6 3 2 4 1 :=
  (Route.split 3 3 2 4 1 2 1 1 1 3 1 (Route.bc (Route.ab part20)) part123)
private theorem part133 : Route 3 3 6 0 5 5 4 :=
  (Route.split 3 3 3 3 0 0 3 2 2 3 4 (Route.ab part6) part6)
private theorem part134 : Route 3 6 6 3 9 2 5 :=
  (Route.bc (Route.split 3 6 3 3 3 0 4 5 1 4 2 (Route.bc (Route.ab part132)) (Route.bc part133)))
private theorem part135 : Route 6 6 6 6 5 6 9 :=
  (Route.bc (Route.split 6 6 3 3 3 3 3 2 4 5 6 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part134))))
private theorem part136 : Route 6 6 10 9 10 10 6 :=
  (Route.split 6 6 4 6 3 6 5 5 4 6 6 (Route.bc (Route.ab (Route.bc part130))) part135)
private theorem part137 : Route 3 3 5 2 3 3 2 :=
  (Route.split 3 3 2 3 1 1 1 2 1 2 2 (Route.bc (Route.ab part20)) part45)
private theorem part138 : Route 3 5 6 3 6 5 2 :=
  (Route.split 3 5 3 3 1 2 3 3 3 2 2 (Route.bc part63) (Route.bc part137))
private theorem part139 : Route 3 6 10 5 14 4 3 :=
  (Route.split 3 6 5 5 2 3 8 6 2 2 3 (Route.bc part90) (Route.bc part138))
private theorem part140 : Route 6 6 10 10 8 9 6 :=
  (Route.bc (Route.split 6 10 3 3 5 5 4 4 3 3 9 (Route.bc (Route.ab part139)) (Route.bc (Route.ab part139))))
private theorem part141 : Route 6 10 12 19 18 12 0 :=
  (Route.split 6 10 6 6 9 10 10 8 6 6 0 (Route.bc part136) (Route.bc part140))
private theorem part142 : Route 3 3 10 2 7 7 2 :=
  (Route.split 3 3 5 5 1 1 4 3 3 4 2 (Route.ab part63) part63)
private theorem part143 : Route 3 6 10 4 14 5 4 :=
  (Route.bc (Route.split 3 10 3 3 2 2 7 7 2 2 5 (Route.bc part142) (Route.bc part142)))
private theorem part144 : Route 3 10 12 9 28 7 0 :=
  (Route.split 3 10 6 6 4 5 14 14 4 3 0 (Route.bc part143) (Route.bc part139))
private theorem part145 : Route 6 10 12 18 19 14 0 :=
  (Route.ab (Route.bc (Route.split 10 12 3 3 9 9 7 7 0 0 19 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part144)))))
private theorem part146 : Route 10 12 12 37 26 0 0 :=
  (Route.split 10 12 6 6 19 18 12 14 0 0 0 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part145)))
private theorem part147 : Route 12 12 17 63 0 0 0 :=
  (Route.split 12 12 7 10 26 37 0 0 0 0 0 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part146)))
theorem route_12_12_17 : Route 12 12 17 63 0 0 0 := part147
private theorem part148 : Route 3 3 9 2 6 7 2 :=
  (Route.split 3 3 4 5 1 1 3 3 3 4 2 part47 part63)
private theorem part149 : Route 3 6 9 4 12 5 4 :=
  (Route.bc (Route.split 3 9 3 3 2 2 6 6 2 2 5 (Route.bc part148) (Route.bc part148)))
private theorem part150 : Route 6 6 9 8 8 8 9 :=
  (Route.bc (Route.split 6 9 3 3 4 4 3 5 5 4 8 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part149))))
private theorem part151 : Route 6 9 12 16 16 18 0 :=
  (Route.split 6 9 6 6 8 8 8 8 9 9 0 (Route.bc part150) (Route.bc part150))
private theorem part152 : Route 3 5 6 2 6 6 3 :=
  (Route.split 3 5 3 3 1 1 3 3 3 3 3 (Route.bc part63) (Route.bc part63))
private theorem part153 : Route 3 6 9 3 13 5 5 :=
  (Route.split 3 6 4 5 1 2 7 6 2 3 5 (Route.bc part89) (Route.bc part152))
private theorem part154 : Route 6 6 9 7 8 9 10 :=
  (Route.bc (Route.split 6 9 3 3 4 3 3 5 5 5 9 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part153))))
private theorem part155 : Route 3 3 9 3 5 6 1 :=
  (Route.split 3 3 4 5 2 1 2 3 2 4 1 part21 part63)
private theorem part156 : Route 3 6 9 6 10 3 2 :=
  (Route.bc (Route.split 3 9 3 3 3 3 5 5 1 1 3 (Route.bc part155) (Route.bc part155)))
private theorem part157 : Route 6 6 9 9 7 8 7 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 6 5 3 5 2 7 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part156)))))
private theorem part158 : Route 6 9 12 16 16 17 0 :=
  (Route.split 6 9 6 6 7 9 8 8 10 7 0 (Route.bc part154) (Route.bc (Route.ab part157)))
private theorem part159 : Route 9 12 12 32 35 0 0 :=
  (Route.split 9 12 6 6 16 16 18 17 0 0 0 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part158)))
private theorem part160 : Route 3 6 10 6 12 2 3 :=
  (Route.split 3 6 5 5 3 3 6 6 1 1 3 (Route.bc part105) (Route.bc part105))
private theorem part161 : Route 6 6 10 10 7 8 7 :=
  (Route.bc (Route.split 6 10 3 3 6 4 2 5 3 4 8 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part143))))
private theorem part162 : Route 6 6 10 8 10 10 8 :=
  (Route.bc (Route.split 6 10 3 3 4 4 5 5 4 4 10 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part143))))
private theorem part163 : Route 6 10 12 18 17 15 0 :=
  (Route.split 6 10 6 6 10 8 7 10 7 8 0 (Route.bc part161) (Route.bc part162))
private theorem part164 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part86) part50)
private theorem part165 : Route 2 5 6 1 6 5 2 :=
  (Route.split 2 5 3 3 1 0 3 3 2 3 2 (Route.bc part58) (Route.bc part164))
private theorem part166 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part24 part25)
private theorem part167 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part15 part25)
private theorem part168 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 3 1 2 1 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part166))))
private theorem part169 : Route 2 5 6 1 9 5 1 :=
  (Route.split 2 5 2 4 0 1 3 6 2 3 1 (Route.bc (Route.ab part166)) (Route.bc part168))
private theorem part170 : Route 2 6 10 2 15 3 4 :=
  (Route.split 2 6 5 5 1 1 6 9 2 1 4 (Route.bc part165) (Route.bc part169))
private theorem part171 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part25 part35)
private theorem part172 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part24) part72)
private theorem part173 : Route 2 4 6 1 5 4 2 :=
  (Route.bc (Route.split 2 6 2 2 1 0 1 4 1 1 4 (Route.bc part171) (Route.bc part172)))
private theorem part174 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part31)) (Route.bc part35))
private theorem part175 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part50 part174)
private theorem part176 : Route 2 6 6 2 9 2 3 :=
  (Route.bc (Route.split 2 6 3 3 1 1 6 3 1 2 2 (Route.bc part67) (Route.bc part175)))
private theorem part177 : Route 2 6 10 3 14 4 2 :=
  (Route.split 2 6 4 6 1 2 5 9 2 2 2 (Route.bc part173) part176)
private theorem part178 : Route 4 6 10 5 12 7 6 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 3 2 4 3 2 4 12 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part170)))))
private theorem part179 : Route 6 6 10 7 10 10 10 :=
  (Route.bc (Route.split 6 10 2 4 2 5 3 7 4 6 10 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part178))))
private theorem part180 : Route 6 10 12 17 18 17 0 :=
  (Route.split 6 10 6 6 7 10 10 8 10 7 0 (Route.bc part179) (Route.bc (Route.ab part161)))
private theorem part181 : Route 10 12 12 35 32 0 0 :=
  (Route.split 10 12 6 6 18 17 15 17 0 0 0 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part180)))
private theorem part182 : Route 12 12 19 67 0 0 0 :=
  (Route.split 12 12 9 10 32 35 0 0 0 0 0 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part181)))
theorem route_12_12_19 : Route 12 12 19 67 0 0 0 := part182
private theorem part183 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 1 0 1 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part10)))))
private theorem part184 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part183)))
private theorem part185 : Route 2 3 6 1 8 2 1 :=
  (Route.split 2 3 3 3 1 0 3 5 1 1 1 part20 part184)
private theorem part186 : Route 3 4 6 2 4 7 2 :=
  (Route.bc (Route.split 3 6 2 2 1 1 2 2 1 1 7 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part185))))
private theorem part187 : Route 3 6 9 5 10 3 4 :=
  (Route.split 3 6 4 5 2 3 4 6 2 1 4 (Route.bc part186) (Route.bc part105))
private theorem part188 : Route 2 3 9 1 6 4 2 :=
  (Route.split 2 3 4 5 0 1 3 3 2 2 2 part87 part58)
private theorem part189 : Route 3 4 9 2 8 5 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 4 4 2 2 5 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part188))))
private theorem part190 : Route 3 6 9 3 12 4 6 :=
  (Route.bc (Route.split 3 9 2 4 1 2 4 8 2 4 4 (Route.bc (Route.ab part188)) (Route.bc part189)))
private theorem part191 : Route 6 6 9 8 7 7 10 :=
  (Route.bc (Route.split 6 9 3 3 5 3 3 4 4 6 7 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part190))))
private theorem part192 : Route 6 9 12 15 16 20 0 :=
  (Route.split 6 9 6 6 7 8 9 7 10 10 0 (Route.bc (Route.ab part154)) (Route.bc part191))
private theorem part193 : Route 3 9 12 8 23 9 0 :=
  (Route.split 3 9 6 6 5 3 10 13 4 5 0 (Route.bc part187) (Route.bc part153))
private theorem part194 : Route 6 9 12 16 15 18 0 :=
  (Route.ab (Route.bc (Route.split 9 12 3 3 8 8 9 9 0 0 15 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part193)))))
private theorem part195 : Route 9 12 12 31 38 0 0 :=
  (Route.split 9 12 6 6 15 16 20 18 0 0 0 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part194)))
private theorem part196 : Route 3 3 6 3 3 3 1 :=
  (Route.split 3 3 2 4 1 2 1 2 1 2 1 (Route.bc (Route.ab part20)) part21)
private theorem part197 : Route 3 3 6 0 4 6 4 :=
  (Route.split 3 3 3 3 0 0 2 2 3 3 4 part6 part6)
private theorem part198 : Route 3 6 6 3 7 3 5 :=
  (Route.bc (Route.split 3 6 3 3 3 0 3 4 1 4 3 (Route.bc part196) (Route.bc part197)))
private theorem part199 : Route 3 6 11 6 13 5 2 :=
  (Route.split 3 6 5 6 3 3 6 7 2 3 2 (Route.bc part138) part198)
private theorem part200 : Route 3 6 11 3 16 5 6 :=
  (Route.split 3 6 4 7 0 3 8 8 2 3 6 (Route.bc part104) part42)
private theorem part201 : Route 6 6 11 9 10 10 8 :=
  (Route.bc (Route.split 6 11 3 3 6 3 5 5 2 6 10 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part200))))
private theorem part202 : Route 1 3 3 0 2 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 0 0 2 1 1 1 (Route.bc part9) (Route.bc part10)))
private theorem part203 : Route 1 3 5 0 4 1 2 :=
  (Route.split 1 3 2 3 0 0 2 2 0 1 2 (Route.bc part3) part202)
private theorem part204 : Route 3 3 5 1 3 3 4 :=
  (Route.bc (Route.split 3 5 1 2 0 1 1 2 2 2 3 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part58))))
private theorem part205 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part7) part7)
private theorem part206 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part205)
private theorem part207 : Route 1 3 3 0 3 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 0 1 2 1 1 1 (Route.bc part206) (Route.bc part10)))
private theorem part208 : Route 3 3 3 1 2 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 1 1 2 2 2 (Route.bc (Route.ab part207)) (Route.bc (Route.ab part17))))
private theorem part209 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part17))))
private theorem part210 : Route 3 3 6 2 3 4 3 :=
  (Route.split 3 3 3 3 1 1 2 1 2 2 3 part208 part209)
private theorem part211 : Route 3 3 11 3 6 7 2 :=
  (Route.split 3 3 5 6 1 2 3 3 3 4 2 part204 part210)
private theorem part212 : Route 3 3 6 1 4 5 3 :=
  (Route.split 3 3 3 3 1 0 2 2 2 3 3 part45 part6)
private theorem part213 : Route 3 3 11 2 8 8 2 :=
  (Route.split 3 3 5 6 1 1 4 4 3 5 2 (Route.ab part63) part212)
private theorem part214 : Route 3 6 11 5 14 5 4 :=
  (Route.bc (Route.split 3 11 3 3 3 2 6 8 2 2 5 (Route.bc part211) (Route.bc part213)))
private theorem part215 : Route 3 5 6 2 7 7 2 :=
  (Route.split 3 5 3 3 1 1 3 4 4 3 2 (Route.bc part204) (Route.bc (Route.ab part63)))
private theorem part216 : Route 2 3 6 2 3 2 1 :=
  (Route.split 2 3 3 3 1 1 3 0 0 2 1 part68 part174)
private theorem part217 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part50)))
private theorem part218 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part31) (Route.bc part31))
private theorem part219 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100))))
private theorem part220 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part219)) (Route.bc part16))
private theorem part221 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part218)) (Route.bc (Route.ab part220))))
private theorem part222 : Route 3 4 6 1 5 4 5 :=
  (Route.split 3 4 3 3 0 1 2 3 3 1 5 (Route.bc part217) (Route.bc part221))
private theorem part223 : Route 3 6 6 3 7 2 6 :=
  (Route.bc (Route.split 3 6 2 4 2 1 2 5 1 5 2 (Route.bc (Route.ab part216)) (Route.bc part222)))
private theorem part224 : Route 3 6 11 5 14 4 4 :=
  (Route.split 3 6 5 6 2 3 7 7 2 2 4 (Route.bc part215) part223)
private theorem part225 : Route 6 6 11 10 9 9 8 :=
  (Route.bc (Route.split 6 11 3 3 5 5 5 4 4 4 9 (Route.bc (Route.ab part214)) (Route.bc (Route.ab part224))))
private theorem part226 : Route 6 11 12 19 19 16 0 :=
  (Route.split 6 11 6 6 9 10 10 9 8 8 0 (Route.bc part201) (Route.bc part225))
private theorem part227 : Route 3 6 11 6 13 3 3 :=
  (Route.split 3 6 5 6 3 3 6 7 1 2 3 (Route.bc part105) part223)
private theorem part228 : Route 6 6 11 9 8 10 9 :=
  (Route.bc (Route.split 6 11 3 3 6 3 3 5 3 6 10 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part200))))
private theorem part229 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part68)) part6)
private theorem part230 : Route 3 3 5 0 4 6 3 :=
  (Route.split 3 3 2 3 0 0 2 2 2 4 3 (Route.bc (Route.ab part5)) (Route.bc part6))
private theorem part231 : Route 3 5 6 1 6 6 5 :=
  (Route.split 3 5 3 3 1 0 2 4 3 3 5 (Route.bc part229) (Route.bc part230))
private theorem part232 : Route 3 6 11 4 15 8 3 :=
  (Route.split 3 6 5 6 1 3 6 9 5 3 3 (Route.bc part231) part131)
private theorem part233 : Route 6 6 11 10 9 11 6 :=
  (Route.ab (Route.bc (Route.split 6 11 3 3 6 4 3 8 3 3 9 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part232)))))
private theorem part234 : Route 6 11 12 19 19 15 0 :=
  (Route.split 6 11 6 6 9 10 8 11 9 6 0 (Route.bc part228) (Route.bc (Route.ab part233)))
private theorem part235 : Route 11 12 12 38 31 0 0 :=
  (Route.split 11 12 6 6 19 19 16 15 0 0 0 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part234)))
private theorem part236 : Route 12 12 20 69 0 0 0 :=
  (Route.split 12 12 9 11 31 38 0 0 0 0 0 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part235)))
theorem route_12_12_20 : Route 12 12 20 69 0 0 0 := part236
private theorem part237 : Route 5 6 6 5 12 4 4 :=
  (Route.split 5 6 3 3 3 2 5 7 2 2 4 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part215)))
private theorem part238 : Route 5 6 6 4 14 4 5 :=
  (Route.split 5 6 3 3 2 2 7 7 2 2 5 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part215)))
private theorem part239 : Route 5 6 12 9 26 8 0 :=
  (Route.split 5 6 6 6 5 4 12 14 4 4 0 part237 part238)
private theorem part240 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part12 part7)
private theorem part241 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part240)
private theorem part242 : Route 1 2 3 1 3 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 1 0 0 0 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part241))))
private theorem part243 : Route 1 3 3 1 5 0 0 :=
  (Route.split 1 3 1 2 0 1 2 3 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part242))
private theorem part244 : Route 2 3 3 1 5 0 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 0 1 5 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part101)))))
private theorem part245 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part102)))
private theorem part246 : Route 3 3 5 1 1 3 5 :=
  (Route.split 3 3 2 3 1 0 0 1 1 2 5 (Route.bc (Route.ab part244)) part245)
private theorem part247 : Route 3 5 6 2 5 8 2 :=
  (Route.split 3 5 3 3 1 1 1 4 5 3 2 (Route.bc part246) (Route.bc (Route.ab part63)))
private theorem part248 : Route 3 5 12 4 13 14 0 :=
  (Route.split 3 5 6 6 2 2 5 8 8 6 0 part247 part90)
private theorem part249 : Route 5 6 12 8 28 9 0 :=
  (Route.bc (Route.split 5 12 3 3 4 4 14 14 0 0 9 (Route.bc (Route.ab part248)) (Route.bc (Route.ab part248))))
private theorem part250 : Route 5 12 12 17 54 0 0 :=
  (Route.split 5 12 6 6 9 8 26 28 0 0 0 (Route.bc part239) (Route.bc part249))
private theorem part251 : Route 10 12 12 34 37 0 0 :=
  (Route.ab (Route.bc (Route.split 12 12 5 5 17 17 0 0 0 0 37 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part250)))))
private theorem part252 : Route 2 2 3 2 0 1 0 :=
  (Route.bc (Route.split 2 3 1 1 1 1 0 0 0 0 1 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34))))
private theorem part253 : Route 2 3 3 3 0 0 0 :=
  (Route.split 2 3 1 2 1 2 0 0 0 0 0 (Route.bc (Route.ab part34)) (Route.bc part252))
private theorem part254 : Route 3 3 4 3 1 3 0 :=
  (Route.split 3 3 2 2 0 3 1 0 3 0 0 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part253)))
private theorem part255 : Route 3 3 6 3 2 6 0 :=
  (Route.split 3 3 2 4 0 3 1 1 3 3 0 (Route.bc (Route.ab part50)) part254)
private theorem part256 : Route 3 3 6 0 5 7 3 :=
  (Route.split 3 3 3 3 0 0 2 3 4 3 3 (Route.bc part6) part51)
private theorem part257 : Route 3 3 12 3 7 13 0 :=
  (Route.split 3 3 6 6 3 0 2 5 6 7 0 part255 part256)
private theorem part258 : Route 3 6 12 6 26 4 0 :=
  (Route.bc (Route.split 3 12 3 3 3 3 13 13 0 0 4 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part257))))
private theorem part259 : Route 3 3 3 1 0 2 5 :=
  (Route.split 3 3 1 2 0 1 0 0 1 1 5 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part244)))
private theorem part260 : Route 3 3 6 1 4 11 0 :=
  (Route.split 3 3 3 3 1 0 2 2 5 6 0 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part245)))
private theorem part261 : Route 3 3 6 0 5 11 1 :=
  (Route.split 3 3 3 3 0 0 2 3 6 5 1 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part114)))
private theorem part262 : Route 3 3 12 1 9 22 0 :=
  (Route.split 3 3 6 6 1 0 4 5 11 11 0 part260 part261)
private theorem part263 : Route 3 6 12 4 35 6 0 :=
  (Route.bc (Route.split 3 12 3 3 1 3 22 13 0 0 6 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part257))))
private theorem part264 : Route 3 12 12 10 61 0 0 :=
  (Route.split 3 12 6 6 6 4 26 35 0 0 0 (Route.bc part258) (Route.bc part263))
private theorem part265 : Route 6 12 12 20 51 0 0 :=
  (Route.ab (Route.bc (Route.split 12 12 3 3 10 10 0 0 0 0 51 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part264)))))
private theorem part266 : Route 11 12 12 37 34 0 0 :=
  (Route.ab (Route.bc (Route.split 12 12 5 6 17 20 0 0 0 0 34 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part265)))))
private theorem part267 : Route 12 12 21 71 0 0 0 :=
  (Route.split 12 12 10 11 34 37 0 0 0 0 0 (Route.bc (Route.ab part251)) (Route.bc (Route.ab part266)))
theorem route_12_12_21 : Route 12 12 21 71 0 0 0 := part267
private theorem part268 : Route 3 3 6 0 6 8 2 :=
  (Route.split 3 3 3 3 0 0 3 3 4 4 2 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6)))
private theorem part269 : Route 3 6 6 3 11 3 3 :=
  (Route.split 3 6 3 3 0 3 8 3 2 1 3 (Route.bc (Route.ab part268)) (Route.bc part196))
private theorem part270 : Route 4 6 6 4 10 4 4 :=
  (Route.split 4 6 3 3 2 2 5 5 2 2 4 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part129)))
private theorem part271 : Route 6 6 7 7 7 7 7 :=
  (Route.split 6 6 3 4 3 4 3 4 3 4 7 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part270)))
private theorem part272 : Route 2 6 6 2 12 2 2 :=
  (Route.split 2 6 3 3 1 1 6 6 1 1 2 (Route.bc part67) (Route.bc part67))
private theorem part273 : Route 2 3 6 1 5 4 1 :=
  (Route.split 2 3 3 3 0 1 3 2 2 2 1 part5 (Route.bc part17))
private theorem part274 : Route 2 3 6 0 8 5 1 :=
  (Route.split 2 3 3 3 0 0 3 5 3 2 1 (Route.bc part50) (Route.bc part184))
private theorem part275 : Route 2 6 6 1 13 2 4 :=
  (Route.split 2 6 3 3 1 0 5 8 1 1 4 (Route.bc part273) (Route.bc part274))
private theorem part276 : Route 4 6 6 3 11 4 6 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 2 1 2 2 2 4 11 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part275)))))
private theorem part277 : Route 6 6 8 7 8 10 7 :=
  (Route.split 6 6 4 4 3 4 4 4 6 4 7 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part270)))
private theorem part278 : Route 6 6 15 14 15 17 0 :=
  (Route.split 6 6 7 8 7 7 7 8 7 10 0 part271 part277)
private theorem part279 : Route 3 3 4 0 4 4 3 :=
  (Route.split 3 3 2 2 0 0 2 2 2 2 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))
private theorem part280 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25)))
private theorem part281 : Route 3 4 4 1 5 3 3 :=
  (Route.split 3 4 2 2 0 1 4 1 1 2 3 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part37)))
private theorem part282 : Route 3 4 7 1 9 6 3 :=
  (Route.split 3 4 3 4 0 1 4 5 3 3 3 (Route.bc part279) part281)
private theorem part283 : Route 3 7 7 3 13 4 5 :=
  (Route.bc (Route.split 3 7 3 4 2 1 4 9 2 3 4 (Route.bc part22) (Route.bc part282)))
private theorem part284 : Route 3 7 8 5 12 4 3 :=
  (Route.split 3 7 3 5 2 3 3 9 2 2 3 (Route.bc part124) (Route.bc part80))
private theorem part285 : Route 3 7 15 8 25 8 0 :=
  (Route.split 3 7 7 8 3 5 13 12 4 4 0 part283 part284)
private theorem part286 : Route 2 3 4 0 4 3 2 :=
  (Route.split 2 3 2 2 0 0 1 3 2 1 2 (Route.bc part25) (Route.bc (Route.ab part183)))
private theorem part287 : Route 3 4 4 1 4 3 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 3 1 2 2 3 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part37))))
private theorem part288 : Route 3 4 7 2 7 5 3 :=
  (Route.split 3 4 3 4 1 1 3 4 2 3 3 (Route.bc part18) part287)
private theorem part289 : Route 3 7 7 4 11 3 5 :=
  (Route.bc (Route.split 3 7 3 4 2 2 4 7 2 3 3 (Route.bc part22) (Route.bc part288)))
private theorem part290 : Route 2 3 4 1 4 2 1 :=
  (Route.split 2 3 2 2 0 1 3 1 1 1 1 (Route.bc (Route.ab part183)) (Route.bc part16))
private theorem part291 : Route 3 4 4 2 4 2 3 :=
  (Route.split 3 4 2 2 1 1 2 2 1 1 3 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part290)))
private theorem part292 : Route 3 4 7 3 7 6 1 :=
  (Route.split 3 4 3 4 1 2 3 4 3 3 1 (Route.bc part47) (Route.bc part291))
private theorem part293 : Route 2 3 7 1 8 3 1 :=
  (Route.split 2 3 3 4 0 1 3 5 2 1 1 part5 part220)
private theorem part294 : Route 3 4 7 2 6 7 2 :=
  (Route.bc (Route.split 3 7 2 2 1 1 3 3 1 1 7 (Route.bc (Route.ab part293)) (Route.bc (Route.ab part293))))
private theorem part295 : Route 3 7 8 5 13 3 4 :=
  (Route.split 3 7 4 4 3 2 7 6 1 2 4 (Route.bc part292) (Route.bc part294))
private theorem part296 : Route 3 7 15 9 24 6 0 :=
  (Route.split 3 7 7 8 4 5 11 13 3 3 0 part289 part295)
private theorem part297 : Route 6 7 15 17 16 14 0 :=
  (Route.ab (Route.bc (Route.split 7 15 3 3 8 9 8 6 0 0 16 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part296)))))
private theorem part298 : Route 6 13 15 31 31 0 0 :=
  (Route.bc (Route.split 6 15 6 7 14 17 15 16 0 0 0 (Route.bc part278) (Route.bc part297)))
private theorem part299 : Route 12 13 15 62 0 0 0 :=
  (Route.ab (Route.bc (Route.split 13 15 6 6 31 31 0 0 0 0 0 (Route.bc (Route.ab part298)) (Route.bc (Route.ab part298)))))
theorem route_12_13_15 : Route 12 13 15 62 0 0 0 := part299
private theorem part300 : Route 3 4 6 2 5 6 2 :=
  (Route.split 3 4 3 3 1 1 1 4 4 2 2 (Route.bc part92) (Route.bc (Route.ab part18)))
private theorem part301 : Route 3 6 9 4 13 4 4 :=
  (Route.split 3 6 4 5 2 2 5 8 2 2 4 (Route.bc part300) (Route.bc part90))
private theorem part302 : Route 3 6 9 4 14 4 4 :=
  (Route.bc (Route.split 3 9 3 3 2 2 7 7 2 2 4 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part148))))
private theorem part303 : Route 3 6 18 8 27 8 0 :=
  (Route.split 3 6 9 9 4 4 13 14 4 4 0 part301 part302)
private theorem part304 : Route 3 6 18 8 26 8 0 :=
  (Route.split 3 6 9 9 4 4 13 13 4 4 0 part301 part301)
private theorem part305 : Route 3 12 18 16 53 0 0 :=
  (Route.bc (Route.split 3 18 6 6 8 8 27 26 0 0 0 (Route.bc part303) (Route.bc part304)))
private theorem part306 : Route 6 12 18 32 37 0 0 :=
  (Route.ab (Route.bc (Route.split 12 18 3 3 16 16 0 0 0 0 37 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part305)))))
private theorem part307 : Route 2 3 5 1 4 2 2 :=
  (Route.split 2 3 2 3 0 1 2 2 1 1 2 (Route.bc part183) part17)
private theorem part308 : Route 3 4 5 2 5 3 3 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 3 2 1 3 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part62))))
private theorem part309 : Route 3 5 7 3 8 6 2 :=
  (Route.split 3 5 3 4 1 2 3 5 3 3 2 (Route.bc part63) (Route.bc part308))
private theorem part310 : Route 3 7 9 5 14 4 4 :=
  (Route.split 3 7 4 5 2 3 6 8 2 2 4 (Route.bc part294) (Route.bc part309))
private theorem part311 : Route 6 7 9 10 9 8 8 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 5 5 4 4 4 4 9 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part310)))))
private theorem part312 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part25) part5)
private theorem part313 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 4 2 2 2 3 (Route.bc (Route.ab part312)) (Route.bc (Route.ab part58))))
private theorem part314 : Route 4 5 6 2 6 8 5 :=
  (Route.split 4 5 3 3 1 1 3 3 4 4 5 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part313)))
private theorem part315 : Route 4 6 9 5 11 7 5 :=
  (Route.split 4 6 4 5 3 2 5 6 2 5 5 (Route.bc part77) (Route.bc part314))
private theorem part316 : Route 6 7 9 9 10 7 10 :=
  (Route.bc (Route.split 6 9 3 4 4 5 3 7 5 5 7 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part315))))
private theorem part317 : Route 7 9 12 19 15 18 0 :=
  (Route.split 7 9 6 6 10 9 8 7 8 10 0 (Route.bc (Route.ab part311)) (Route.bc (Route.ab part316)))
private theorem part318 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part25) (Route.bc (Route.ab part219)))
private theorem part319 : Route 3 4 5 2 3 4 3 :=
  (Route.split 3 4 2 3 0 2 2 1 2 2 3 (Route.bc (Route.ab part318)) (Route.bc part123))
private theorem part320 : Route 3 4 9 3 7 7 2 :=
  (Route.split 3 4 4 5 1 2 4 3 3 4 2 part287 part319)
private theorem part321 : Route 4 6 9 5 12 5 6 :=
  (Route.bc (Route.split 4 9 3 3 2 3 5 7 4 2 5 (Route.bc (Route.ab part189)) (Route.bc (Route.ab part320))))
private theorem part322 : Route 6 7 9 9 9 8 10 :=
  (Route.bc (Route.split 6 9 3 4 4 5 4 5 4 6 8 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part321))))
private theorem part323 : Route 4 6 7 4 14 4 4 :=
  (Route.bc (Route.split 4 7 3 3 2 2 7 7 2 2 4 (Route.bc (Route.ab part294)) (Route.bc (Route.ab part294))))
private theorem part324 : Route 3 4 5 1 5 5 3 :=
  (Route.split 3 4 2 3 1 0 1 4 2 3 3 (Route.bc (Route.ab part37)) (Route.bc part279))
private theorem part325 : Route 4 5 6 3 7 7 3 :=
  (Route.split 4 5 3 3 1 2 5 2 3 4 3 (Route.bc (Route.ab part324)) (Route.bc (Route.ab part59)))
private theorem part326 : Route 5 6 7 5 13 5 5 :=
  (Route.split 5 6 3 4 2 3 6 7 2 3 5 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part325)))
private theorem part327 : Route 6 7 9 9 9 9 9 :=
  (Route.split 6 7 4 5 4 5 4 5 4 5 9 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part326)))
private theorem part328 : Route 7 9 12 18 17 19 0 :=
  (Route.split 7 9 6 6 9 9 8 9 10 9 0 (Route.bc (Route.ab part322)) (Route.bc (Route.ab part327)))
private theorem part329 : Route 7 12 18 37 32 0 0 :=
  (Route.split 7 12 9 9 19 18 15 17 0 0 0 (Route.bc part317) (Route.bc part328))
private theorem part330 : Route 12 13 18 69 0 0 0 :=
  (Route.bc (Route.split 12 18 6 7 32 37 0 0 0 0 0 (Route.bc (Route.ab part306)) (Route.bc (Route.ab part329))))
theorem route_12_13_18 : Route 12 13 18 69 0 0 0 := part330
private theorem part331 : Route 6 6 9 8 8 9 8 :=
  (Route.bc (Route.split 6 9 3 3 4 4 4 4 4 4 9 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part301))))
private theorem part332 : Route 6 9 13 17 17 18 0 :=
  (Route.split 6 9 6 7 8 9 8 9 8 10 0 (Route.bc part331) (Route.bc part322))
private theorem part333 : Route 1 2 3 0 3 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 2 1 0 1 (Route.bc part206) (Route.bc (Route.ab part2))))
private theorem part334 : Route 1 3 3 0 5 1 1 :=
  (Route.split 1 3 1 2 0 0 2 3 0 1 1 (Route.bc (Route.ab part2)) (Route.bc part333))
private theorem part335 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part7 (Route.ab part240))
private theorem part336 : Route 1 2 3 1 3 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 2 0 0 1 (Route.bc part335) (Route.bc part116)))
private theorem part337 : Route 1 3 3 1 4 0 1 :=
  (Route.split 1 3 1 2 0 1 1 3 0 0 1 (Route.bc part2) (Route.bc part336))
private theorem part338 : Route 2 3 3 1 4 1 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 1 0 1 1 4 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part337)))))
private theorem part339 : Route 3 3 4 1 3 3 4 :=
  (Route.split 3 3 2 2 1 0 1 2 2 1 4 (Route.bc (Route.ab part338)) (Route.bc (Route.ab (Route.bc part184))))
private theorem part340 : Route 3 3 9 2 6 6 3 :=
  (Route.split 3 3 4 5 1 1 3 3 3 3 3 part339 part204)
private theorem part341 : Route 3 6 9 4 13 4 5 :=
  (Route.bc (Route.split 3 9 3 3 2 2 7 6 2 3 4 (Route.bc (Route.ab part148)) (Route.bc part340)))
private theorem part342 : Route 6 6 9 8 8 9 9 :=
  (Route.bc (Route.split 6 9 3 3 4 4 4 4 4 5 9 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part341))))
private theorem part343 : Route 6 9 13 17 17 19 0 :=
  (Route.split 6 9 6 7 8 9 8 9 9 10 0 (Route.bc part342) (Route.bc part322))
private theorem part344 : Route 9 12 13 34 37 0 0 :=
  (Route.bc (Route.split 9 13 6 6 17 17 18 19 0 0 0 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part343))))
private theorem part345 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part220)) (Route.bc part217))
private theorem part346 : Route 3 4 10 3 7 6 3 :=
  (Route.split 3 4 5 5 2 1 4 3 2 4 3 part59 part345)
private theorem part347 : Route 3 7 10 5 14 4 5 :=
  (Route.bc (Route.split 3 10 3 4 2 3 7 7 2 3 4 (Route.bc part142) (Route.bc part346)))
private theorem part348 : Route 3 10 13 9 28 9 0 :=
  (Route.split 3 10 6 7 4 5 14 14 4 5 0 (Route.bc part143) (Route.bc part347))
private theorem part349 : Route 6 10 13 18 19 18 0 :=
  (Route.ab (Route.bc (Route.split 10 13 3 3 9 9 9 9 0 0 19 (Route.bc (Route.ab part348)) (Route.bc (Route.ab part348)))))
private theorem part350 : Route 3 6 10 5 12 5 3 :=
  (Route.split 3 6 5 5 2 3 6 6 3 2 3 (Route.bc part152) (Route.bc part138))
private theorem part351 : Route 3 6 7 3 9 6 3 :=
  (Route.bc (Route.split 3 7 2 4 1 2 3 6 1 2 6 (Route.bc (Route.ab part293)) (Route.bc part294)))
private theorem part352 : Route 3 7 10 5 15 5 4 :=
  (Route.split 3 7 4 6 2 3 6 9 2 3 4 (Route.bc part294) (Route.bc part351))
private theorem part353 : Route 3 10 13 10 27 7 0 :=
  (Route.split 3 10 6 7 5 5 12 15 3 4 0 (Route.bc part350) (Route.bc part352))
private theorem part354 : Route 6 10 13 19 18 16 0 :=
  (Route.ab (Route.bc (Route.split 10 13 3 3 10 9 7 9 0 0 18 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part348)))))
private theorem part355 : Route 10 12 13 37 34 0 0 :=
  (Route.bc (Route.split 10 13 6 6 18 19 18 16 0 0 0 (Route.bc (Route.ab part349)) (Route.bc (Route.ab part354))))
private theorem part356 : Route 12 13 19 71 0 0 0 :=
  (Route.split 12 13 9 10 34 37 0 0 0 0 0 (Route.bc (Route.ab part344)) (Route.bc (Route.ab part355)))
theorem route_12_13_19 : Route 12 13 19 71 0 0 0 := part356
private theorem part357 : Route 3 3 10 2 6 8 2 :=
  (Route.split 3 3 5 5 1 1 3 3 4 4 2 part63 part63)
private theorem part358 : Route 3 3 6 1 3 4 4 :=
  (Route.split 3 3 3 3 0 1 1 2 3 1 4 part114 (Route.ab part209))
private theorem part359 : Route 3 3 10 2 5 6 3 :=
  (Route.split 3 3 4 6 1 1 1 4 3 3 3 part92 (Route.ab part358))
private theorem part360 : Route 3 6 10 4 13 4 5 :=
  (Route.bc (Route.split 3 10 3 3 2 2 8 5 2 3 4 (Route.bc (Route.ab part357)) (Route.bc part359)))
private theorem part361 : Route 3 6 10 4 16 4 4 :=
  (Route.split 3 6 5 5 2 2 8 8 2 2 4 (Route.bc part90) (Route.bc part90))
private theorem part362 : Route 3 10 12 8 29 9 0 :=
  (Route.split 3 10 6 6 4 4 13 16 5 4 0 (Route.bc part360) (Route.bc part361))
private theorem part363 : Route 2 3 3 1 4 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 1 0 1 4 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part334)))))
private theorem part364 : Route 3 3 5 2 3 3 3 :=
  (Route.split 3 3 2 3 1 1 1 2 1 2 3 (Route.bc (Route.ab part363)) part208)
private theorem part365 : Route 3 3 10 3 6 6 2 :=
  (Route.split 3 3 5 5 1 2 3 3 3 3 2 part204 part364)
private theorem part366 : Route 3 6 10 5 13 4 4 :=
  (Route.bc (Route.split 3 10 3 3 3 2 6 7 2 2 4 (Route.bc part365) (Route.bc part142)))
private theorem part367 : Route 3 10 12 9 27 8 0 :=
  (Route.split 3 10 6 6 4 5 14 13 4 4 0 (Route.bc part143) (Route.bc part366))
private theorem part368 : Route 3 12 20 17 56 0 0 :=
  (Route.split 3 12 10 10 8 9 29 27 0 0 0 (Route.bc part362) (Route.bc part367))
private theorem part369 : Route 6 12 20 34 39 0 0 :=
  (Route.ab (Route.bc (Route.split 12 20 3 3 17 17 0 0 0 0 39 (Route.bc (Route.ab part368)) (Route.bc (Route.ab part368)))))
private theorem part370 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part24 part24)
private theorem part371 : Route 2 4 4 1 4 1 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 2 2 2 1 1 (Route.bc part370) (Route.bc (Route.ab part71))))
private theorem part372 : Route 2 4 7 1 7 6 1 :=
  (Route.split 2 4 3 4 0 1 3 4 3 3 1 (Route.bc part87) (Route.bc part371))
private theorem part373 : Route 4 5 7 3 13 5 3 :=
  (Route.bc (Route.split 4 7 2 3 1 2 6 7 1 2 5 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part294))))
private theorem part374 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 0 1 0 1 3 2 1 part86 part71)
private theorem part375 : Route 2 5 7 2 6 4 2 :=
  (Route.bc (Route.split 2 7 2 3 1 1 1 5 1 1 4 (Route.bc part374) (Route.bc part27)))
private theorem part376 : Route 3 5 7 2 6 8 3 :=
  (Route.split 3 5 3 4 1 1 3 3 3 5 3 (Route.bc part63) (Route.bc part345))
private theorem part377 : Route 5 5 7 4 4 12 5 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 2 2 4 8 2 3 4 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part376)))))
private theorem part378 : Route 5 7 9 7 9 8 9 :=
  (Route.split 5 7 4 5 3 4 5 4 3 5 9 (Route.bc (Route.ab part373)) (Route.bc part377))
private theorem part379 : Route 3 4 5 2 9 2 1 :=
  (Route.split 3 4 2 3 1 1 3 6 1 1 1 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part33)))
private theorem part380 : Route 3 5 7 3 13 4 1 :=
  (Route.split 3 5 3 4 1 2 4 9 3 1 1 (Route.bc (Route.ab part63)) (Route.bc part379))
private theorem part381 : Route 5 7 7 6 9 4 10 :=
  (Route.split 5 7 3 4 3 3 4 5 1 3 10 (Route.bc (Route.ab part380)) (Route.bc (Route.ab part373)))
private theorem part382 : Route 5 7 11 9 14 7 7 :=
  (Route.split 5 7 4 7 3 6 5 9 3 4 7 (Route.bc (Route.ab part373)) part381)
private theorem part383 : Route 5 7 20 16 23 15 0 :=
  (Route.split 5 7 9 11 7 9 9 14 8 7 0 part378 part382)
private theorem part384 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part385 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part384 part1)
private theorem part386 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part385) (Route.bc part385)))
private theorem part387 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part74))))
private theorem part388 : Route 2 4 7 1 13 3 1 :=
  (Route.split 2 4 3 4 0 1 7 6 1 2 1 (Route.bc part387) (Route.bc part75))
private theorem part389 : Route 2 7 7 2 21 2 2 :=
  (Route.split 2 7 3 4 1 1 8 13 1 1 2 (Route.bc part293) (Route.bc part388))
private theorem part390 : Route 3 3 7 1 6 9 1 :=
  (Route.split 3 3 3 4 0 1 3 3 4 5 1 (Route.bc (Route.ab part6)) part221)
private theorem part391 : Route 3 4 7 2 11 5 1 :=
  (Route.split 3 4 3 4 1 1 6 5 1 4 1 (Route.bc (Route.ab part33)) (Route.bc part88))
private theorem part392 : Route 3 7 7 3 20 2 4 :=
  (Route.split 3 7 3 4 1 2 9 11 1 1 4 (Route.bc (Route.ab part390)) (Route.bc part391))
private theorem part393 : Route 5 7 7 5 18 4 6 :=
  (Route.ab (Route.bc (Route.split 7 7 2 3 2 3 2 2 2 4 18 (Route.bc (Route.ab part389)) (Route.bc (Route.ab part392)))))
private theorem part394 : Route 7 7 10 10 8 12 13 :=
  (Route.split 7 7 5 5 5 5 4 4 6 6 13 (Route.bc (Route.ab part393)) (Route.bc (Route.ab part393)))
private theorem part395 : Route 3 3 4 1 2 5 2 :=
  (Route.split 3 3 2 2 1 0 1 1 2 3 2 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part50)))
private theorem part396 : Route 3 4 5 2 3 3 4 :=
  (Route.split 3 4 2 3 1 1 1 2 1 2 4 (Route.bc (Route.ab part220)) (Route.bc part395))
private theorem part397 : Route 3 5 7 3 6 7 2 :=
  (Route.split 3 5 3 4 1 2 3 3 3 4 2 (Route.bc part63) (Route.bc part396))
private theorem part398 : Route 3 5 7 3 8 7 1 :=
  (Route.split 3 5 3 4 1 2 4 4 3 4 1 (Route.bc (Route.ab part63)) (Route.bc part59))
private theorem part399 : Route 3 7 10 6 14 3 4 :=
  (Route.split 3 7 5 5 3 3 6 8 2 1 4 (Route.bc part397) (Route.bc part398))
private theorem part400 : Route 3 4 10 3 9 7 2 :=
  (Route.split 3 4 5 5 1 2 6 3 3 4 2 part313 part319)
private theorem part401 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part24 part16)
private theorem part402 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part166) (Route.bc part401)))
private theorem part403 : Route 4 4 5 2 3 4 6 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 2 2 3 3 3 (Route.bc (Route.ab part402)) (Route.bc (Route.ab part402)))))
private theorem part404 : Route 4 4 10 4 6 8 4 :=
  (Route.split 4 4 5 5 2 2 3 3 4 4 4 part403 part403)
private theorem part405 : Route 4 7 10 7 13 5 6 :=
  (Route.bc (Route.split 4 10 3 4 3 4 7 6 2 4 5 (Route.bc (Route.ab part400)) (Route.bc part404)))
private theorem part406 : Route 7 7 10 13 7 8 10 :=
  (Route.ab (Route.bc (Route.split 7 10 3 4 6 7 3 5 4 6 7 (Route.bc (Route.ab part399)) (Route.bc (Route.ab part405)))))
private theorem part407 : Route 7 7 20 23 16 19 0 :=
  (Route.split 7 7 10 10 10 13 8 8 12 7 0 part394 (Route.ab part406))
private theorem part408 : Route 7 12 20 39 34 0 0 :=
  (Route.bc (Route.split 7 20 5 7 16 23 15 19 0 0 0 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part407))))
private theorem part409 : Route 12 13 20 73 0 0 0 :=
  (Route.bc (Route.split 12 20 6 7 34 39 0 0 0 0 0 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part408))))
theorem route_12_13_20 : Route 12 13 20 73 0 0 0 := part409
private theorem part410 : Route 3 4 5 1 5 4 4 :=
  (Route.split 3 4 2 3 0 1 2 3 2 2 4 (Route.bc (Route.ab part318)) (Route.bc part18))
private theorem part411 : Route 4 5 6 3 6 8 3 :=
  (Route.split 4 5 3 3 2 1 2 4 4 4 3 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part410)))
private theorem part412 : Route 5 6 7 5 15 5 4 :=
  (Route.split 5 6 3 4 2 3 7 8 2 3 4 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part411)))
private theorem part413 : Route 5 6 13 9 29 9 0 :=
  (Route.split 5 6 6 7 4 5 14 15 4 5 0 part238 part412)
private theorem part414 : Route 3 3 5 0 5 5 3 :=
  (Route.split 3 3 2 3 0 0 2 3 2 3 3 (Route.bc (Route.ab part5)) part51)
private theorem part415 : Route 3 5 6 1 8 6 4 :=
  (Route.split 3 5 3 3 1 0 3 5 3 3 4 (Route.bc part63) (Route.bc part414))
private theorem part416 : Route 5 6 6 4 12 5 5 :=
  (Route.split 5 6 3 3 1 3 6 6 4 1 5 (Route.bc (Route.ab part415)) (Route.bc (Route.ab part105)))
private theorem part417 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part384)
private theorem part418 : Route 1 2 3 0 4 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 3 1 0 1 0 (Route.bc (Route.ab part417)) (Route.bc (Route.ab part9))))
private theorem part419 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part418))))
private theorem part420 : Route 2 3 3 0 2 1 4 :=
  (Route.split 2 3 1 2 0 0 1 1 0 1 4 (Route.bc (Route.ab part100)) (Route.bc part419))
private theorem part421 : Route 2 3 5 0 4 1 4 :=
  (Route.split 2 3 2 3 0 0 2 2 0 1 4 (Route.bc part219) part420)
private theorem part422 : Route 3 4 5 1 3 3 6 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 2 4 2 3 (Route.bc (Route.ab part421)) (Route.bc (Route.ab part58))))
private theorem part423 : Route 3 5 7 2 7 9 2 :=
  (Route.split 3 5 3 4 1 1 4 3 3 6 2 (Route.bc (Route.ab part63)) (Route.bc part422))
private theorem part424 : Route 5 6 7 5 16 4 4 :=
  (Route.bc (Route.split 5 7 3 3 2 3 9 7 2 2 4 (Route.bc (Route.ab part423)) (Route.bc (Route.ab part397))))
private theorem part425 : Route 5 6 13 9 28 9 0 :=
  (Route.split 5 6 6 7 4 5 12 16 5 4 0 part416 part424)
private theorem part426 : Route 5 12 13 18 57 0 0 :=
  (Route.bc (Route.split 5 13 6 6 9 9 29 28 0 0 0 (Route.bc part413) (Route.bc part425)))
private theorem part427 : Route 10 12 13 36 39 0 0 :=
  (Route.ab (Route.bc (Route.split 12 13 5 5 18 18 0 0 0 0 39 (Route.bc (Route.ab part426)) (Route.bc (Route.ab part426)))))
private theorem part428 : Route 3 3 7 1 5 10 1 :=
  (Route.split 3 3 3 4 0 1 3 2 4 6 1 (Route.bc (Route.ab part6)) part33)
private theorem part429 : Route 3 6 7 2 10 9 2 :=
  (Route.bc (Route.split 3 7 3 3 1 1 5 5 1 1 9 (Route.bc part428) (Route.bc part428)))
private theorem part430 : Route 6 6 7 5 7 15 5 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 3 2 6 9 3 2 7 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part429)))))
private theorem part431 : Route 6 7 11 10 12 9 10 :=
  (Route.split 6 7 5 6 5 5 5 7 4 5 10 (Route.bc (Route.ab part412)) (Route.bc part430))
private theorem part432 : Route 6 11 13 19 20 19 0 :=
  (Route.split 6 11 6 7 9 10 8 12 9 10 0 (Route.bc part228) (Route.bc part431))
private theorem part433 : Route 6 6 6 6 4 5 11 :=
  (Route.ab (Route.bc (Route.split 6 6 3 3 3 3 3 2 5 6 4 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part223)))))
private theorem part434 : Route 3 6 7 2 18 4 3 :=
  (Route.bc (Route.split 3 7 3 3 1 1 8 10 2 1 4 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part428))))
private theorem part435 : Route 3 3 7 1 4 11 1 :=
  (Route.split 3 3 3 4 0 1 1 3 6 5 1 (Route.bc part245) part221)
private theorem part436 : Route 3 6 7 3 17 2 3 :=
  (Route.bc (Route.split 3 7 3 3 2 1 6 11 2 1 2 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part435))))
private theorem part437 : Route 6 6 7 5 6 15 6 :=
  (Route.bc (Route.split 6 7 3 3 2 3 4 2 3 3 15 (Route.bc (Route.ab part434)) (Route.bc (Route.ab part436))))
private theorem part438 : Route 6 6 13 11 10 26 0 :=
  (Route.split 6 6 6 7 6 5 4 6 11 15 0 (Route.bc part433) part437)
private theorem part439 : Route 6 11 13 20 19 17 0 :=
  (Route.bc (Route.split 6 13 5 6 9 11 9 10 0 0 17 (Route.bc (Route.ab part425)) (Route.bc part438)))
private theorem part440 : Route 11 12 13 39 36 0 0 :=
  (Route.bc (Route.split 11 13 6 6 19 20 19 17 0 0 0 (Route.bc (Route.ab part432)) (Route.bc (Route.ab part439))))
private theorem part441 : Route 12 13 21 75 0 0 0 :=
  (Route.split 12 13 10 11 36 39 0 0 0 0 0 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part440)))
theorem route_12_13_21 : Route 12 13 21 75 0 0 0 := part441
private theorem part442 : Route 3 6 8 4 12 4 3 :=
  (Route.split 3 6 4 4 2 2 6 6 2 2 3 (Route.bc part129) (Route.bc part129))
private theorem part443 : Route 3 6 15 7 25 7 0 :=
  (Route.split 3 6 7 8 3 4 13 12 3 4 0 part23 part442)
private theorem part444 : Route 3 4 6 2 7 5 2 :=
  (Route.split 3 4 3 3 1 1 4 3 2 3 2 (Route.bc (Route.ab part18)) (Route.bc part47))
private theorem part445 : Route 3 6 8 4 13 4 3 :=
  (Route.split 3 6 4 4 2 2 7 6 2 2 3 (Route.bc part444) (Route.bc part129))
private theorem part446 : Route 3 6 15 7 26 7 0 :=
  (Route.split 3 6 7 8 3 4 13 13 3 4 0 part23 part445)
private theorem part447 : Route 3 12 15 14 51 0 0 :=
  (Route.bc (Route.split 3 15 6 6 7 7 25 26 0 0 0 (Route.bc part443) (Route.bc part446)))
private theorem part448 : Route 6 12 15 28 37 0 0 :=
  (Route.ab (Route.bc (Route.split 12 15 3 3 14 14 0 0 0 0 37 (Route.bc (Route.ab part447)) (Route.bc (Route.ab part447)))))
private theorem part449 : Route 3 4 4 2 2 2 4 :=
  (Route.split 3 4 2 2 1 1 1 1 1 1 4 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part220)))
private theorem part450 : Route 3 4 7 3 4 4 3 :=
  (Route.split 3 4 3 4 1 2 2 2 2 2 3 (Route.bc part395) part449)
private theorem part451 : Route 3 7 8 4 13 6 3 :=
  (Route.split 3 7 4 4 3 1 4 9 3 3 3 (Route.bc part450) (Route.bc part282))
private theorem part452 : Route 6 7 8 9 8 10 6 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 4 5 6 4 3 3 8 (Route.bc (Route.ab part451)) (Route.bc (Route.ab part284)))))
private theorem part453 : Route 2 3 4 2 3 0 1 :=
  (Route.split 2 3 2 2 0 2 3 0 0 0 1 (Route.bc part36) (Route.bc part252))
private theorem part454 : Route 3 4 4 2 2 3 3 :=
  (Route.split 3 4 2 2 2 0 0 2 1 2 3 (Route.bc (Route.ab part453)) (Route.bc (Route.ab part318)))
private theorem part455 : Route 3 4 8 3 7 5 2 :=
  (Route.split 3 4 4 4 1 2 5 2 2 3 2 part88 part454)
private theorem part456 : Route 3 4 8 2 8 6 3 :=
  (Route.split 3 4 4 4 1 1 4 4 3 3 3 part287 part287)
private theorem part457 : Route 3 8 8 5 15 3 5 :=
  (Route.bc (Route.split 3 8 4 4 3 2 7 8 2 3 3 (Route.bc part455) (Route.bc part456)))
private theorem part458 : Route 3 4 8 2 9 7 2 :=
  (Route.split 3 4 4 4 1 1 4 5 4 3 2 (Route.bc part287) part281)
private theorem part459 : Route 3 4 8 3 6 6 2 :=
  (Route.split 3 4 4 4 1 2 4 2 3 3 2 part287 part454)
private theorem part460 : Route 3 8 8 5 15 4 4 :=
  (Route.split 3 8 4 4 2 3 9 6 2 2 4 (Route.bc part458) (Route.bc part459))
private theorem part461 : Route 6 8 8 10 10 7 9 :=
  (Route.ab (Route.bc (Route.split 8 8 3 3 5 5 3 4 5 4 10 (Route.bc (Route.ab part457)) (Route.bc (Route.ab part460)))))
private theorem part462 : Route 6 8 15 19 18 13 0 :=
  (Route.split 6 8 7 8 9 10 8 10 6 7 0 (Route.bc part452) part461)
private theorem part463 : Route 2 2 6 1 2 3 1 :=
  (Route.split 2 2 3 3 1 0 1 1 1 2 1 part16 part25)
private theorem part464 : Route 2 4 6 1 7 3 2 :=
  (Route.bc (Route.split 2 6 2 2 1 0 2 5 1 1 3 (Route.bc part463) (Route.bc (Route.ab part172))))
private theorem part465 : Route 2 6 7 2 13 3 2 :=
  (Route.split 2 6 3 4 1 1 6 7 1 2 2 (Route.bc part67) (Route.bc part464))
private theorem part466 : Route 4 6 7 4 11 6 4 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 2 2 3 3 2 2 11 (Route.bc (Route.ab part465)) (Route.bc (Route.ab part465)))))
private theorem part467 : Route 6 7 8 9 9 9 6 :=
  (Route.split 6 7 4 4 5 4 3 6 5 4 6 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part466)))
private theorem part468 : Route 4 4 6 2 6 6 4 :=
  (Route.bc (Route.split 4 6 2 2 1 1 3 3 2 2 6 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part464))))
private theorem part469 : Route 4 6 8 5 13 6 3 :=
  (Route.split 4 6 4 4 3 2 7 6 2 4 3 (Route.bc (Route.ab part77)) (Route.bc part468))
private theorem part470 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part36) (Route.bc part36))
private theorem part471 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part470)) (Route.bc (Route.ab part220)))
private theorem part472 : Route 3 4 8 2 6 7 3 :=
  (Route.split 3 4 4 4 1 1 5 1 2 5 3 part88 (Route.bc part471))
private theorem part473 : Route 4 6 8 4 14 4 6 :=
  (Route.bc (Route.split 4 8 3 3 2 2 7 7 3 3 4 (Route.bc (Route.ab part472)) (Route.bc (Route.ab part472))))
private theorem part474 : Route 6 8 8 9 10 9 9 :=
  (Route.split 6 8 4 4 5 4 6 4 3 6 9 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part473)))
private theorem part475 : Route 6 8 15 18 19 15 0 :=
  (Route.split 6 8 7 8 9 9 9 10 6 9 0 (Route.bc part467) part474)
private theorem part476 : Route 8 12 15 37 28 0 0 :=
  (Route.bc (Route.split 8 15 6 6 19 18 13 15 0 0 0 (Route.bc (Route.ab part462)) (Route.bc (Route.ab part475))))
private theorem part477 : Route 12 14 15 65 0 0 0 :=
  (Route.bc (Route.split 12 15 6 8 28 37 0 0 0 0 0 (Route.bc (Route.ab part448)) (Route.bc (Route.ab part476))))
theorem route_12_14_15 : Route 12 14 15 65 0 0 0 := part477
private theorem part478 : Route 3 7 8 4 12 4 5 :=
  (Route.split 3 7 4 4 2 2 6 6 2 2 5 (Route.bc part294) (Route.bc part294))
private theorem part479 : Route 3 4 4 0 4 4 5 :=
  (Route.split 3 4 2 2 0 0 2 2 2 2 5 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part318)))
private theorem part480 : Route 3 4 8 1 8 7 4 :=
  (Route.split 3 4 4 4 0 1 4 4 4 3 4 part479 part287)
private theorem part481 : Route 3 8 8 4 15 4 6 :=
  (Route.bc (Route.split 3 8 4 4 3 1 7 8 2 4 4 (Route.bc part455) (Route.bc part480)))
private theorem part482 : Route 3 8 15 8 27 11 0 :=
  (Route.split 3 8 7 8 4 4 12 15 5 6 0 (Route.bc part478) (Route.bc part481))
private theorem part483 : Route 6 8 15 16 19 22 0 :=
  (Route.ab (Route.bc (Route.split 8 15 3 3 8 8 11 11 0 0 19 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part482)))))
private theorem part484 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part24) (Route.bc (Route.ab part15)))
private theorem part485 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part24) part484)
private theorem part486 : Route 2 4 6 2 7 2 1 :=
  (Route.bc (Route.split 2 6 2 2 1 1 5 2 0 1 2 (Route.bc (Route.ab part485)) (Route.bc part463)))
private theorem part487 : Route 2 4 6 1 8 4 1 :=
  (Route.split 2 4 3 3 1 0 3 5 2 2 1 (Route.bc part37) (Route.bc part318))
private theorem part488 : Route 4 4 6 3 6 6 2 :=
  (Route.bc (Route.split 4 6 2 2 2 1 2 4 1 1 6 (Route.bc (Route.ab part486)) (Route.bc (Route.ab part487))))
private theorem part489 : Route 4 4 6 2 7 8 2 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 4 4 1 1 7 (Route.bc (Route.ab part487)) (Route.bc (Route.ab part487)))))
private theorem part490 : Route 4 6 8 5 14 4 4 :=
  (Route.split 4 6 4 4 3 2 6 8 2 2 4 (Route.bc part488) (Route.bc (Route.ab part489)))
private theorem part491 : Route 6 8 8 10 8 8 9 :=
  (Route.split 6 8 4 4 5 5 4 4 4 4 9 (Route.bc (Route.ab part490)) (Route.bc (Route.ab part490)))
private theorem part492 : Route 6 8 15 19 16 14 0 :=
  (Route.split 6 8 7 8 9 10 8 8 6 8 0 (Route.bc part452) part491)
private theorem part493 : Route 8 12 15 35 36 0 0 :=
  (Route.bc (Route.split 8 15 6 6 16 19 22 14 0 0 0 (Route.bc (Route.ab part483)) (Route.bc (Route.ab part492))))
private theorem part494 : Route 2 6 7 2 16 2 2 :=
  (Route.bc (Route.split 2 7 3 3 1 1 8 8 1 1 2 (Route.bc part293) (Route.bc part293)))
private theorem part495 : Route 2 4 6 1 10 3 1 :=
  (Route.split 2 4 3 3 1 0 5 5 1 2 1 (Route.bc part220) (Route.bc part318))
private theorem part496 : Route 2 6 8 2 17 3 2 :=
  (Route.split 2 6 4 4 1 1 10 7 1 2 2 (Route.bc part495) (Route.bc part464))
private theorem part497 : Route 2 6 15 4 33 5 0 :=
  (Route.split 2 6 7 8 2 2 16 17 2 3 0 part494 part496)
private theorem part498 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part241) (Route.bc part2)))
private theorem part499 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part498)) (Route.bc (Route.ab part10)))))
private theorem part500 : Route 2 3 4 1 3 2 2 :=
  (Route.split 2 3 2 2 0 1 2 1 1 1 2 (Route.bc part183) (Route.bc part499))
private theorem part501 : Route 2 3 7 1 6 3 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 2 2 part50 part500)
private theorem part502 : Route 2 6 7 2 14 2 3 :=
  (Route.bc (Route.split 2 7 3 3 1 1 6 8 2 1 2 (Route.bc part501) (Route.bc part293)))
private theorem part503 : Route 2 4 6 2 7 3 1 :=
  (Route.split 2 4 3 3 1 1 4 3 1 2 1 (Route.bc part290) (Route.bc part500))
private theorem part504 : Route 2 6 8 3 15 2 2 :=
  (Route.split 2 6 4 4 2 1 7 8 1 1 2 (Route.bc part503) (Route.bc part487))
private theorem part505 : Route 2 6 15 5 29 4 0 :=
  (Route.split 2 6 7 8 2 3 14 15 2 2 0 part502 part504)
private theorem part506 : Route 2 12 15 9 62 0 0 :=
  (Route.bc (Route.split 2 15 6 6 4 5 33 29 0 0 0 (Route.bc part497) (Route.bc part505)))
private theorem part507 : Route 4 12 15 18 53 0 0 :=
  (Route.ab (Route.bc (Route.split 12 15 2 2 9 9 0 0 0 0 53 (Route.bc (Route.ab part506)) (Route.bc (Route.ab part506)))))
private theorem part508 : Route 8 12 15 36 35 0 0 :=
  (Route.ab (Route.bc (Route.split 12 15 4 4 18 18 0 0 0 0 35 (Route.bc (Route.ab part507)) (Route.bc (Route.ab part507)))))
private theorem part509 : Route 12 15 16 71 0 0 0 :=
  (Route.split 12 15 8 8 35 36 0 0 0 0 0 (Route.bc (Route.ab part493)) (Route.bc (Route.ab part508)))
theorem route_12_15_16 : Route 12 15 16 71 0 0 0 := part509
private theorem part510 : Route 3 4 5 1 4 2 6 :=
  (Route.split 3 4 2 3 0 1 2 2 1 1 6 (Route.bc (Route.ab part387)) (Route.bc part33))
private theorem part511 : Route 3 5 7 2 9 9 1 :=
  (Route.split 3 5 3 4 1 1 5 4 3 6 1 (Route.bc (Route.ab part229)) (Route.bc part510))
private theorem part512 : Route 3 7 8 3 14 2 8 :=
  (Route.split 3 7 3 5 1 2 5 9 1 1 8 (Route.bc part428) (Route.bc part511))
private theorem part513 : Route 6 7 8 8 9 6 11 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 3 5 2 4 8 3 9 (Route.bc (Route.ab part512)) (Route.bc (Route.ab part284)))))
private theorem part514 : Route 7 8 12 17 16 17 0 :=
  (Route.split 7 8 6 6 9 8 10 6 6 11 0 (Route.bc (Route.ab part452)) (Route.bc (Route.ab part513)))
private theorem part515 : Route 3 5 7 1 8 8 4 :=
  (Route.split 3 5 3 4 0 1 5 3 3 5 4 (Route.bc part414) (Route.bc part345))
private theorem part516 : Route 3 7 9 3 14 6 6 :=
  (Route.split 3 7 4 5 2 1 6 8 2 4 6 (Route.bc part294) (Route.bc part515))
private theorem part517 : Route 3 4 4 0 4 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 2 2 3 3 3 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part87))))
private theorem part518 : Route 3 4 7 2 7 8 1 :=
  (Route.split 3 4 3 4 2 0 3 4 2 6 1 (Route.bc (Route.ab part123)) (Route.bc part517))
private theorem part519 : Route 3 7 9 4 13 4 6 :=
  (Route.split 3 7 4 5 2 2 7 6 1 3 6 (Route.bc part518) (Route.bc part376))
private theorem part520 : Route 6 7 9 7 10 10 12 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 3 4 6 4 6 6 10 (Route.bc (Route.ab part516)) (Route.bc (Route.ab part519)))))
private theorem part521 : Route 3 5 7 2 7 6 4 :=
  (Route.split 3 5 3 4 1 1 2 5 3 3 4 (Route.bc part229) (Route.bc part324))
private theorem part522 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part50 part37)
private theorem part523 : Route 3 5 7 3 6 4 4 :=
  (Route.bc (Route.split 3 7 2 3 1 2 2 4 2 2 4 (Route.bc (Route.ab part522)) (Route.bc part22)))
private theorem part524 : Route 5 6 7 5 10 4 8 :=
  (Route.bc (Route.split 5 7 3 3 2 3 6 4 4 4 4 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part523))))
private theorem part525 : Route 6 7 9 10 7 13 5 :=
  (Route.split 6 7 4 5 5 5 3 4 5 8 5 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part524)))
private theorem part526 : Route 7 9 12 17 23 17 0 :=
  (Route.split 7 9 6 6 7 10 10 13 12 5 0 (Route.bc (Route.ab part520)) (Route.bc (Route.ab part525)))
private theorem part527 : Route 7 12 17 34 39 0 0 :=
  (Route.split 7 12 8 9 17 17 16 23 0 0 0 (Route.bc part514) (Route.bc part526))
private theorem part528 : Route 4 4 6 2 6 8 3 :=
  (Route.split 4 4 3 3 1 1 3 3 4 4 3 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part287)))
private theorem part529 : Route 4 6 8 4 13 5 6 :=
  (Route.split 4 6 4 4 2 2 6 7 3 2 6 (Route.bc part528) (Route.bc part489))
private theorem part530 : Route 6 8 8 8 10 9 12 :=
  (Route.bc (Route.split 6 8 4 4 4 4 5 5 6 6 9 (Route.bc (Route.ab part529)) (Route.bc (Route.ab part529))))
private theorem part531 : Route 8 8 12 18 17 21 0 :=
  (Route.split 8 8 6 6 10 8 8 9 9 12 0 (Route.bc (Route.ab part491)) (Route.bc (Route.ab part530)))
private theorem part532 : Route 3 4 9 2 9 9 2 :=
  (Route.split 3 4 4 5 1 1 4 5 4 5 2 (Route.bc part287) part324)
private theorem part533 : Route 3 4 9 3 8 6 2 :=
  (Route.split 3 4 4 5 1 2 5 3 2 4 2 part88 part319)
private theorem part534 : Route 4 6 9 5 15 6 4 :=
  (Route.bc (Route.split 4 9 3 3 2 3 9 6 2 2 6 (Route.bc (Route.ab part532)) (Route.bc (Route.ab part533))))
private theorem part535 : Route 4 6 9 6 12 5 4 :=
  (Route.bc (Route.split 4 9 3 3 3 3 6 6 2 2 5 (Route.bc (Route.ab part533)) (Route.bc (Route.ab part533))))
private theorem part536 : Route 4 9 12 11 27 8 0 :=
  (Route.split 4 9 6 6 5 6 15 12 4 4 0 (Route.bc part534) (Route.bc part535))
private theorem part537 : Route 2 4 12 2 16 8 0 :=
  (Route.split 2 4 6 6 1 1 8 8 4 4 0 part487 part487)
private theorem part538 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part24) (Route.ab part484))
private theorem part539 : Route 2 2 12 1 8 9 0 :=
  (Route.split 2 2 6 6 0 1 4 4 5 4 0 part172 part538)
private theorem part540 : Route 2 3 12 2 9 8 0 :=
  (Route.split 2 3 5 7 1 1 4 5 3 5 0 part62 part27)
private theorem part541 : Route 2 5 12 3 17 7 0 :=
  (Route.bc (Route.split 2 12 2 3 1 2 8 9 0 0 7 (Route.bc part539) (Route.bc part540)))
private theorem part542 : Route 2 9 12 5 33 5 0 :=
  (Route.bc (Route.split 2 12 4 5 2 3 16 17 0 0 5 (Route.bc part537) (Route.bc part541)))
private theorem part543 : Route 4 9 12 10 28 10 0 :=
  (Route.ab (Route.bc (Route.split 9 12 2 2 5 5 5 5 0 0 28 (Route.bc (Route.ab part542)) (Route.bc (Route.ab part542)))))
private theorem part544 : Route 8 9 12 21 17 18 0 :=
  (Route.ab (Route.bc (Route.split 9 12 4 4 11 10 8 10 0 0 17 (Route.bc (Route.ab part536)) (Route.bc (Route.ab part543)))))
private theorem part545 : Route 8 12 17 39 34 0 0 :=
  (Route.split 8 12 8 9 18 21 17 17 0 0 0 (Route.bc part531) (Route.bc part544))
private theorem part546 : Route 12 15 17 73 0 0 0 :=
  (Route.bc (Route.split 12 17 7 8 34 39 0 0 0 0 0 (Route.bc (Route.ab part527)) (Route.bc (Route.ab part545))))
theorem route_12_15_17 : Route 12 15 17 73 0 0 0 := part546
private theorem part547 : Route 3 4 7 1 8 7 3 :=
  (Route.split 3 4 3 4 0 1 4 4 3 4 3 (Route.bc part279) (Route.bc part287))
private theorem part548 : Route 3 7 9 3 15 7 5 :=
  (Route.split 3 7 4 5 1 2 8 7 3 4 5 (Route.bc part547) (Route.bc part521))
private theorem part549 : Route 3 7 17 8 27 11 0 :=
  (Route.split 3 7 8 9 5 3 12 15 4 7 0 part284 part548)
private theorem part550 : Route 3 5 8 3 8 6 3 :=
  (Route.split 3 5 4 4 1 2 5 3 3 3 3 (Route.bc part324) (Route.bc part319))
private theorem part551 : Route 3 8 9 5 14 6 4 :=
  (Route.split 3 8 4 5 2 3 6 8 3 3 4 (Route.bc part472) (Route.bc part550))
private theorem part552 : Route 2 3 9 1 9 5 1 :=
  (Route.split 2 3 4 5 0 1 5 4 2 3 1 part318 part62)
private theorem part553 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part36) part50)
private theorem part554 : Route 2 3 9 1 9 2 2 :=
  (Route.split 2 3 4 5 1 0 3 6 1 1 2 part37 part553)
private theorem part555 : Route 3 4 9 2 7 8 3 :=
  (Route.bc (Route.split 3 9 2 2 1 1 5 2 1 2 8 (Route.bc (Route.ab part552)) (Route.bc (Route.ab part554))))
private theorem part556 : Route 3 5 9 4 9 6 2 :=
  (Route.split 3 5 4 5 2 2 3 6 3 3 2 (Route.bc part319) part64)
private theorem part557 : Route 3 9 9 6 16 4 5 :=
  (Route.bc (Route.split 3 9 4 5 2 4 7 9 3 2 4 (Route.bc part555) (Route.bc part556)))
private theorem part558 : Route 3 9 17 11 30 8 0 :=
  (Route.split 3 9 8 9 5 6 14 16 4 4 0 (Route.bc part551) part557)
private theorem part559 : Route 3 16 17 19 57 0 0 :=
  (Route.bc (Route.split 3 17 7 9 8 11 27 30 0 0 0 (Route.bc part549) (Route.bc part558)))
private theorem part560 : Route 6 16 17 38 38 0 0 :=
  (Route.ab (Route.bc (Route.split 16 17 3 3 19 19 0 0 0 0 38 (Route.bc (Route.ab part559)) (Route.bc (Route.ab part559)))))
private theorem part561 : Route 12 16 17 76 0 0 0 :=
  (Route.ab (Route.bc (Route.split 16 17 6 6 38 38 0 0 0 0 0 (Route.bc (Route.ab part560)) (Route.bc (Route.ab part560)))))
theorem route_12_16_17 : Route 12 16 17 76 0 0 0 := part561
private theorem part562 : Route 4 4 6 2 6 9 2 :=
  (Route.bc (Route.split 4 6 2 2 1 1 3 3 1 1 9 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part495))))
private theorem part563 : Route 4 6 8 4 17 5 4 :=
  (Route.split 4 6 4 4 2 2 9 8 2 3 4 (Route.bc (Route.ab part562)) (Route.bc (Route.ab part528)))
private theorem part564 : Route 4 8 12 9 31 8 0 :=
  (Route.split 4 8 6 6 5 4 14 17 4 4 0 (Route.bc part490) (Route.bc part563))
private theorem part565 : Route 4 4 12 4 14 16 0 :=
  (Route.split 4 4 6 6 2 2 7 7 8 8 0 part489 part489)
private theorem part566 : Route 4 8 12 8 32 10 0 :=
  (Route.bc (Route.split 4 12 4 4 4 4 16 16 0 0 10 (Route.bc (Route.ab part565)) (Route.bc (Route.ab part565))))
private theorem part567 : Route 8 8 12 17 18 23 0 :=
  (Route.bc (Route.split 8 12 4 4 9 8 8 10 0 0 23 (Route.bc (Route.ab part564)) (Route.bc (Route.ab part566))))
private theorem part568 : Route 8 12 16 35 44 0 0 :=
  (Route.split 8 12 8 8 17 18 23 21 0 0 0 (Route.bc (Route.ab part567)) (Route.bc (Route.ab part531)))
private theorem part569 : Route 2 3 5 0 5 2 3 :=
  (Route.split 2 3 2 3 0 0 2 3 1 1 3 (Route.bc part183) part50)
private theorem part570 : Route 3 4 5 1 4 4 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 2 3 2 4 (Route.bc (Route.ab part569)) (Route.bc (Route.ab part307))))
private theorem part571 : Route 4 5 6 3 8 8 2 :=
  (Route.split 4 5 3 3 1 2 4 4 5 3 2 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part319)))
private theorem part572 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part25)) part102)
private theorem part573 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part219)) part20)
private theorem part574 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 3 1 1 1 7 (Route.bc (Route.ab part572)) (Route.bc (Route.ab part573))))
private theorem part575 : Route 4 5 6 2 9 8 3 :=
  (Route.split 4 5 3 3 1 1 2 7 6 2 3 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part574)))
private theorem part576 : Route 4 5 12 5 17 16 0 :=
  (Route.split 4 5 6 6 3 2 8 9 8 8 0 part571 part575)
private theorem part577 : Route 3 4 5 2 4 4 3 :=
  (Route.split 3 4 2 3 1 1 2 2 1 3 3 (Route.bc (Route.ab part290)) (Route.bc part120))
private theorem part578 : Route 4 5 6 3 9 6 3 :=
  (Route.split 4 5 3 3 2 1 4 5 3 3 3 (Route.bc (Route.ab part577)) (Route.bc (Route.ab part324)))
private theorem part579 : Route 4 5 12 6 16 13 0 :=
  (Route.split 4 5 6 6 3 3 9 7 6 7 0 part578 part325)
private theorem part580 : Route 5 8 12 11 29 11 0 :=
  (Route.bc (Route.split 5 12 4 4 5 6 16 13 0 0 11 (Route.bc (Route.ab part576)) (Route.bc (Route.ab part579))))
private theorem part581 : Route 5 6 8 6 12 5 6 :=
  (Route.bc (Route.split 5 8 3 3 3 3 6 6 3 3 5 (Route.bc (Route.ab part550)) (Route.bc (Route.ab part550))))
private theorem part582 : Route 2 3 5 0 6 3 2 :=
  (Route.split 2 3 2 3 0 0 3 3 1 2 2 (Route.bc (Route.ab part183)) part5)
private theorem part583 : Route 2 5 6 1 9 4 2 :=
  (Route.split 2 5 3 3 0 1 6 3 2 2 2 (Route.bc part582) (Route.bc part58))
private theorem part584 : Route 4 5 6 2 8 9 3 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 4 5 2 1 8 (Route.bc (Route.ab part583)) (Route.bc (Route.ab part169)))))
private theorem part585 : Route 5 6 8 5 16 6 5 :=
  (Route.split 5 6 4 4 3 2 7 9 3 3 5 (Route.bc (Route.ab part325)) (Route.bc (Route.ab part584)))
private theorem part586 : Route 5 8 12 11 28 11 0 :=
  (Route.split 5 8 6 6 6 5 12 16 6 5 0 (Route.bc part581) (Route.bc part585))
private theorem part587 : Route 5 12 16 22 57 0 0 :=
  (Route.split 5 12 8 8 11 11 29 28 0 0 0 (Route.bc part580) (Route.bc part586))
private theorem part588 : Route 10 12 16 44 35 0 0 :=
  (Route.ab (Route.bc (Route.split 12 16 5 5 22 22 0 0 0 0 35 (Route.bc (Route.ab part587)) (Route.bc (Route.ab part587)))))
private theorem part589 : Route 12 16 18 79 0 0 0 :=
  (Route.split 12 16 8 10 35 44 0 0 0 0 0 (Route.bc (Route.ab part568)) (Route.bc (Route.ab part588)))
theorem route_12_16_18 : Route 12 16 18 79 0 0 0 := part589
private theorem part590 : Route 4 6 10 6 14 6 4 :=
  (Route.split 4 6 5 5 3 3 7 7 3 3 4 (Route.bc part325) (Route.bc part325))
private theorem part591 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part219)) part5)
private theorem part592 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part36) part68)
private theorem part593 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part591)) (Route.bc (Route.ab part592))))
private theorem part594 : Route 3 4 10 2 8 9 3 :=
  (Route.split 3 4 5 5 1 1 6 2 3 6 3 part313 part593)
private theorem part595 : Route 4 6 10 5 15 5 6 :=
  (Route.bc (Route.split 4 10 3 3 2 3 9 6 3 3 5 (Route.bc (Route.ab part594)) (Route.bc (Route.ab part346))))
private theorem part596 : Route 6 8 10 11 11 9 10 :=
  (Route.bc (Route.split 6 10 4 4 6 5 6 5 4 6 9 (Route.bc (Route.ab part590)) (Route.bc (Route.ab part595))))
private theorem part597 : Route 3 4 6 1 9 4 3 :=
  (Route.split 3 4 3 3 0 1 4 5 3 1 3 (Route.bc part279) (Route.bc (Route.ab part221)))
private theorem part598 : Route 4 6 6 3 9 4 7 :=
  (Route.split 4 6 3 3 2 1 5 4 1 3 7 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part597)))
private theorem part599 : Route 4 6 11 5 18 7 5 :=
  (Route.split 4 6 5 6 2 3 9 9 3 4 5 (Route.bc part575) part598)
private theorem part600 : Route 3 4 6 2 4 4 4 :=
  (Route.split 3 4 3 3 1 1 2 2 2 2 4 (Route.bc part395) (Route.bc part395))
private theorem part601 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part50)))
private theorem part602 : Route 3 4 6 1 5 6 4 :=
  (Route.split 3 4 3 3 1 0 2 3 3 3 4 (Route.bc part120) (Route.bc part601))
private theorem part603 : Route 4 6 6 3 10 3 8 :=
  (Route.bc (Route.split 4 6 3 3 2 1 4 6 4 4 3 (Route.bc (Route.ab part600)) (Route.bc (Route.ab part602))))
private theorem part604 : Route 4 6 11 5 18 6 6 :=
  (Route.split 4 6 5 6 2 3 8 10 3 3 6 (Route.bc part584) part603)
private theorem part605 : Route 6 8 11 10 13 13 11 :=
  (Route.bc (Route.split 6 11 4 4 5 5 7 6 5 6 13 (Route.bc (Route.ab part599)) (Route.bc (Route.ab part604))))
private theorem part606 : Route 6 8 21 21 24 22 0 :=
  (Route.split 6 8 10 11 11 10 11 13 9 13 0 part596 part605)
private theorem part607 : Route 6 8 10 10 10 10 12 :=
  (Route.bc (Route.split 6 10 4 4 5 5 5 5 6 6 10 (Route.bc (Route.ab part595)) (Route.bc (Route.ab part595))))
private theorem part608 : Route 4 5 6 2 8 10 2 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 5 5 1 1 8 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169)))))
private theorem part609 : Route 5 6 8 5 17 5 5 :=
  (Route.split 5 6 4 4 3 2 7 10 3 2 5 (Route.bc (Route.ab part325)) (Route.bc (Route.ab part608)))
private theorem part610 : Route 3 3 8 2 4 12 0 :=
  (Route.split 3 3 4 4 1 1 2 2 6 6 0 part33 part33)
private theorem part611 : Route 3 3 8 1 5 7 3 :=
  (Route.split 3 3 3 5 0 1 2 3 3 4 3 part6 part63)
private theorem part612 : Route 3 6 8 3 19 3 3 :=
  (Route.bc (Route.split 3 8 3 3 2 1 12 7 0 3 3 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part611))))
private theorem part613 : Route 3 4 6 2 10 5 0 :=
  (Route.bc (Route.split 3 6 2 2 1 1 5 5 0 0 5 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part69))))
private theorem part614 : Route 3 6 8 4 18 1 3 :=
  (Route.split 3 6 4 4 2 2 10 8 0 1 3 (Route.bc part613) (Route.bc part70))
private theorem part615 : Route 6 6 8 7 4 15 6 :=
  (Route.bc (Route.split 6 8 3 3 3 4 3 1 3 3 15 (Route.bc (Route.ab part612)) (Route.bc (Route.ab part614))))
private theorem part616 : Route 6 8 11 12 9 11 10 :=
  (Route.split 6 8 5 6 5 7 5 4 5 6 10 (Route.bc (Route.ab part609)) (Route.bc part615))
private theorem part617 : Route 6 8 21 22 19 21 0 :=
  (Route.split 6 8 10 11 10 12 10 9 10 11 0 part607 part616)
private theorem part618 : Route 6 16 21 43 43 0 0 :=
  (Route.bc (Route.split 6 21 8 8 21 22 24 19 0 0 0 (Route.bc part606) (Route.bc part617)))
private theorem part619 : Route 12 16 21 86 0 0 0 :=
  (Route.ab (Route.bc (Route.split 16 21 6 6 43 43 0 0 0 0 0 (Route.bc (Route.ab part618)) (Route.bc (Route.ab part618)))))
theorem route_12_16_21 : Route 12 16 21 86 0 0 0 := part619
private theorem part620 : Route 2 2 3 1 2 2 0 :=
  (Route.bc (Route.split 2 3 1 1 0 1 2 0 0 0 2 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part34))))
private theorem part621 : Route 2 3 4 1 4 1 2 :=
  (Route.split 2 3 2 2 0 1 2 2 1 0 2 (Route.bc part183) (Route.bc part620))
private theorem part622 : Route 2 3 9 1 9 3 2 :=
  (Route.split 2 3 4 5 1 0 4 5 1 2 2 part621 part569)
private theorem part623 : Route 3 4 9 2 8 8 3 :=
  (Route.bc (Route.split 3 9 2 2 1 1 5 3 1 2 8 (Route.bc (Route.ab part552)) (Route.bc (Route.ab part622))))
private theorem part624 : Route 3 8 9 4 15 6 6 :=
  (Route.bc (Route.split 3 9 4 4 2 2 7 8 3 3 6 (Route.bc part555) (Route.bc part623)))
private theorem part625 : Route 3 9 17 10 31 11 0 :=
  (Route.split 3 9 8 9 4 6 15 16 6 5 0 (Route.bc part624) (Route.bc part557))
private theorem part626 : Route 6 9 17 20 21 22 0 :=
  (Route.ab (Route.bc (Route.split 9 17 3 3 10 10 11 11 0 0 21 (Route.bc (Route.ab part625)) (Route.bc (Route.ab part625)))))
private theorem part627 : Route 6 9 17 21 20 19 0 :=
  (Route.ab (Route.bc (Route.split 9 17 3 3 11 10 8 11 0 0 20 (Route.bc (Route.ab part558)) (Route.bc (Route.ab part625)))))
private theorem part628 : Route 9 12 17 41 41 0 0 :=
  (Route.bc (Route.split 9 17 6 6 20 21 22 19 0 0 0 (Route.bc (Route.ab part626)) (Route.bc (Route.ab part627))))
private theorem part629 : Route 12 17 18 82 0 0 0 :=
  (Route.split 12 17 9 9 41 41 0 0 0 0 0 (Route.bc (Route.ab part628)) (Route.bc (Route.ab part628)))
theorem route_12_17_18 : Route 12 17 18 82 0 0 0 := part629
private theorem part630 : Route 3 5 8 2 8 9 3 :=
  (Route.split 3 5 4 4 1 1 5 3 4 5 3 (Route.bc part410) (Route.bc part345))
private theorem part631 : Route 3 4 5 2 5 5 1 :=
  (Route.split 3 4 2 3 0 2 2 3 3 2 1 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part123)))
private theorem part632 : Route 3 5 8 3 7 5 4 :=
  (Route.split 3 5 4 4 1 2 2 5 4 1 4 (Route.bc part593) (Route.bc part631))
private theorem part633 : Route 5 6 8 5 14 5 7 :=
  (Route.bc (Route.split 5 8 3 3 2 3 9 5 3 4 5 (Route.bc (Route.ab part630)) (Route.bc (Route.ab part632))))
private theorem part634 : Route 5 8 12 10 31 12 0 :=
  (Route.split 5 8 6 6 5 5 17 14 5 7 0 (Route.bc part609) (Route.bc part633))
private theorem part635 : Route 8 10 12 20 24 21 0 :=
  (Route.bc (Route.split 8 12 5 5 10 10 12 12 0 0 21 (Route.bc (Route.ab part634)) (Route.bc (Route.ab part634))))
private theorem part636 : Route 3 5 8 3 8 8 2 :=
  (Route.split 3 5 4 4 2 1 3 5 4 4 2 (Route.bc part396) (Route.bc part410))
private theorem part637 : Route 5 6 8 6 14 5 5 :=
  (Route.bc (Route.split 5 8 3 3 3 3 6 8 3 2 5 (Route.bc (Route.ab part550)) (Route.bc (Route.ab part636))))
private theorem part638 : Route 5 8 12 11 30 10 0 :=
  (Route.split 5 8 6 6 5 6 16 14 5 5 0 (Route.bc part585) (Route.bc part637))
private theorem part639 : Route 8 10 12 21 22 20 0 :=
  (Route.bc (Route.split 8 12 5 5 10 11 12 10 0 0 20 (Route.bc (Route.ab part634)) (Route.bc (Route.ab part638))))
private theorem part640 : Route 8 12 20 41 46 0 0 :=
  (Route.split 8 12 10 10 20 21 24 22 0 0 0 (Route.bc part635) (Route.bc part639))
private theorem part641 : Route 3 4 9 3 6 6 3 :=
  (Route.split 3 4 3 6 1 2 2 4 2 4 3 (Route.bc part395) part600)
private theorem part642 : Route 4 6 9 5 14 4 6 :=
  (Route.bc (Route.split 4 9 3 3 3 2 6 8 3 3 4 (Route.bc (Route.ab part641)) (Route.bc (Route.ab part555))))
private theorem part643 : Route 4 6 9 4 16 5 6 :=
  (Route.bc (Route.split 4 9 3 3 2 2 8 8 3 3 5 (Route.bc (Route.ab part555)) (Route.bc (Route.ab part555))))
private theorem part644 : Route 4 9 12 9 30 12 0 :=
  (Route.split 4 9 6 6 5 4 14 16 6 6 0 (Route.bc part642) (Route.bc part643))
private theorem part645 : Route 2 5 6 2 11 2 1 :=
  (Route.bc (Route.split 2 6 2 3 1 1 5 6 0 1 2 (Route.bc (Route.ab part485)) (Route.bc part67)))
private theorem part646 : Route 4 5 6 4 9 4 2 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 2 2 2 2 1 1 9 (Route.bc (Route.ab part645)) (Route.bc (Route.ab part645)))))
private theorem part647 : Route 2 5 5 1 5 3 3 :=
  (Route.split 2 5 2 3 1 0 1 4 1 2 3 (Route.bc part167) (Route.bc part312))
private theorem part648 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part166) (Route.bc part58)))
private theorem part649 : Route 4 5 5 2 4 5 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 2 3 4 3 4 (Route.bc (Route.ab part648)) (Route.bc (Route.ab part647)))))
private theorem part650 : Route 5 5 6 3 8 10 3 :=
  (Route.split 5 5 2 4 1 2 3 5 3 7 3 (Route.bc (Route.ab part647)) (Route.bc (Route.ab part649)))
private theorem part651 : Route 5 6 9 7 12 5 6 :=
  (Route.split 5 6 4 5 4 3 4 8 2 3 6 (Route.bc (Route.ab part646)) (Route.bc part650))
private theorem part652 : Route 4 5 6 2 10 6 4 :=
  (Route.split 4 5 3 3 1 1 5 5 3 3 4 (Route.bc (Route.ab part324)) (Route.bc (Route.ab part324)))
private theorem part653 : Route 4 5 5 2 4 6 6 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 3 3 3 3 4 (Route.bc (Route.ab part647)) (Route.bc (Route.ab part647)))))
private theorem part654 : Route 5 5 6 3 9 9 3 :=
  (Route.split 5 5 2 4 1 2 3 6 3 6 3 (Route.bc (Route.ab part647)) (Route.bc (Route.ab part653)))
private theorem part655 : Route 5 6 9 5 15 7 7 :=
  (Route.split 5 6 4 5 2 3 6 9 4 3 7 (Route.bc (Route.ab part652)) (Route.bc part654))
private theorem part656 : Route 5 9 12 12 27 13 0 :=
  (Route.split 5 9 6 6 7 5 12 15 6 7 0 (Route.bc part651) (Route.bc part655))
private theorem part657 : Route 9 9 12 21 18 25 0 :=
  (Route.ab (Route.bc (Route.split 9 12 4 5 9 12 12 13 0 0 18 (Route.bc (Route.ab part644)) (Route.bc (Route.ab part656)))))
private theorem part658 : Route 4 5 12 6 14 14 0 :=
  (Route.split 4 5 6 6 3 3 7 7 7 7 0 part325 part325)
private theorem part659 : Route 3 5 12 4 16 12 0 :=
  (Route.split 3 5 6 6 2 2 8 8 6 6 0 part90 part90)
private theorem part660 : Route 5 5 12 7 13 19 0 :=
  (Route.ab (Route.bc (Route.split 5 12 2 3 3 4 7 12 0 0 13 (Route.bc (Route.ab part541)) (Route.bc (Route.ab part659)))))
private theorem part661 : Route 5 9 12 13 33 7 0 :=
  (Route.bc (Route.split 5 12 4 5 6 7 14 19 0 0 7 (Route.bc (Route.ab part658)) (Route.bc (Route.ab part660))))
private theorem part662 : Route 3 3 5 0 3 7 3 :=
  (Route.split 3 3 2 3 0 0 1 2 3 4 3 (Route.bc (Route.ab part50)) (Route.bc part6))
private theorem part663 : Route 3 5 6 1 12 6 2 :=
  (Route.split 3 5 3 3 1 0 5 7 3 3 2 (Route.bc (Route.ab part229)) (Route.bc (Route.ab part662)))
private theorem part664 : Route 3 6 9 3 20 3 4 :=
  (Route.split 3 6 4 5 2 1 8 12 1 2 4 (Route.bc part70) (Route.bc part663))
private theorem part665 : Route 6 6 9 6 6 17 8 :=
  (Route.bc (Route.split 6 9 3 3 3 3 3 3 4 4 17 (Route.bc (Route.ab part664)) (Route.bc (Route.ab part664))))
private theorem part666 : Route 6 9 12 12 34 16 0 :=
  (Route.split 6 9 6 6 6 6 17 17 8 8 0 (Route.bc (Route.ab part665)) (Route.bc (Route.ab part665)))
private theorem part667 : Route 9 11 12 25 23 21 0 :=
  (Route.bc (Route.split 9 12 5 6 13 12 7 16 0 0 21 (Route.bc (Route.ab part661)) (Route.bc (Route.ab part666))))
private theorem part668 : Route 9 12 20 46 41 0 0 :=
  (Route.split 9 12 9 11 21 25 18 23 0 0 0 (Route.bc part657) (Route.bc part667))
private theorem part669 : Route 12 17 20 87 0 0 0 :=
  (Route.bc (Route.split 12 20 8 9 41 46 0 0 0 0 0 (Route.bc (Route.ab part640)) (Route.bc (Route.ab part668))))
theorem route_12_17_20 : Route 12 17 20 87 0 0 0 := part669
private theorem part670 : Route 6 6 8 6 6 16 6 :=
  (Route.bc (Route.split 6 8 3 3 3 3 3 3 3 3 16 (Route.bc (Route.ab part612)) (Route.bc (Route.ab part612))))
private theorem part671 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part183) (Route.bc part36))
private theorem part672 : Route 1 1 3 0 1 2 1 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 1 part7 part205)
private theorem part673 : Route 1 2 3 0 2 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 1 0 2 (Route.bc part672) (Route.bc part2)))
private theorem part674 : Route 1 3 4 0 4 1 2 :=
  (Route.split 1 3 2 2 0 0 2 2 1 0 2 (Route.bc part673) (Route.bc part3))
private theorem part675 : Route 2 3 4 0 4 1 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 1 0 2 2 4 (Route.bc (Route.ab part674)) (Route.bc (Route.ab part38)))))
private theorem part676 : Route 2 4 6 0 9 7 1 :=
  (Route.split 2 4 3 3 0 0 5 4 3 4 1 (Route.bc part671) (Route.bc part675))
private theorem part677 : Route 4 4 6 1 8 11 2 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 0 4 7 1 1 8 (Route.bc (Route.ab part487)) (Route.bc (Route.ab part676)))))
private theorem part678 : Route 4 6 8 3 19 4 6 :=
  (Route.split 4 6 4 4 1 2 11 8 2 2 6 (Route.bc (Route.ab part677)) (Route.bc (Route.ab part489)))
private theorem part679 : Route 6 7 8 6 7 16 9 :=
  (Route.bc (Route.split 6 8 3 4 3 3 3 4 3 6 16 (Route.bc (Route.ab part612)) (Route.bc (Route.ab part678))))
private theorem part680 : Route 6 8 13 12 13 15 10 :=
  (Route.split 6 8 6 7 6 6 6 7 6 9 10 (Route.bc part670) (Route.bc part679))
private theorem part681 : Route 6 8 23 22 23 25 0 :=
  (Route.split 6 8 10 13 10 12 10 13 10 15 0 part607 part680)
private theorem part682 : Route 3 5 5 3 4 2 4 :=
  (Route.bc (Route.split 3 5 2 3 1 2 3 1 1 3 2 (Route.bc (Route.ab part62)) (Route.bc part94)))
private theorem part683 : Route 3 5 9 4 7 9 1 :=
  (Route.split 3 5 4 5 1 3 3 4 5 4 1 (Route.bc part345) (Route.bc part682))
private theorem part684 : Route 2 3 9 1 12 3 1 :=
  (Route.split 2 3 4 5 1 0 5 7 1 2 1 part220 part591)
private theorem part685 : Route 3 4 9 2 6 11 2 :=
  (Route.bc (Route.split 3 9 2 2 1 1 3 3 1 1 11 (Route.bc (Route.ab part684)) (Route.bc (Route.ab part684))))
private theorem part686 : Route 3 6 9 3 9 10 3 :=
  (Route.bc (Route.split 3 9 2 4 1 2 3 6 1 2 10 (Route.bc (Route.ab part684)) (Route.bc part685)))
private theorem part687 : Route 3 9 11 7 16 4 6 :=
  (Route.split 3 9 5 6 4 3 7 9 1 3 6 (Route.bc part683) (Route.bc part686))
private theorem part688 : Route 3 5 6 2 4 6 4 :=
  (Route.split 3 5 3 3 1 1 2 2 3 3 4 (Route.bc part229) (Route.bc part229))
private theorem part689 : Route 3 5 9 3 6 9 3 :=
  (Route.split 3 5 3 6 1 2 2 4 3 6 3 (Route.bc part229) part688)
private theorem part690 : Route 3 6 9 3 11 9 3 :=
  (Route.split 3 6 3 6 0 3 4 7 4 5 3 (Route.bc part197) (Route.bc part198))
private theorem part691 : Route 3 9 11 6 17 6 6 :=
  (Route.split 3 9 5 6 3 3 6 11 3 3 6 (Route.bc part689) (Route.bc part690))
private theorem part692 : Route 6 9 11 13 10 10 12 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 7 6 4 6 6 6 10 (Route.bc (Route.ab part687)) (Route.bc (Route.ab part691)))))
private theorem part693 : Route 4 6 6 3 9 3 8 :=
  (Route.split 4 6 2 4 1 2 3 6 1 2 8 (Route.bc (Route.ab part495)) (Route.bc part562))
private theorem part694 : Route 3 5 6 2 5 3 6 :=
  (Route.split 3 5 2 4 1 1 1 4 1 2 6 (Route.bc (Route.ab part573)) (Route.bc part574))
private theorem part695 : Route 5 6 6 3 9 4 11 :=
  (Route.bc (Route.split 5 6 3 3 2 1 3 6 6 5 4 (Route.bc (Route.ab part694)) (Route.bc (Route.ab part231))))
private theorem part696 : Route 6 6 9 6 7 19 6 :=
  (Route.split 6 6 4 5 3 3 3 4 8 11 6 (Route.bc (Route.ab part693)) (Route.bc (Route.ab part695)))
private theorem part697 : Route 6 9 12 12 14 12 13 :=
  (Route.split 6 9 6 6 6 6 7 7 6 6 13 (Route.bc part696) (Route.bc part696))
private theorem part698 : Route 6 9 23 25 24 22 0 :=
  (Route.split 6 9 11 12 13 12 10 14 10 12 0 part692 part697)
private theorem part699 : Route 6 17 23 47 47 0 0 :=
  (Route.bc (Route.split 6 23 8 9 22 25 23 24 0 0 0 (Route.bc part681) (Route.bc part698)))
private theorem part700 : Route 12 17 23 94 0 0 0 :=
  (Route.ab (Route.bc (Route.split 17 23 6 6 47 47 0 0 0 0 0 (Route.bc (Route.ab part699)) (Route.bc (Route.ab part699)))))
theorem route_12_17_23 : Route 12 17 23 94 0 0 0 := part700
private theorem part701 : Route 5 5 12 6 16 20 0 :=
  (Route.split 5 5 6 6 3 3 8 8 10 10 0 part650 part650)
private theorem part702 : Route 5 10 12 12 40 10 0 :=
  (Route.bc (Route.split 5 12 5 5 6 6 20 20 0 0 10 (Route.bc (Route.ab part701)) (Route.bc (Route.ab part701))))
private theorem part703 : Route 5 12 18 22 71 0 0 :=
  (Route.split 5 12 8 10 10 12 31 40 0 0 0 (Route.bc part634) (Route.bc part702))
private theorem part704 : Route 10 12 18 44 49 0 0 :=
  (Route.ab (Route.bc (Route.split 12 18 5 5 22 22 0 0 0 0 49 (Route.bc (Route.ab part703)) (Route.bc (Route.ab part703)))))
private theorem part705 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part50 part68)
private theorem part706 : Route 3 4 6 2 4 5 3 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 3 2 1 5 (Route.bc (Route.ab part705)) (Route.bc (Route.ab part67))))
private theorem part707 : Route 3 6 9 3 10 8 4 :=
  (Route.split 3 6 4 5 2 1 4 6 3 5 4 (Route.bc part706) (Route.bc part231))
private theorem part708 : Route 3 6 9 4 9 6 4 :=
  (Route.split 3 6 4 5 2 2 5 4 2 4 4 (Route.bc part300) (Route.bc part688))
private theorem part709 : Route 6 6 9 7 6 14 8 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 4 8 6 4 4 6 (Route.bc (Route.ab part707)) (Route.bc (Route.ab part708)))))
private theorem part710 : Route 6 9 12 13 33 14 0 :=
  (Route.split 6 9 6 6 7 6 14 19 8 6 0 (Route.bc (Route.ab part709)) (Route.bc (Route.ab part696)))
private theorem part711 : Route 3 3 5 1 3 7 2 :=
  (Route.split 3 3 2 3 0 1 1 2 3 4 2 (Route.bc (Route.ab part50)) (Route.bc part208))
private theorem part712 : Route 3 5 6 2 11 5 2 :=
  (Route.split 3 5 3 3 1 1 4 7 3 2 2 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part711)))
private theorem part713 : Route 3 6 9 4 19 3 3 :=
  (Route.split 3 6 4 5 2 2 8 11 1 2 3 (Route.bc part70) (Route.bc part712))
private theorem part714 : Route 2 3 9 1 6 7 1 :=
  (Route.split 2 3 4 5 1 0 2 4 3 4 1 part26 part312)
private theorem part715 : Route 3 4 9 2 14 5 2 :=
  (Route.bc (Route.split 3 9 2 2 1 1 7 7 1 1 5 (Route.bc (Route.ab part714)) (Route.bc (Route.ab part714))))
private theorem part716 : Route 3 6 9 3 21 4 3 :=
  (Route.bc (Route.split 3 9 2 4 1 2 7 14 1 2 4 (Route.bc (Route.ab part714)) (Route.bc part715)))
private theorem part717 : Route 3 9 12 7 40 6 0 :=
  (Route.split 3 9 6 6 4 3 19 21 3 3 0 (Route.bc part713) (Route.bc part716))
private theorem part718 : Route 1 2 3 1 2 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part335)))
private theorem part719 : Route 1 3 3 1 3 0 1 :=
  (Route.split 1 3 1 2 0 1 1 2 0 0 1 (Route.bc part2) (Route.bc part718))
private theorem part720 : Route 2 3 3 1 3 1 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 1 1 1 3 (Route.bc (Route.ab part719)) (Route.bc (Route.ab part44)))))
private theorem part721 : Route 3 3 3 1 2 3 3 :=
  (Route.split 3 3 1 2 0 1 1 1 1 2 3 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part720)))
private theorem part722 : Route 3 3 5 1 3 6 3 :=
  (Route.split 3 3 2 3 0 1 1 2 3 3 3 (Route.bc (Route.ab part119)) part721)
private theorem part723 : Route 3 3 9 2 5 10 2 :=
  (Route.split 3 3 4 5 1 1 2 3 4 6 2 part120 part722)
private theorem part724 : Route 3 3 5 1 3 6 2 :=
  (Route.split 3 3 2 3 0 1 1 2 3 3 2 (Route.bc (Route.ab part50)) (Route.bc part45))
private theorem part725 : Route 3 3 9 1 6 11 2 :=
  (Route.split 3 3 4 5 0 1 3 3 5 6 2 part601 part724)
private theorem part726 : Route 3 6 9 3 21 4 4 :=
  (Route.bc (Route.split 3 9 3 3 2 1 10 11 2 2 4 (Route.bc (Route.ab part723)) (Route.bc (Route.ab part725))))
private theorem part727 : Route 3 9 12 7 40 7 0 :=
  (Route.split 3 9 6 6 3 4 21 19 4 3 0 (Route.bc part726) (Route.bc part713))
private theorem part728 : Route 6 9 12 14 33 13 0 :=
  (Route.ab (Route.bc (Route.split 9 12 3 3 7 7 6 7 0 0 33 (Route.bc (Route.ab part717)) (Route.bc (Route.ab part727)))))
private theorem part729 : Route 6 12 18 27 66 0 0 :=
  (Route.split 6 12 9 9 13 14 33 33 0 0 0 (Route.bc part710) (Route.bc part728))
private theorem part730 : Route 11 12 18 49 44 0 0 :=
  (Route.ab (Route.bc (Route.split 12 18 5 6 22 27 0 0 0 0 44 (Route.bc (Route.ab part703)) (Route.bc (Route.ab part729)))))
private theorem part731 : Route 12 18 21 93 0 0 0 :=
  (Route.split 12 18 10 11 44 49 0 0 0 0 0 (Route.bc (Route.ab part704)) (Route.bc (Route.ab part730)))
theorem route_12_18_21 : Route 12 18 21 93 0 0 0 := part731

end RectangularH3.SplitRoute26
