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
private theorem part3 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part4 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part5 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part4)
private theorem part6 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part3 part5)
private theorem part7 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part8 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part9 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part8)
private theorem part10 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part9) (Route.bc part1))
private theorem part11 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part10)
private theorem part12 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part11)) (Route.bc part7))
private theorem part13 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part7) part12)
private theorem part14 : Route 2 5 5 1 10 0 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 6 2 2 0 (Route.bc (Route.ab part6)) (Route.bc part13)))
private theorem part15 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part16 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part15)) (Route.bc part7))
private theorem part17 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part7) part16)
private theorem part18 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part6)) (Route.bc part17)))
private theorem part19 : Route 2 5 10 1 20 9 0 :=
  (Route.split 2 5 5 5 1 0 10 10 4 5 0 (Route.bc part14) (Route.bc part18))
private theorem part20 : Route 4 5 10 2 19 18 0 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 1 1 9 9 0 0 19 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19)))))
private theorem part21 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part2)))
private theorem part22 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part21 part5)
private theorem part23 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part24 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part23))))
private theorem part25 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24))))
private theorem part26 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part23) (Route.bc part23)))
private theorem part27 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part23) (Route.bc part26))
private theorem part28 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab (Route.bc part27))))))
private theorem part29 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part25)) part28)
private theorem part30 : Route 2 5 5 1 10 1 3 :=
  (Route.bc (Route.split 2 5 2 3 1 0 3 7 1 2 1 (Route.bc (Route.ab part22)) (Route.bc part29)))
private theorem part31 : Route 4 5 5 2 9 1 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 1 0 3 4 9 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part14)))))
private theorem part32 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part6) (Route.bc part22)))
private theorem part33 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part34 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part33 part1)
private theorem part35 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part34) (Route.bc part34)))
private theorem part36 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part4) (Route.bc part4))
private theorem part37 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part36))))
private theorem part38 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part27)))))
private theorem part39 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part16)))
private theorem part40 : Route 3 4 5 0 3 4 7 :=
  (Route.split 3 4 2 3 0 0 2 1 1 3 7 (Route.bc (Route.ab part37)) (Route.bc part39))
private theorem part41 : Route 4 5 5 1 7 2 10 :=
  (Route.bc (Route.split 4 5 2 3 1 0 3 4 3 7 2 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part40))))
private theorem part42 : Route 4 5 10 3 16 17 0 :=
  (Route.split 4 5 5 5 2 1 9 7 7 10 0 (Route.bc part31) (Route.bc part41))
private theorem part43 : Route 4 10 10 5 35 0 15 :=
  (Route.split 4 10 5 5 2 3 19 16 0 0 15 (Route.bc part20) (Route.bc part42))
private theorem part44 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part6) (Route.bc part6)))
private theorem part45 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part21))
private theorem part46 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part26)) (Route.bc part45))
private theorem part47 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part25)) part46)
private theorem part48 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part49 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part48)) part1)
private theorem part50 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part49) (Route.bc part23)))
private theorem part51 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part50)) (Route.bc part7))
private theorem part52 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part7) part51)
private theorem part53 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part52))))
private theorem part54 : Route 4 5 5 1 11 1 8 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 7 4 4 1 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part53))))
private theorem part55 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part23)
private theorem part56 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part55))))
private theorem part57 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part56))))
private theorem part58 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part57))))
private theorem part59 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part56) (Route.bc part56)))
private theorem part60 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part33 part23)
private theorem part61 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part60) (Route.bc part60)))
private theorem part62 : Route 2 2 5 0 2 8 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 0 4 4 0 0 2 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part61)))))
private theorem part63 : Route 2 4 5 1 11 1 1 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 8 1 0 1 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part62))))
private theorem part64 : Route 3 4 5 1 11 3 1 :=
  (Route.ab (Route.bc (Route.split 4 5 1 2 0 1 2 1 0 1 11 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part63)))))
private theorem part65 : Route 4 5 5 1 7 1 11 :=
  (Route.split 4 5 2 3 0 1 4 3 0 1 11 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part64)))
private theorem part66 : Route 4 5 10 2 18 19 0 :=
  (Route.split 4 5 5 5 1 1 11 7 8 11 0 (Route.bc part54) (Route.bc part65))
private theorem part67 : Route 4 10 10 4 36 0 17 :=
  (Route.split 4 10 5 5 2 2 18 18 0 0 17 (Route.bc part66) (Route.bc part66))
private theorem part68 : Route 8 10 10 9 31 0 32 :=
  (Route.ab (Route.bc (Route.split 10 10 4 4 5 4 0 0 15 17 31 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part67)))))
private theorem part69 : Route 8 10 10 8 32 0 34 :=
  (Route.ab (Route.bc (Route.split 10 10 4 4 4 4 0 0 17 17 32 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part67)))))
private theorem part70 : Route 10 10 16 17 0 66 23 :=
  (Route.split 10 10 8 8 9 8 0 0 32 34 23 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part69)))
private theorem part71 : Route 2 5 8 1 4 7 3 :=
  (Route.split 2 5 4 4 1 0 2 2 3 4 3 (Route.bc part32) (Route.bc part44))
private theorem part72 : Route 2 5 16 2 8 14 2 :=
  (Route.split 2 5 8 8 1 1 4 4 7 7 2 part71 part71)
private theorem part73 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17))))
private theorem part74 : Route 3 5 8 0 4 12 6 :=
  (Route.split 3 5 4 4 0 0 2 2 6 6 6 (Route.bc part73) (Route.bc part73))
private theorem part75 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part25)) (Route.bc part45))
private theorem part76 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12)))
private theorem part77 : Route 3 4 5 3 1 3 3 :=
  (Route.split 3 4 2 3 1 2 1 0 1 2 3 (Route.bc (Route.ab part75)) (Route.bc part76))
private theorem part78 : Route 3 5 8 3 3 9 3 :=
  (Route.split 3 5 4 4 0 3 2 1 6 3 3 (Route.bc part73) (Route.bc part77))
private theorem part79 : Route 3 5 16 3 7 21 3 :=
  (Route.split 3 5 8 8 0 3 4 3 12 9 3 part74 part78)
private theorem part80 : Route 5 5 16 5 5 35 5 :=
  (Route.ab (Route.bc (Route.split 5 16 2 3 2 3 14 21 2 3 5 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part79)))))
private theorem part81 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part11))))
private theorem part82 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part7) (Route.bc part81))
private theorem part83 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 4 3 1 2 1 (Route.bc (Route.ab part36)) (Route.bc part82))
private theorem part84 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 1 0 7 12 1 0 3 (Route.bc part83) (Route.bc part58))
private theorem part85 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part3 part4)
private theorem part86 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part85) (Route.bc part85)))
private theorem part87 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part7) (Route.bc part7))
private theorem part88 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part75)))
private theorem part89 : Route 4 4 5 1 7 9 1 :=
  (Route.split 4 4 2 3 0 1 3 4 4 5 1 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part88)))
private theorem part90 : Route 4 5 8 2 18 2 6 :=
  (Route.split 4 5 4 4 1 1 9 9 1 1 6 (Route.bc (Route.ab part89)) (Route.bc (Route.ab part89)))
private theorem part91 : Route 5 6 8 3 3 17 9 :=
  (Route.bc (Route.split 5 8 2 4 1 2 1 2 3 6 17 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part90))))
private theorem part92 : Route 5 6 16 6 6 34 6 :=
  (Route.split 5 6 8 8 3 3 3 3 17 17 6 part91 part91)
private theorem part93 : Route 5 11 16 11 11 29 11 :=
  (Route.bc (Route.split 5 16 5 6 5 6 5 6 5 6 29 (Route.bc part80) (Route.bc part92)))
private theorem part94 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part26) (Route.bc part26))
private theorem part95 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94)))))
private theorem part96 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part95))))
private theorem part97 : Route 4 4 5 1 6 10 1 :=
  (Route.split 4 4 2 3 0 1 3 3 4 6 1 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part96)))
private theorem part98 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part5)) (Route.bc part12))
private theorem part99 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part15) (Route.bc part27))
private theorem part100 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part99)))))
private theorem part101 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part100))))
private theorem part102 : Route 4 5 7 2 11 1 9 :=
  (Route.split 4 5 3 4 1 1 5 6 0 1 9 (Route.bc (Route.ab part101)) (Route.bc part97))
private theorem part103 : Route 4 5 11 3 17 2 8 :=
  (Route.split 4 5 4 7 1 2 6 11 1 1 8 (Route.bc part97) part102)
private theorem part104 : Route 5 8 11 6 4 14 16 :=
  (Route.bc (Route.split 5 11 4 4 3 3 2 2 8 8 14 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part103))))
private theorem part105 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part23)) (Route.bc part24))
private theorem part106 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part105)) (Route.bc (Route.ab (Route.bc part105))))))
private theorem part107 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part5)) part106)
private theorem part108 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part98)))))
private theorem part109 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part107)) (Route.bc part108))
private theorem part110 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part48)
private theorem part111 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part110)
private theorem part112 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part111) (Route.bc (Route.ab part23))))
private theorem part113 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part2 part112)
private theorem part114 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part113)) (Route.bc part22)))
private theorem part115 : Route 2 5 5 1 3 3 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 1 2 2 2 3 (Route.bc part6) (Route.bc part114)))
private theorem part116 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part16))))
private theorem part117 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part16)) (Route.bc part116))
private theorem part118 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part47)) (Route.bc part117))
private theorem part119 : Route 5 5 5 2 2 7 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 1 3 4 4 7 2 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part118)))))
private theorem part120 : Route 5 5 8 3 3 18 6 :=
  (Route.split 5 5 3 5 1 2 1 2 7 11 6 (Route.bc (Route.ab part109)) (Route.bc part119))
private theorem part121 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part15))))
private theorem part122 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part5 part121)
private theorem part123 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part122) (Route.bc part122)))
private theorem part124 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc part39) (Route.bc part39))
private theorem part125 : Route 4 5 6 0 11 2 11 :=
  (Route.bc (Route.split 4 6 2 3 0 0 5 6 4 7 2 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part124))))
private theorem part126 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part5 part5)
private theorem part127 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part16 part12)
private theorem part128 : Route 2 5 6 1 10 1 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 4 6 2 2 1 (Route.bc (Route.ab part126)) (Route.bc part127)))
private theorem part129 : Route 4 5 6 2 9 2 8 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 1 1 4 4 9 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part128)))))
private theorem part130 : Route 5 6 8 2 4 19 9 :=
  (Route.split 5 6 4 4 0 2 2 2 11 8 9 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part129)))
private theorem part131 : Route 5 8 11 5 7 15 16 :=
  (Route.split 5 8 5 6 3 2 3 4 6 9 16 (Route.bc part120) (Route.bc part130))
private theorem part132 : Route 5 11 16 11 11 32 9 :=
  (Route.split 5 11 8 8 6 5 4 7 16 16 9 (Route.bc part104) (Route.bc part131))
private theorem part133 : Route 10 11 16 22 0 61 20 :=
  (Route.ab (Route.bc (Route.split 11 16 5 5 11 11 29 32 11 9 0 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part132)))))
private theorem part134 : Route 10 16 21 39 0 43 44 :=
  (Route.split 10 16 10 11 17 22 0 0 23 20 44 (Route.bc part70) (Route.bc part133))
private theorem part135 : Route 10 16 22 44 0 40 39 :=
  (Route.split 10 16 11 11 22 22 0 0 20 20 39 (Route.bc part133) (Route.bc part133))
private theorem part136 : Route 10 16 43 83 0 83 0 :=
  (Route.split 10 16 21 22 39 44 0 0 43 40 0 part134 part135)
private theorem part137 : Route 10 32 43 166 0 0 0 :=
  (Route.bc (Route.split 10 43 16 16 83 83 0 0 0 0 0 (Route.bc part136) (Route.bc part136)))
theorem route_10_32_43 : Route 10 32 43 166 0 0 0 := part137
private theorem part138 : Route 5 8 12 6 6 18 14 :=
  (Route.split 5 8 6 6 3 3 3 3 9 9 14 (Route.bc part91) (Route.bc part91))
private theorem part139 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 1 0 0 1 2 2 1 part81 part5)
private theorem part140 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part122) (Route.bc part139)))
private theorem part141 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part24) (Route.bc part112))
private theorem part142 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part87))))
private theorem part143 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))
private theorem part144 : Route 3 4 6 0 3 7 6 :=
  (Route.split 3 4 3 3 0 0 1 2 4 3 6 (Route.bc part142) (Route.bc part143))
private theorem part145 : Route 4 5 6 1 11 2 9 :=
  (Route.bc (Route.split 4 6 2 3 1 0 4 7 3 6 2 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part144))))
private theorem part146 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part23) (Route.bc part50))
private theorem part147 : Route 2 3 3 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part146)))))
private theorem part148 : Route 3 3 4 1 0 6 3 :=
  (Route.split 3 3 2 2 0 1 0 0 4 2 3 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part12)))
private theorem part149 : Route 3 4 6 1 1 6 6 :=
  (Route.split 3 4 3 3 0 1 1 0 3 3 6 (Route.bc part39) (Route.bc part148))
private theorem part150 : Route 4 5 6 1 11 1 10 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 6 4 6 1 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part149))))
private theorem part151 : Route 5 6 8 2 3 19 10 :=
  (Route.split 5 6 4 4 1 1 2 1 9 10 10 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part150)))
private theorem part152 : Route 4 5 6 2 10 0 9 :=
  (Route.split 4 5 3 3 1 1 5 5 0 0 9 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part101)))
private theorem part153 : Route 5 6 8 3 2 18 9 :=
  (Route.split 5 6 4 4 2 1 0 2 9 9 9 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part145)))
private theorem part154 : Route 5 8 12 5 5 19 16 :=
  (Route.split 5 8 6 6 2 3 3 2 10 9 16 (Route.bc part151) (Route.bc part153))
private theorem part155 : Route 5 12 16 11 11 30 13 :=
  (Route.split 5 12 8 8 6 5 6 5 14 16 13 (Route.bc part138) (Route.bc part154))
private theorem part156 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part121 part85)
private theorem part157 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part81 part85)
private theorem part158 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 1 1 1 2 5 (Route.bc part157) (Route.bc part156)))
private theorem part159 : Route 2 6 7 1 3 5 5 :=
  (Route.bc (Route.split 2 7 2 4 0 1 1 2 2 3 5 (Route.bc part156) (Route.bc part158)))
private theorem part160 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part116) part39)
private theorem part161 : Route 3 6 7 0 4 12 6 :=
  (Route.bc (Route.split 3 7 3 3 0 0 2 2 3 3 12 (Route.bc part160) (Route.bc part160)))
private theorem part162 : Route 5 6 7 1 3 17 11 :=
  (Route.ab (Route.bc (Route.split 6 7 2 3 1 0 5 12 5 6 3 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part161)))))
private theorem part163 : Route 3 4 5 2 8 4 0 :=
  (Route.bc (Route.split 3 5 2 2 1 1 4 4 0 0 4 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part98))))
private theorem part164 : Route 3 5 7 3 15 0 3 :=
  (Route.split 3 5 3 4 1 2 7 8 0 0 3 (Route.bc (Route.ab part108)) (Route.bc part163))
private theorem part165 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part15) (Route.bc part105))
private theorem part166 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part23)) (Route.bc part11))
private theorem part167 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part24) part166)
private theorem part168 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part165)))))
private theorem part169 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part168))))
private theorem part170 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part45) part28)
private theorem part171 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part5)) (Route.bc part16))
private theorem part172 : Route 3 4 5 1 8 4 2 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 5 1 1 4 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part171))))
private theorem part173 : Route 3 5 7 2 16 2 3 :=
  (Route.split 3 5 3 4 1 1 8 8 0 2 3 (Route.bc (Route.ab part169)) (Route.bc part172))
private theorem part174 : Route 5 6 7 5 2 13 6 :=
  (Route.bc (Route.split 5 7 3 3 3 2 0 2 3 3 13 (Route.bc (Route.ab part164)) (Route.bc (Route.ab part173))))
private theorem part175 : Route 5 7 12 6 5 17 12 :=
  (Route.split 5 7 6 6 1 5 3 2 11 6 12 (Route.bc part162) (Route.bc part174))
private theorem part176 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part108)))
private theorem part177 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part169)))
private theorem part178 : Route 5 5 6 2 1 9 12 :=
  (Route.split 5 5 3 3 1 1 0 1 5 4 12 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part177)))
private theorem part179 : Route 5 6 9 4 3 20 7 :=
  (Route.split 5 6 4 5 2 2 2 1 8 12 7 (Route.bc (Route.ab part129)) (Route.bc part178))
private theorem part180 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part181 : Route 2 2 4 0 0 4 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part180))))
private theorem part182 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part181 part6)
private theorem part183 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part3 part21)
private theorem part184 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 1 0 0 1 3 4 1 part183 part6)
private theorem part185 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 1 1 1 2 7 (Route.bc part184) (Route.bc part182)))
private theorem part186 : Route 2 6 9 1 3 7 5 :=
  (Route.bc (Route.split 2 9 2 4 0 1 1 2 2 3 7 (Route.bc part182) (Route.bc part185)))
private theorem part187 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part38)) (Route.bc part116))
private theorem part188 : Route 3 3 9 0 2 16 3 :=
  (Route.split 3 3 4 5 0 0 1 1 7 9 3 part39 part187)
private theorem part189 : Route 3 6 9 0 4 16 6 :=
  (Route.bc (Route.split 3 9 3 3 0 0 2 2 3 3 16 (Route.bc part188) (Route.bc part188)))
private theorem part190 : Route 5 6 9 1 3 23 11 :=
  (Route.ab (Route.bc (Route.split 6 9 2 3 1 0 7 16 5 6 3 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part189)))))
private theorem part191 : Route 5 9 12 5 6 18 19 :=
  (Route.split 5 9 6 6 4 1 3 3 7 11 19 (Route.bc part179) (Route.bc part190))
private theorem part192 : Route 5 12 16 11 11 31 12 :=
  (Route.split 5 12 7 9 6 5 5 6 12 19 12 (Route.bc part175) (Route.bc part191))
private theorem part193 : Route 10 12 16 22 0 61 25 :=
  (Route.ab (Route.bc (Route.split 12 16 5 5 11 11 30 31 13 12 0 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part192)))))
private theorem part194 : Route 10 16 23 44 0 45 39 :=
  (Route.split 10 16 11 12 22 22 0 0 20 25 39 (Route.bc part133) (Route.bc part193))
private theorem part195 : Route 10 16 44 83 0 88 0 :=
  (Route.split 10 16 21 23 39 44 0 0 43 45 0 part134 part194)
private theorem part196 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part55) (Route.bc part55)))
private theorem part197 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part196) (Route.bc part99))
private theorem part198 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part197)))))
private theorem part199 : Route 4 5 5 0 10 1 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 6 5 10 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part18)))))
private theorem part200 : Route 5 5 8 0 2 22 10 :=
  (Route.split 5 5 4 4 0 0 1 1 11 11 10 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part199)))
private theorem part201 : Route 2 2 9 1 2 6 1 :=
  (Route.split 2 2 4 5 0 1 1 1 3 3 1 part85 part22)
private theorem part202 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part121) (Route.bc part81))
private theorem part203 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part121) part16)
private theorem part204 : Route 2 3 9 1 3 6 2 :=
  (Route.split 2 3 4 5 1 0 0 3 3 3 2 part202 part203)
private theorem part205 : Route 2 5 9 2 5 5 3 :=
  (Route.bc (Route.split 2 9 2 3 1 1 2 3 1 2 5 (Route.bc part201) (Route.bc part204)))
private theorem part206 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part26) part27)
private theorem part207 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part206)))))
private theorem part208 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part81) part12)
private theorem part209 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 2 0 1 4 1 3 (Route.bc (Route.ab part207)) (Route.bc (Route.ab part208))))
private theorem part210 : Route 3 5 9 3 4 12 2 :=
  (Route.split 3 5 4 5 2 1 1 3 5 7 2 (Route.bc part209) (Route.bc part118))
private theorem part211 : Route 5 5 9 5 2 17 5 :=
  (Route.ab (Route.bc (Route.split 5 9 2 3 2 3 5 12 3 2 2 (Route.bc (Route.ab part205)) (Route.bc (Route.ab part210)))))
private theorem part212 : Route 5 5 17 5 4 39 5 :=
  (Route.split 5 5 8 9 0 5 2 2 22 17 5 part200 part211)
private theorem part213 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25)))
private theorem part214 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part213 part29)
private theorem part215 : Route 2 5 9 1 22 1 3 :=
  (Route.bc (Route.split 2 9 2 3 1 0 7 15 1 2 1 (Route.bc (Route.ab part184)) (Route.bc part214)))
private theorem part216 : Route 4 5 9 2 21 2 6 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 1 1 3 3 21 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part215)))))
private theorem part217 : Route 5 6 9 3 3 20 9 :=
  (Route.bc (Route.split 5 9 2 4 1 2 1 2 3 6 20 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part216))))
private theorem part218 : Route 5 6 17 6 5 38 6 :=
  (Route.split 5 6 8 9 3 3 2 3 18 20 6 part153 part217)
private theorem part219 : Route 5 11 17 11 9 33 11 :=
  (Route.bc (Route.split 5 17 5 6 5 6 4 5 5 6 33 (Route.bc part212) (Route.bc part218)))
private theorem part220 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part110))
private theorem part221 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part220)) (Route.bc part4))
private theorem part222 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 2 3 0 1 2 3 1 0 2 (Route.bc part221) part12)
private theorem part223 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 1 3 2 5 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part222))))
private theorem part224 : Route 4 5 5 2 8 1 8 :=
  (Route.bc (Route.split 4 5 2 3 1 1 3 5 3 5 1 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part223))))
private theorem part225 : Route 5 5 8 2 2 19 8 :=
  (Route.split 5 5 4 4 2 0 1 1 8 11 8 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part199)))
private theorem part226 : Route 5 8 11 4 6 17 17 :=
  (Route.split 5 8 5 6 2 2 2 4 8 9 17 (Route.bc part225) (Route.bc part130))
private theorem part227 : Route 3 5 9 2 21 3 3 :=
  (Route.split 3 5 4 5 1 1 8 13 2 1 3 (Route.bc part172) part177)
private theorem part228 : Route 5 5 9 3 4 20 6 :=
  (Route.bc (Route.split 5 9 2 3 1 2 1 3 3 3 20 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part227))))
private theorem part229 : Route 5 9 11 6 7 15 17 :=
  (Route.split 5 9 5 6 3 3 4 3 6 9 17 (Route.bc part228) (Route.bc part217))
private theorem part230 : Route 5 11 17 10 13 34 11 :=
  (Route.split 5 11 8 9 4 6 6 7 17 17 11 (Route.bc part226) (Route.bc part229))
private theorem part231 : Route 5 17 22 21 22 22 23 :=
  (Route.split 5 17 11 11 11 10 9 13 11 11 23 (Route.bc part219) (Route.bc part230))
private theorem part232 : Route 5 10 17 10 8 34 10 :=
  (Route.bc (Route.split 5 17 5 5 5 5 4 4 5 5 34 (Route.bc part212) (Route.bc part212)))
private theorem part233 : Route 5 6 8 4 4 16 7 :=
  (Route.split 5 6 4 4 2 2 2 2 8 8 7 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part129)))
private theorem part234 : Route 5 8 12 7 7 16 13 :=
  (Route.split 5 8 6 6 3 4 3 4 9 7 13 (Route.bc part91) (Route.bc part233))
private theorem part235 : Route 5 12 17 12 13 32 11 :=
  (Route.split 5 12 8 9 7 5 7 6 13 19 11 (Route.bc part234) (Route.bc part191))
private theorem part236 : Route 5 17 22 22 21 21 22 :=
  (Route.split 5 17 10 12 10 12 8 13 10 11 22 (Route.bc part232) (Route.bc part235))
private theorem part237 : Route 10 17 22 43 0 43 45 :=
  (Route.ab (Route.bc (Route.split 17 22 5 5 21 22 22 21 23 22 0 (Route.bc (Route.ab part231)) (Route.bc (Route.ab part236)))))
private theorem part238 : Route 4 5 8 2 20 2 5 :=
  (Route.split 4 5 4 4 1 1 10 10 1 1 5 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part97)))
private theorem part239 : Route 3 5 8 2 20 0 4 :=
  (Route.split 3 5 4 4 1 1 10 10 0 0 4 (Route.bc part101) (Route.bc part101))
private theorem part240 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part181 part85)
private theorem part241 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part240) (Route.bc part240)))
private theorem part242 : Route 3 4 4 0 0 4 8 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 0 4 4 4 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part95))))
private theorem part243 : Route 3 4 8 1 1 14 3 :=
  (Route.split 3 4 4 4 0 1 0 1 8 6 3 (Route.bc part242) (Route.bc part96))
private theorem part244 : Route 4 5 8 1 21 1 7 :=
  (Route.bc (Route.split 4 8 2 3 0 1 7 14 4 3 1 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part243))))
private theorem part245 : Route 5 7 8 3 1 19 11 :=
  (Route.bc (Route.split 5 8 3 4 2 1 0 1 4 7 19 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part244))))
private theorem part246 : Route 5 8 11 5 3 16 17 :=
  (Route.split 5 8 4 7 2 3 2 1 5 11 17 (Route.bc (Route.ab part238)) (Route.bc part245))
private theorem part247 : Route 5 11 17 11 10 34 10 :=
  (Route.split 5 11 8 9 5 6 3 7 17 17 10 (Route.bc part246) (Route.bc part229))
private theorem part248 : Route 2 5 8 0 4 8 4 :=
  (Route.split 2 5 4 4 0 0 2 2 4 4 4 (Route.bc part44) (Route.bc part44))
private theorem part249 : Route 2 3 8 1 13 1 1 :=
  (Route.split 2 3 4 4 0 1 8 5 0 1 1 part213 part75)
private theorem part250 : Route 3 3 8 0 2 14 3 :=
  (Route.split 3 3 4 4 0 0 1 1 7 7 3 part39 part39)
private theorem part251 : Route 3 5 8 1 3 13 4 :=
  (Route.bc (Route.split 3 8 2 3 1 0 1 2 1 3 13 (Route.bc (Route.ab part249)) (Route.bc part250)))
private theorem part252 : Route 5 5 8 1 3 21 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 0 1 8 13 4 4 3 (Route.bc (Route.ab part248)) (Route.bc (Route.ab part251)))))
private theorem part253 : Route 5 5 17 4 7 41 5 :=
  (Route.split 5 5 8 9 1 3 3 4 21 20 5 part252 part228)
private theorem part254 : Route 5 6 17 6 7 39 5 :=
  (Route.split 5 6 8 9 2 4 4 3 19 20 5 part130 part179)
private theorem part255 : Route 5 11 17 10 14 35 10 :=
  (Route.bc (Route.split 5 17 5 6 4 6 7 7 5 5 35 (Route.bc part253) (Route.bc part254)))
private theorem part256 : Route 5 17 22 21 24 20 24 :=
  (Route.split 5 17 11 11 11 10 10 14 10 10 24 (Route.bc part247) (Route.bc part255))
private theorem part257 : Route 2 5 17 2 41 2 2 :=
  (Route.split 2 5 8 9 1 1 19 22 1 1 2 part84 part215)
private theorem part258 : Route 3 4 5 0 12 6 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 6 6 0 0 6 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100))))
private theorem part259 : Route 3 5 8 1 22 0 5 :=
  (Route.split 3 5 4 4 0 1 12 10 0 0 5 (Route.bc part258) (Route.bc part101))
private theorem part260 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part5) part28)
private theorem part261 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part28))))
private theorem part262 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part46)) part261)
private theorem part263 : Route 3 5 5 1 8 3 5 :=
  (Route.bc (Route.split 3 5 2 3 0 1 4 4 2 3 3 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part262))))
private theorem part264 : Route 3 5 9 2 18 3 4 :=
  (Route.split 3 5 4 5 1 1 10 8 0 3 4 (Route.bc part101) part263)
private theorem part265 : Route 3 5 17 3 40 3 3 :=
  (Route.split 3 5 8 9 1 2 22 18 0 3 3 part259 part264)
private theorem part266 : Route 5 5 17 5 5 38 5 :=
  (Route.bc (Route.split 5 17 2 3 2 3 2 3 2 3 38 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part265))))
private theorem part267 : Route 5 6 17 6 6 37 6 :=
  (Route.bc (Route.split 5 17 3 3 3 3 3 3 3 3 37 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part265))))
private theorem part268 : Route 5 11 17 11 11 32 11 :=
  (Route.bc (Route.split 5 17 5 6 5 6 5 6 5 6 32 (Route.bc part266) (Route.bc part267)))
private theorem part269 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part33)
private theorem part270 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part269) (Route.bc part269)))
private theorem part271 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part269) (Route.bc part270))
private theorem part272 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part271)) (Route.bc (Route.ab (Route.bc part271))))))
private theorem part273 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part272 part16)
private theorem part274 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part12))))
private theorem part275 : Route 3 3 6 1 2 7 3 :=
  (Route.split 3 3 3 3 0 1 2 0 3 4 3 part261 (Route.bc part274))
private theorem part276 : Route 3 5 6 1 11 2 6 :=
  (Route.bc (Route.split 3 6 2 3 0 1 4 7 3 3 2 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part275))))
private theorem part277 : Route 5 6 7 3 2 15 9 :=
  (Route.split 5 6 3 4 1 2 2 0 6 9 9 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part152)))
private theorem part278 : Route 2 5 6 1 3 5 3 :=
  (Route.split 2 5 2 4 0 1 1 2 2 3 3 (Route.bc part6) (Route.bc part32))
private theorem part279 : Route 2 6 10 2 6 6 4 :=
  (Route.split 2 6 5 5 1 1 3 3 3 3 4 (Route.bc part278) (Route.bc part278))
private theorem part280 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc part187) (Route.bc part187))
private theorem part281 : Route 3 4 5 2 2 6 2 :=
  (Route.bc (Route.split 3 5 2 2 1 1 1 1 1 1 6 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part47))))
private theorem part282 : Route 3 5 6 3 3 3 5 :=
  (Route.split 3 5 2 4 1 2 1 2 1 2 5 (Route.bc (Route.ab part47)) (Route.bc part281))
private theorem part283 : Route 3 6 10 3 5 14 3 :=
  (Route.split 3 6 5 5 0 3 2 3 9 5 3 (Route.bc part280) (Route.bc part282))
private theorem part284 : Route 5 6 10 5 3 20 7 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 2 3 6 14 4 3 3 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part283)))))
private theorem part285 : Route 5 6 17 8 5 35 4 :=
  (Route.split 5 6 7 10 3 5 2 3 15 20 4 part277 part284)
private theorem part286 : Route 5 11 17 13 10 30 9 :=
  (Route.bc (Route.split 5 17 5 6 5 8 5 5 5 4 30 (Route.bc part266) (Route.bc part285)))
private theorem part287 : Route 5 17 22 24 21 20 19 :=
  (Route.split 5 17 11 11 11 13 11 10 11 9 19 (Route.bc part268) (Route.bc part286))
private theorem part288 : Route 10 17 22 45 0 40 43 :=
  (Route.ab (Route.bc (Route.split 17 22 5 5 21 24 20 20 24 19 0 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part287)))))
private theorem part289 : Route 10 17 44 88 0 83 0 :=
  (Route.split 10 17 22 22 43 45 0 0 43 40 0 part237 part288)
private theorem part290 : Route 10 33 44 171 0 0 0 :=
  (Route.bc (Route.split 10 44 16 17 83 88 0 0 0 0 0 (Route.bc part195) (Route.bc part289)))
theorem route_10_33_44 : Route 10 33 44 171 0 0 0 := part290
private theorem part291 : Route 5 17 23 23 22 22 21 :=
  (Route.split 5 17 11 12 11 12 9 13 11 11 21 (Route.bc part219) (Route.bc part235))
private theorem part292 : Route 5 17 45 44 44 44 0 :=
  (Route.split 5 17 22 23 21 23 22 22 22 22 0 part231 part291)
private theorem part293 : Route 5 34 45 88 88 0 0 :=
  (Route.bc (Route.split 5 45 17 17 44 44 44 44 0 0 0 (Route.bc part292) (Route.bc part292)))
private theorem part294 : Route 10 34 45 176 0 0 0 :=
  (Route.ab (Route.bc (Route.split 34 45 5 5 88 88 0 0 0 0 0 (Route.bc (Route.ab part293)) (Route.bc (Route.ab part293)))))
theorem route_10_34_45 : Route 10 34 45 176 0 0 0 := part294
private theorem part295 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part5 part85)
private theorem part296 : Route 2 4 7 0 4 5 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 2 2 2 2 5 (Route.bc part295) (Route.bc part295)))
private theorem part297 : Route 3 4 7 1 3 7 5 :=
  (Route.split 3 4 3 4 0 1 2 1 3 4 5 (Route.bc part143) part88)
private theorem part298 : Route 4 5 7 1 12 3 9 :=
  (Route.bc (Route.split 4 7 2 3 0 1 5 7 4 5 3 (Route.bc (Route.ab part296)) (Route.bc (Route.ab part297))))
private theorem part299 : Route 5 7 8 3 4 18 10 :=
  (Route.split 5 7 4 4 2 1 1 3 9 9 10 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part298)))
private theorem part300 : Route 5 8 13 6 6 19 15 :=
  (Route.split 5 8 6 7 3 3 2 4 9 10 15 (Route.bc part153) (Route.bc part299))
private theorem part301 : Route 1 4 5 0 8 3 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 4 4 0 0 3 (Route.bc part196) (Route.bc part196)))
private theorem part302 : Route 1 5 7 0 14 0 3 :=
  (Route.split 1 5 3 4 0 0 6 8 0 0 3 (Route.bc part99) (Route.bc part301))
private theorem part303 : Route 2 5 7 0 14 0 6 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 0 0 3 3 14 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part302)))))
private theorem part304 : Route 4 5 7 0 14 0 12 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 0 0 0 6 6 14 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part303)))))
private theorem part305 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part121) (Route.bc part7))
private theorem part306 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part272 part305)
private theorem part307 : Route 2 5 7 0 5 5 5 :=
  (Route.bc (Route.split 2 7 2 3 0 0 2 3 2 3 5 (Route.bc part295) (Route.bc part306)))
private theorem part308 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part16 part87)
private theorem part309 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part12)) part261)
private theorem part310 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part12)) part309)
private theorem part311 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab part308)) (Route.bc part310)))
private theorem part312 : Route 5 5 7 2 3 12 10 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 0 2 5 7 5 5 3 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part311)))))
private theorem part313 : Route 5 7 9 2 3 22 12 :=
  (Route.split 5 7 4 5 0 2 0 3 12 10 12 (Route.bc (Route.ab part304)) (Route.bc part312))
private theorem part314 : Route 5 9 13 6 6 19 18 :=
  (Route.split 5 9 6 7 4 2 3 3 7 12 18 (Route.bc part179) (Route.bc part313))
private theorem part315 : Route 5 13 17 12 12 33 13 :=
  (Route.split 5 13 8 9 6 6 6 6 15 18 13 (Route.bc part300) (Route.bc part314))
private theorem part316 : Route 5 17 24 23 22 23 22 :=
  (Route.split 5 17 11 13 11 12 10 12 10 13 22 (Route.bc part247) (Route.bc part315))
private theorem part317 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part87)) part88)
private theorem part318 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part317))))
private theorem part319 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part5) (Route.bc part5))
private theorem part320 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part23)) (Route.bc part112))
private theorem part321 : Route 2 3 3 0 4 1 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 2 1 4 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part320)))))
private theorem part322 : Route 3 3 4 1 1 5 3 :=
  (Route.split 3 3 2 2 1 0 0 1 2 3 3 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part321)))
private theorem part323 : Route 3 4 5 1 9 5 1 :=
  (Route.split 3 4 2 3 0 1 4 5 2 3 1 (Route.bc (Route.ab part319)) (Route.bc (Route.ab part322)))
private theorem part324 : Route 3 4 5 1 9 6 0 :=
  (Route.split 3 4 2 3 1 0 3 6 2 4 0 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part142)))
private theorem part325 : Route 4 5 6 2 11 1 8 :=
  (Route.split 4 5 3 3 1 1 5 6 1 0 8 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part324)))
private theorem part326 : Route 5 6 8 3 2 17 10 :=
  (Route.split 5 6 4 4 1 2 1 1 9 8 10 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part325)))
private theorem part327 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part15)
private theorem part328 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part327)) (Route.bc (Route.ab part327))))
private theorem part329 : Route 2 5 5 0 13 0 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 5 8 2 3 0 (Route.bc (Route.ab part328)) (Route.bc part52)))
private theorem part330 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part82))))
private theorem part331 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part95)) (Route.bc part330))
private theorem part332 : Route 4 5 5 1 12 1 7 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 8 4 3 1 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part331))))
private theorem part333 : Route 5 5 6 1 1 12 12 :=
  (Route.split 5 5 2 4 0 1 0 1 5 7 12 (Route.bc (Route.ab part329)) (Route.bc (Route.ab part332)))
private theorem part334 : Route 5 6 9 2 2 21 11 :=
  (Route.split 5 6 4 5 1 1 1 1 9 12 11 (Route.bc (Route.ab part318)) (Route.bc part333))
private theorem part335 : Route 5 6 17 5 4 38 8 :=
  (Route.split 5 6 8 9 3 2 2 2 17 21 8 part326 part334)
private theorem part336 : Route 5 12 17 11 10 32 14 :=
  (Route.bc (Route.split 5 17 6 6 6 5 6 4 6 8 32 (Route.bc part267) (Route.bc part335)))
private theorem part337 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part220 part2)
private theorem part338 : Route 2 3 4 0 2 3 3 :=
  (Route.bc (Route.split 2 4 1 2 0 0 1 1 1 2 3 (Route.bc (Route.ab part337)) (Route.bc part85)))
private theorem part339 : Route 2 3 8 1 2 6 2 :=
  (Route.split 2 3 4 4 1 0 0 2 3 3 2 part202 part338)
private theorem part340 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 1 2 7 6 3 part39 part143)
private theorem part341 : Route 3 5 8 1 19 2 5 :=
  (Route.bc (Route.split 3 8 2 3 1 0 6 13 2 3 2 (Route.bc (Route.ab part339)) (Route.bc (Route.ab part340))))
private theorem part342 : Route 2 3 5 0 2 4 3 :=
  (Route.bc (Route.split 2 5 1 2 0 0 1 1 1 2 4 (Route.bc (Route.ab part113)) (Route.bc part6)))
private theorem part343 : Route 2 3 9 1 2 7 2 :=
  (Route.split 2 3 4 5 1 0 0 2 3 4 2 part202 part342)
private theorem part344 : Route 3 3 9 0 3 15 3 :=
  (Route.split 3 3 4 5 0 0 1 2 7 8 3 part39 part117)
private theorem part345 : Route 3 5 9 1 22 2 5 :=
  (Route.bc (Route.split 3 9 2 3 1 0 7 15 2 3 2 (Route.bc (Route.ab part343)) (Route.bc (Route.ab part344))))
private theorem part346 : Route 3 5 17 2 41 4 4 :=
  (Route.split 3 5 8 9 1 1 19 22 2 2 4 part341 part345)
private theorem part347 : Route 5 6 17 5 7 38 7 :=
  (Route.bc (Route.split 5 17 3 3 2 3 4 3 4 3 38 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part265))))
private theorem part348 : Route 5 12 17 11 13 32 13 :=
  (Route.bc (Route.split 5 17 6 6 6 5 6 7 6 7 32 (Route.bc part267) (Route.bc part347)))
private theorem part349 : Route 5 17 24 22 23 27 21 :=
  (Route.split 5 17 12 12 11 11 10 13 14 13 21 (Route.bc part336) (Route.bc part348))
private theorem part350 : Route 10 17 24 45 0 50 43 :=
  (Route.ab (Route.bc (Route.split 17 24 5 5 23 22 23 27 22 21 0 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part349)))))
private theorem part351 : Route 10 17 46 88 0 93 0 :=
  (Route.split 10 17 22 24 43 45 0 0 43 50 0 part237 part350)
private theorem part352 : Route 5 5 6 2 2 14 7 :=
  (Route.split 5 5 3 3 1 1 1 1 7 7 7 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part109)))
private theorem part353 : Route 5 5 9 3 3 21 6 :=
  (Route.split 5 5 3 6 1 2 1 2 7 14 6 (Route.bc (Route.ab part109)) part352)
private theorem part354 : Route 5 9 11 7 6 13 17 :=
  (Route.split 5 9 5 6 3 4 3 3 6 7 17 (Route.bc part353) (Route.bc part179))
private theorem part355 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part18)))))
private theorem part356 : Route 3 5 6 2 10 0 6 :=
  (Route.split 3 5 3 3 1 1 5 5 0 0 6 (Route.bc part108) (Route.bc part108))
private theorem part357 : Route 3 5 11 2 20 1 6 :=
  (Route.split 3 5 5 6 0 2 10 10 1 0 6 part355 part356)
private theorem part358 : Route 5 6 11 4 2 18 12 :=
  (Route.bc (Route.split 5 11 3 3 2 2 1 1 6 6 18 (Route.bc (Route.ab part357)) (Route.bc (Route.ab part357))))
private theorem part359 : Route 5 9 11 6 3 16 18 :=
  (Route.bc (Route.split 5 11 3 6 2 4 1 2 6 12 16 (Route.bc (Route.ab part357)) (Route.bc part358)))
private theorem part360 : Route 5 9 22 13 9 29 11 :=
  (Route.split 5 9 11 11 7 6 6 3 13 16 11 part354 part359)
private theorem part361 : Route 5 9 22 12 14 30 11 :=
  (Route.split 5 9 11 11 6 6 7 7 15 15 11 part229 part229)
private theorem part362 : Route 5 18 22 25 23 17 22 :=
  (Route.bc (Route.split 5 22 9 9 13 12 9 14 11 11 17 (Route.bc part360) (Route.bc part361)))
private theorem part363 : Route 2 5 18 2 44 2 2 :=
  (Route.split 2 5 9 9 1 1 22 22 1 1 2 part215 part215)
private theorem part364 : Route 3 3 5 0 6 9 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 0 3 6 0 0 6 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part100)))))
private theorem part365 : Route 3 5 5 0 15 0 6 :=
  (Route.split 3 5 2 3 0 0 6 9 0 0 6 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part364)))
private theorem part366 : Route 3 5 9 1 25 0 5 :=
  (Route.split 3 5 4 5 1 0 10 15 0 0 5 (Route.bc part101) part365)
private theorem part367 : Route 3 5 18 3 43 3 3 :=
  (Route.split 3 5 9 9 2 1 18 25 3 0 3 part264 part366)
private theorem part368 : Route 5 5 18 5 5 41 5 :=
  (Route.bc (Route.split 5 18 2 3 2 3 2 3 2 3 41 (Route.bc (Route.ab part363)) (Route.bc (Route.ab part367))))
private theorem part369 : Route 5 6 18 6 6 40 6 :=
  (Route.bc (Route.split 5 18 3 3 3 3 3 3 3 3 40 (Route.bc (Route.ab part367)) (Route.bc (Route.ab part367))))
private theorem part370 : Route 5 11 18 11 11 35 11 :=
  (Route.bc (Route.split 5 18 5 6 5 6 5 6 5 6 35 (Route.bc part368) (Route.bc part369)))
private theorem part371 : Route 5 11 18 12 14 34 9 :=
  (Route.split 5 11 9 9 6 6 7 7 17 17 9 (Route.bc part229) (Route.bc part229))
private theorem part372 : Route 5 18 22 23 25 20 23 :=
  (Route.split 5 18 11 11 11 12 11 14 11 9 23 (Route.bc part370) (Route.bc part371))
private theorem part373 : Route 10 18 22 48 0 37 45 :=
  (Route.ab (Route.bc (Route.split 18 22 5 5 25 23 17 20 22 23 0 (Route.bc (Route.ab part362)) (Route.bc (Route.ab part372)))))
private theorem part374 : Route 5 9 12 6 6 18 17 :=
  (Route.split 5 9 6 6 3 3 3 3 9 9 17 (Route.bc part217) (Route.bc part217))
private theorem part375 : Route 5 9 24 12 12 36 11 :=
  (Route.split 5 9 12 12 6 6 6 6 18 18 11 part374 part374)
private theorem part376 : Route 9 10 24 24 72 0 22 :=
  (Route.bc (Route.split 9 24 5 5 12 12 36 36 11 11 0 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part375))))
private theorem part377 : Route 4 5 12 2 21 2 9 :=
  (Route.split 4 5 5 7 0 2 10 11 1 1 9 part199 part102)
private theorem part378 : Route 4 5 12 2 24 2 8 :=
  (Route.split 4 5 6 6 1 1 12 12 1 1 8 part318 part318)
private theorem part379 : Route 4 10 12 4 45 0 17 :=
  (Route.bc (Route.split 4 12 5 5 2 2 21 24 9 8 0 (Route.bc part377) (Route.bc part378)))
private theorem part380 : Route 2 4 12 1 4 9 3 :=
  (Route.split 2 4 6 6 1 0 2 2 4 5 3 part140 part123)
private theorem part381 : Route 4 4 12 2 3 18 6 :=
  (Route.ab (Route.bc (Route.split 4 12 2 2 1 1 9 9 3 3 3 (Route.bc (Route.ab part380)) (Route.bc (Route.ab part380)))))
private theorem part382 : Route 4 6 6 1 13 1 12 :=
  (Route.bc (Route.split 4 6 3 3 0 1 6 7 7 5 1 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part317))))
private theorem part383 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35)))))
private theorem part384 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part4 part21)
private theorem part385 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part384)))
private theorem part386 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part33) (Route.bc part33))
private theorem part387 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part386)) part7)
private theorem part388 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part387) (Route.bc part387))
private theorem part389 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part85))))
private theorem part390 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part388)) (Route.bc (Route.ab part389))))
private theorem part391 : Route 4 4 6 1 2 7 8 :=
  (Route.split 4 4 2 4 1 0 1 1 1 6 8 (Route.bc (Route.ab part385)) part390)
private theorem part392 : Route 4 6 6 2 11 1 11 :=
  (Route.bc (Route.split 4 6 2 4 1 1 4 7 3 8 1 (Route.bc (Route.ab part140)) (Route.bc (Route.ab part391))))
private theorem part393 : Route 4 6 12 3 24 2 10 :=
  (Route.split 4 6 6 6 1 2 13 11 1 1 10 part382 part392)
private theorem part394 : Route 4 10 12 5 42 0 16 :=
  (Route.bc (Route.split 4 12 4 6 2 3 18 24 6 10 0 (Route.bc (Route.ab part381)) (Route.bc part393)))
private theorem part395 : Route 4 10 24 9 87 0 12 :=
  (Route.split 4 10 12 12 4 5 45 42 0 0 12 part379 part394)
private theorem part396 : Route 5 5 8 2 2 14 11 :=
  (Route.split 5 5 4 4 1 1 1 1 7 7 11 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part332)))
private theorem part397 : Route 5 5 12 3 3 21 10 :=
  (Route.split 5 5 4 8 1 2 1 2 7 14 10 (Route.bc (Route.ab part332)) part396)
private theorem part398 : Route 5 5 24 6 6 42 7 :=
  (Route.split 5 5 12 12 3 3 3 3 21 21 7 part397 part397)
private theorem part399 : Route 5 10 24 12 84 0 14 :=
  (Route.bc (Route.split 5 24 5 5 6 6 42 42 7 7 0 (Route.bc (Route.ab part398)) (Route.bc (Route.ab part398))))
private theorem part400 : Route 9 10 24 21 75 0 26 :=
  (Route.ab (Route.bc (Route.split 10 24 4 5 9 12 0 0 12 14 75 (Route.bc (Route.ab part395)) (Route.bc (Route.ab part399)))))
private theorem part401 : Route 10 18 24 45 0 51 48 :=
  (Route.bc (Route.split 10 24 9 9 24 21 0 0 22 26 51 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part400))))
private theorem part402 : Route 10 18 46 93 0 88 0 :=
  (Route.split 10 18 22 24 48 45 0 0 37 51 0 part373 part401)
private theorem part403 : Route 10 35 46 181 0 0 0 :=
  (Route.bc (Route.split 10 46 17 18 88 93 0 0 0 0 0 (Route.bc part351) (Route.bc part402)))
theorem route_10_35_46 : Route 10 35 46 181 0 0 0 := part403
private theorem part404 : Route 5 5 9 2 3 21 8 :=
  (Route.bc (Route.split 5 9 2 3 1 1 1 2 3 5 21 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part345))))
private theorem part405 : Route 5 9 11 5 6 17 18 :=
  (Route.split 5 9 5 6 2 3 3 3 8 9 18 (Route.bc part404) (Route.bc part217))
private theorem part406 : Route 5 11 18 11 9 36 11 :=
  (Route.split 5 11 9 9 5 6 6 3 18 18 11 (Route.bc part405) (Route.bc part359))
private theorem part407 : Route 5 11 36 22 20 71 0 :=
  (Route.split 5 11 18 18 11 11 9 11 36 35 0 part406 part370)
private theorem part408 : Route 2 6 9 2 3 6 4 :=
  (Route.bc (Route.split 2 9 2 4 1 1 1 2 1 3 6 (Route.bc part184) (Route.bc part185)))
private theorem part409 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part112)) (Route.bc part45)))
private theorem part410 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part409))))
private theorem part411 : Route 3 3 5 1 1 8 2 :=
  (Route.split 3 3 2 3 0 1 0 1 4 4 2 (Route.bc (Route.ab part38)) (Route.bc part410))
private theorem part412 : Route 3 5 6 1 2 5 8 :=
  (Route.split 3 5 3 3 0 1 1 1 3 2 8 (Route.bc part187) (Route.bc part411))
private theorem part413 : Route 3 6 9 1 4 15 5 :=
  (Route.split 3 6 4 5 0 1 2 2 7 8 5 (Route.bc part124) (Route.bc part412))
private theorem part414 : Route 5 6 9 3 2 21 9 :=
  (Route.ab (Route.bc (Route.split 6 9 2 3 2 1 6 15 4 5 2 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part413)))))
private theorem part415 : Route 5 6 18 6 5 41 6 :=
  (Route.split 5 6 9 9 3 3 3 2 20 21 6 part217 part414)
private theorem part416 : Route 5 6 36 12 11 81 0 :=
  (Route.split 5 6 18 18 6 6 6 5 40 41 0 part369 part415)
private theorem part417 : Route 5 12 36 24 22 69 0 :=
  (Route.bc (Route.split 5 36 6 6 12 12 11 11 0 0 69 (Route.bc part416) (Route.bc part416)))
private theorem part418 : Route 5 23 36 46 42 47 0 :=
  (Route.bc (Route.split 5 36 11 12 22 24 20 22 0 0 47 (Route.bc part407) (Route.bc part417)))
private theorem part419 : Route 5 7 9 4 5 19 9 :=
  (Route.bc (Route.split 5 9 3 4 2 2 3 2 3 6 19 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part216))))
private theorem part420 : Route 5 9 13 7 8 18 16 :=
  (Route.split 5 9 6 7 3 4 3 5 9 9 16 (Route.bc part217) (Route.bc part419))
private theorem part421 : Route 5 13 18 14 16 32 11 :=
  (Route.split 5 13 9 9 7 7 8 8 16 16 11 (Route.bc part420) (Route.bc part420))
private theorem part422 : Route 5 18 24 25 27 22 21 :=
  (Route.split 5 18 11 13 11 14 11 16 11 11 21 (Route.bc part370) (Route.bc part421))
private theorem part423 : Route 5 9 24 12 9 35 12 :=
  (Route.split 5 9 11 13 6 6 3 6 16 19 12 part359 part314)
private theorem part424 : Route 4 5 5 0 10 2 10 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 1 1 5 5 10 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18)))))
private theorem part425 : Route 5 5 5 0 2 10 13 :=
  (Route.bc (Route.split 5 5 2 3 0 0 1 1 5 8 10 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part355))))
private theorem part426 : Route 5 5 9 0 4 23 10 :=
  (Route.split 5 5 4 5 0 0 2 2 10 13 10 (Route.bc (Route.ab part424)) (Route.bc part425))
private theorem part427 : Route 5 9 11 3 7 19 20 :=
  (Route.split 5 9 5 6 0 3 4 3 10 9 20 (Route.bc part426) (Route.bc part217))
private theorem part428 : Route 5 9 24 10 15 37 13 :=
  (Route.split 5 9 11 13 3 7 7 8 19 18 13 part427 part420)
private theorem part429 : Route 5 18 24 22 24 25 25 :=
  (Route.bc (Route.split 5 24 9 9 12 10 9 15 12 13 25 (Route.bc part423) (Route.bc part428)))
private theorem part430 : Route 5 24 36 47 51 46 0 :=
  (Route.split 5 24 18 18 25 22 27 24 21 25 0 (Route.bc part422) (Route.bc part429))
private theorem part431 : Route 5 36 47 93 93 0 0 :=
  (Route.split 5 36 23 24 46 47 42 51 0 0 0 (Route.bc part418) (Route.bc part430))
private theorem part432 : Route 10 36 47 186 0 0 0 :=
  (Route.ab (Route.bc (Route.split 36 47 5 5 93 93 0 0 0 0 0 (Route.bc (Route.ab part431)) (Route.bc (Route.ab part431)))))
theorem route_10_36_47 : Route 10 36 47 186 0 0 0 := part432
private theorem part433 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part4) (Route.ab (Route.bc part4)))
private theorem part434 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 5 3 0 1 3 (Route.bc (Route.ab part387)) (Route.bc part433))
private theorem part435 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part387)) part434)
private theorem part436 : Route 4 4 6 0 2 13 6 :=
  (Route.bc (Route.split 4 6 2 2 0 0 1 1 3 3 13 (Route.bc (Route.ab part435)) (Route.bc (Route.ab part435))))
private theorem part437 : Route 4 6 6 0 3 9 13 :=
  (Route.split 4 6 2 4 0 0 1 2 3 6 13 (Route.bc (Route.ab part435)) (Route.bc part436))
private theorem part438 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 1 0 3 3 2 3 0 (Route.bc part12) (Route.bc part16))
private theorem part439 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part15) (Route.bc part15))
private theorem part440 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 2 4 0 0 3 6 1 2 0 (Route.bc part15) part439)
private theorem part441 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part440)) (Route.bc (Route.ab part440)))))
private theorem part442 : Route 2 6 6 1 15 0 5 :=
  (Route.split 2 6 3 3 1 0 6 9 0 0 5 (Route.bc part438) (Route.bc part441))
private theorem part443 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part2) (Route.bc part2))
private theorem part444 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part443) (Route.bc part443))
private theorem part445 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part444)) (Route.bc (Route.ab part434)))))
private theorem part446 : Route 3 4 6 1 11 7 0 :=
  (Route.split 3 4 2 4 1 0 3 8 2 5 0 (Route.bc (Route.ab part202)) (Route.bc part445))
private theorem part447 : Route 4 6 6 2 14 0 10 :=
  (Route.split 4 6 3 3 1 1 7 7 0 0 10 (Route.bc (Route.ab part446)) (Route.bc (Route.ab part446)))
private theorem part448 : Route 6 6 6 3 0 13 15 :=
  (Route.bc (Route.split 6 6 2 4 1 2 0 0 5 10 13 (Route.bc (Route.ab part442)) (Route.bc (Route.ab part447))))
private theorem part449 : Route 6 6 10 3 22 28 0 :=
  (Route.split 6 6 4 6 0 3 9 13 13 15 0 (Route.bc (Route.ab part437)) (Route.bc (Route.ab part448)))
private theorem part450 : Route 6 10 12 6 44 0 25 :=
  (Route.split 6 10 6 6 3 3 22 22 0 0 25 (Route.bc part449) (Route.bc part449))
private theorem part451 : Route 5 6 6 3 3 8 12 :=
  (Route.bc (Route.split 5 6 2 4 1 2 1 2 4 8 8 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part129))))
private theorem part452 : Route 3 5 6 2 8 0 7 :=
  (Route.split 3 5 3 3 1 1 4 4 0 0 7 (Route.bc part169) (Route.bc part169))
private theorem part453 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part15)) (Route.bc part81))
private theorem part454 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part16 part453)
private theorem part455 : Route 3 3 6 0 4 6 4 :=
  (Route.split 3 3 3 3 0 0 2 2 3 3 4 part261 part261)
private theorem part456 : Route 3 5 6 1 9 3 6 :=
  (Route.bc (Route.split 3 6 2 3 1 0 3 6 2 4 3 (Route.bc (Route.ab part454)) (Route.bc (Route.ab part455))))
private theorem part457 : Route 5 6 6 3 3 7 13 :=
  (Route.bc (Route.split 5 6 3 3 2 1 0 3 7 6 7 (Route.bc (Route.ab part452)) (Route.bc (Route.ab part456))))
private theorem part458 : Route 6 6 10 6 15 25 0 :=
  (Route.split 6 6 5 5 3 3 8 7 12 13 0 (Route.bc (Route.ab part451)) (Route.bc (Route.ab part457)))
private theorem part459 : Route 6 10 12 9 37 0 22 :=
  (Route.split 6 10 6 6 6 3 15 22 0 0 22 (Route.bc part458) (Route.bc part449))
private theorem part460 : Route 6 10 24 15 81 0 16 :=
  (Route.split 6 10 12 12 6 9 44 37 0 0 16 part450 part459)
private theorem part461 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part81)))
private theorem part462 : Route 3 4 6 1 11 1 4 :=
  (Route.split 3 4 2 4 1 0 3 8 0 1 4 (Route.bc (Route.ab part461)) part445)
private theorem part463 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part116) (Route.bc part116))
private theorem part464 : Route 3 3 6 1 1 8 3 :=
  (Route.split 3 3 2 4 1 0 0 1 2 6 3 (Route.bc (Route.ab part12)) part142)
private theorem part465 : Route 3 6 6 1 18 1 6 :=
  (Route.bc (Route.split 3 6 3 3 0 1 10 8 3 3 1 (Route.bc (Route.ab part463)) (Route.bc (Route.ab part464))))
private theorem part466 : Route 3 6 10 2 29 10 0 :=
  (Route.split 3 6 4 6 1 1 11 18 4 6 0 (Route.bc part462) (Route.bc part465))
private theorem part467 : Route 6 6 10 4 20 27 0 :=
  (Route.bc (Route.split 6 10 3 3 2 2 10 10 0 0 27 (Route.bc (Route.ab part466)) (Route.bc (Route.ab part466))))
private theorem part468 : Route 6 10 12 7 42 0 24 :=
  (Route.split 6 10 6 6 3 4 22 20 0 0 24 (Route.bc part449) (Route.bc part467))
private theorem part469 : Route 6 10 24 16 79 0 15 :=
  (Route.split 6 10 12 12 7 9 42 37 0 0 15 part468 part459)
private theorem part470 : Route 6 10 48 31 160 0 0 :=
  (Route.split 6 10 24 24 15 16 81 79 0 0 0 part460 part469)
private theorem part471 : Route 4 5 6 1 9 1 11 :=
  (Route.split 4 5 3 3 0 1 6 3 0 1 11 (Route.bc (Route.ab part258)) (Route.bc (Route.ab part64)))
private theorem part472 : Route 5 6 7 3 1 18 7 :=
  (Route.split 5 6 3 4 2 1 0 1 7 11 7 (Route.bc (Route.ab part452)) (Route.bc (Route.ab part471)))
private theorem part473 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part386))))
private theorem part474 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part473) part7)
private theorem part475 : Route 2 4 5 0 6 7 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 3 3 0 0 7 (Route.bc part474) (Route.bc part474)))
private theorem part476 : Route 2 5 6 0 9 0 7 :=
  (Route.split 2 5 2 4 0 0 3 6 0 0 7 (Route.bc part474) (Route.bc part475))
private theorem part477 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part60) (Route.bc part61)))
private theorem part478 : Route 2 3 5 0 3 8 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part477)) (Route.bc (Route.ab part477)))))
private theorem part479 : Route 3 5 5 1 13 2 3 :=
  (Route.bc (Route.split 3 5 2 3 0 1 8 5 0 3 2 (Route.bc (Route.ab part478)) (Route.bc (Route.ab part309))))
private theorem part480 : Route 5 5 6 2 3 7 12 :=
  (Route.split 5 5 3 3 1 1 2 1 3 4 12 (Route.bc (Route.ab part479)) (Route.bc (Route.ab part177)))
private theorem part481 : Route 5 6 7 2 3 19 7 :=
  (Route.split 5 6 2 5 0 2 0 3 7 12 7 (Route.bc (Route.ab part476)) (Route.bc part480))
private theorem part482 : Route 5 7 12 5 4 14 16 :=
  (Route.split 5 7 6 6 3 2 1 3 7 7 16 (Route.bc part472) (Route.bc part481))
private theorem part483 : Route 3 5 6 1 16 0 5 :=
  (Route.split 3 5 3 3 1 0 7 9 0 0 5 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part364)))
private theorem part484 : Route 3 3 6 0 4 8 3 :=
  (Route.split 3 3 3 3 0 0 2 2 4 4 3 (Route.bc part261) (Route.bc part261))
private theorem part485 : Route 3 5 6 1 11 3 5 :=
  (Route.bc (Route.split 3 6 2 3 1 0 3 8 2 3 3 (Route.bc (Route.ab part454)) (Route.bc (Route.ab part484))))
private theorem part486 : Route 3 5 12 2 27 3 4 :=
  (Route.split 3 5 6 6 1 1 16 11 0 3 4 part483 part485)
private theorem part487 : Route 4 4 5 1 8 8 1 :=
  (Route.split 4 4 2 3 0 1 3 5 4 4 1 (Route.bc (Route.ab part86)) (Route.bc (Route.ab (Route.bc part88))))
private theorem part488 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part3)) part7)
private theorem part489 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part488) (Route.bc part488)))
private theorem part490 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part489) (Route.bc part489))
private theorem part491 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part490)) (Route.bc (Route.ab part84)))))
private theorem part492 : Route 4 5 12 2 27 2 7 :=
  (Route.split 4 5 4 8 1 1 8 19 1 1 7 (Route.bc part487) part491)
private theorem part493 : Route 5 7 12 4 5 25 11 :=
  (Route.bc (Route.split 5 12 3 4 2 2 3 2 4 7 25 (Route.bc (Route.ab part486)) (Route.bc (Route.ab part492))))
private theorem part494 : Route 7 10 12 9 39 0 27 :=
  (Route.bc (Route.split 7 12 5 5 5 4 14 25 16 11 0 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part493))))
private theorem part495 : Route 3 5 7 2 17 0 4 :=
  (Route.split 3 5 3 4 1 1 7 10 0 0 4 (Route.bc (Route.ab part108)) (Route.bc part101))
private theorem part496 : Route 3 5 7 1 18 2 4 :=
  (Route.split 3 5 2 5 0 1 5 13 1 1 4 (Route.bc (Route.ab part171)) part177)
private theorem part497 : Route 5 6 7 3 2 16 8 :=
  (Route.bc (Route.split 5 7 3 3 2 1 0 2 4 4 16 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part496))))
private theorem part498 : Route 5 7 12 6 4 16 13 :=
  (Route.split 5 7 6 6 3 3 2 2 8 8 13 (Route.bc part497) (Route.bc part497))
private theorem part499 : Route 1 3 5 0 7 3 0 :=
  (Route.split 1 3 2 3 0 0 3 4 1 2 0 (Route.bc part15) (Route.bc part146))
private theorem part500 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part4 part5)
private theorem part501 : Route 2 5 5 0 10 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 0 3 7 2 2 2 (Route.bc (Route.ab part500)) (Route.bc part29)))
private theorem part502 : Route 3 5 5 0 10 2 7 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 2 3 4 10 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part501)))))
private theorem part503 : Route 3 5 6 0 13 2 7 :=
  (Route.split 3 5 1 5 0 0 3 10 0 2 7 (Route.bc (Route.ab part499)) part502)
private theorem part504 : Route 5 6 7 1 3 16 12 :=
  (Route.split 5 6 3 4 0 1 2 1 7 9 12 (Route.bc (Route.ab part503)) (Route.bc (Route.ab part318)))
private theorem part505 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part165)))))
private theorem part506 : Route 2 5 7 1 16 1 3 :=
  (Route.split 2 5 3 4 0 1 9 7 0 1 3 (Route.bc part505) (Route.bc part83))
private theorem part507 : Route 4 5 7 2 15 2 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 1 1 3 3 15 (Route.bc (Route.ab part506)) (Route.bc (Route.ab part506)))))
private theorem part508 : Route 5 6 7 3 3 14 9 :=
  (Route.bc (Route.split 5 7 2 4 1 2 1 2 3 6 14 (Route.bc (Route.ab part506)) (Route.bc (Route.ab part507))))
private theorem part509 : Route 5 7 12 4 6 21 13 :=
  (Route.split 5 7 6 6 1 3 3 3 12 9 13 (Route.bc part504) (Route.bc part508))
private theorem part510 : Route 7 10 12 10 37 0 26 :=
  (Route.bc (Route.split 7 12 5 5 6 4 16 21 13 13 0 (Route.bc (Route.ab part498)) (Route.bc (Route.ab part509))))
private theorem part511 : Route 7 10 24 19 76 0 17 :=
  (Route.split 7 10 12 12 9 10 39 37 0 0 17 part494 part510)
private theorem part512 : Route 5 6 8 2 2 18 11 :=
  (Route.split 5 6 4 4 1 1 1 1 9 9 11 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part318)))
private theorem part513 : Route 5 8 12 5 5 20 15 :=
  (Route.split 5 8 6 6 3 2 3 2 9 11 15 (Route.bc part91) (Route.bc part512))
private theorem part514 : Route 5 8 24 11 11 38 9 :=
  (Route.split 5 8 12 12 5 6 5 6 20 18 9 part513 part138)
private theorem part515 : Route 3 5 5 2 11 0 4 :=
  (Route.split 3 5 2 3 1 1 4 7 0 0 4 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part108)))
private theorem part516 : Route 5 5 7 3 1 11 10 :=
  (Route.split 5 5 3 4 2 1 0 1 4 7 10 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part332)))
private theorem part517 : Route 5 5 11 4 2 18 9 :=
  (Route.split 5 5 4 7 1 3 1 1 7 11 9 (Route.bc (Route.ab part332)) part516)
private theorem part518 : Route 5 8 11 6 3 16 15 :=
  (Route.bc (Route.split 5 11 3 5 2 4 1 2 6 9 16 (Route.bc (Route.ab part357)) (Route.bc part517)))
private theorem part519 : Route 5 8 13 5 8 19 16 :=
  (Route.split 5 8 6 7 2 3 4 4 9 10 16 (Route.bc part130) (Route.bc part299))
private theorem part520 : Route 5 8 24 11 11 35 10 :=
  (Route.split 5 8 11 13 6 5 3 8 16 19 10 part518 part519)
private theorem part521 : Route 8 10 24 22 73 0 19 :=
  (Route.bc (Route.split 8 24 5 5 11 11 38 35 9 10 0 (Route.bc (Route.ab part514)) (Route.bc (Route.ab part520))))
private theorem part522 : Route 10 15 24 41 0 54 36 :=
  (Route.bc (Route.split 10 24 7 8 19 22 0 0 17 19 54 (Route.bc (Route.ab part511)) (Route.bc (Route.ab part521))))
private theorem part523 : Route 8 10 12 10 37 0 32 :=
  (Route.ab (Route.bc (Route.split 10 12 4 4 5 5 0 0 16 16 37 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part394)))))
private theorem part524 : Route 4 4 10 2 14 18 0 :=
  (Route.split 4 4 5 5 1 1 7 7 9 9 0 part89 part89)
private theorem part525 : Route 2 4 4 1 0 3 3 :=
  (Route.split 2 4 2 2 1 0 0 0 1 2 3 (Route.bc part183) (Route.bc part181))
private theorem part526 : Route 4 4 6 1 9 12 0 :=
  (Route.split 4 4 2 4 1 0 3 6 3 9 0 (Route.bc (Route.ab part525)) (Route.bc (Route.ab part390)))
private theorem part527 : Route 4 4 10 1 15 21 0 :=
  (Route.split 4 4 4 6 0 1 6 9 9 12 0 (Route.bc (Route.ab part390)) part526)
private theorem part528 : Route 4 8 10 3 39 13 0 :=
  (Route.bc (Route.split 4 10 4 4 2 1 18 21 0 0 13 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part527))))
private theorem part529 : Route 3 5 8 1 15 1 7 :=
  (Route.split 3 5 3 5 1 0 5 10 0 1 7 (Route.bc part108) part355)
private theorem part530 : Route 5 8 8 3 3 13 18 :=
  (Route.bc (Route.split 5 8 3 5 1 2 1 2 7 11 13 (Route.bc (Route.ab part529)) (Route.bc part396)))
private theorem part531 : Route 8 8 10 6 26 36 0 :=
  (Route.split 8 8 5 5 3 3 13 13 18 18 0 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part530)))
private theorem part532 : Route 8 10 12 9 39 0 33 :=
  (Route.split 8 10 4 8 3 6 13 26 0 0 33 (Route.bc (Route.ab part528)) (Route.bc part531))
private theorem part533 : Route 8 10 24 19 76 0 23 :=
  (Route.split 8 10 12 12 10 9 37 39 0 0 23 part523 part532)
private theorem part534 : Route 10 16 24 41 0 54 42 :=
  (Route.bc (Route.split 10 24 8 8 22 19 0 0 19 23 54 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part533))))
private theorem part535 : Route 10 24 31 82 0 78 13 :=
  (Route.split 10 24 15 16 41 41 0 0 36 42 13 (Route.bc part522) (Route.bc part534))
private theorem part536 : Route 3 5 6 0 12 0 9 :=
  (Route.split 3 5 3 3 0 0 6 6 0 0 9 (Route.bc part364) (Route.bc part364))
private theorem part537 : Route 3 6 10 0 24 18 0 :=
  (Route.split 3 6 5 5 0 0 12 12 9 9 0 (Route.bc part536) (Route.bc part536))
private theorem part538 : Route 3 4 10 1 19 12 0 :=
  (Route.split 3 4 4 6 0 1 8 11 5 7 0 (Route.bc part445) part446)
private theorem part539 : Route 2 3 10 1 10 9 0 :=
  (Route.split 2 3 5 5 1 0 5 5 4 5 0 part98 part171)
private theorem part540 : Route 3 4 10 2 18 9 0 :=
  (Route.bc (Route.split 3 10 2 2 1 1 9 9 0 0 9 (Route.bc (Route.ab part539)) (Route.bc (Route.ab part539))))
private theorem part541 : Route 4 6 10 3 21 17 0 :=
  (Route.bc (Route.split 4 10 3 3 1 2 12 9 0 0 17 (Route.bc (Route.ab part538)) (Route.bc (Route.ab part540))))
private theorem part542 : Route 6 7 10 3 35 21 0 :=
  (Route.bc (Route.split 6 10 3 4 0 3 18 17 0 0 21 (Route.bc (Route.ab part537)) (Route.bc (Route.ab part541))))
private theorem part543 : Route 6 8 10 6 34 18 0 :=
  (Route.bc (Route.split 6 10 4 4 3 3 17 17 0 0 18 (Route.bc (Route.ab part541)) (Route.bc (Route.ab part541))))
private theorem part544 : Route 6 10 15 9 69 0 15 :=
  (Route.split 6 10 7 8 3 6 35 34 0 0 15 (Route.bc part542) (Route.bc part543))
private theorem part545 : Route 10 12 15 18 0 60 30 :=
  (Route.bc (Route.split 10 15 6 6 9 9 0 0 15 15 60 (Route.bc (Route.ab part544)) (Route.bc (Route.ab part544))))
private theorem part546 : Route 8 10 12 12 36 0 28 :=
  (Route.bc (Route.split 8 12 5 5 6 6 18 18 14 14 0 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part138))))
private theorem part547 : Route 10 12 16 21 0 61 27 :=
  (Route.split 10 12 8 8 9 12 0 0 33 28 27 (Route.bc (Route.ab part532)) (Route.bc (Route.ab part546)))
private theorem part548 : Route 10 12 31 39 0 121 9 :=
  (Route.split 10 12 15 16 18 21 0 0 60 61 9 part545 part547)
private theorem part549 : Route 10 24 31 78 0 82 18 :=
  (Route.bc (Route.split 10 31 12 12 39 39 0 0 9 9 82 (Route.bc part548) (Route.bc part548)))
private theorem part550 : Route 10 31 48 160 0 31 0 :=
  (Route.split 10 31 24 24 82 78 0 0 13 18 0 (Route.bc part535) (Route.bc part549))
private theorem part551 : Route 10 37 48 191 0 0 0 :=
  (Route.bc (Route.split 10 48 6 31 31 160 0 0 0 0 0 (Route.bc (Route.ab part470)) (Route.bc part550)))
theorem route_10_37_48 : Route 10 37 48 191 0 0 0 := part551

end RectangularH3.SplitRoute26
