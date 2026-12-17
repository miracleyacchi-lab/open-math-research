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
private theorem part4 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part5 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part3)) part4)
private theorem part6 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part5) (Route.bc part5)))
private theorem part7 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part6) (Route.bc part6))
private theorem part8 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part9 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part8 part8)
private theorem part10 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part11 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10))))
private theorem part12 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part11))))
private theorem part13 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part14 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part13)
private theorem part15 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part14) (Route.bc part1))
private theorem part16 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part2)))
private theorem part17 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part16))
private theorem part18 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part12)) (Route.bc part17))
private theorem part19 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 2 5 2 1 1 (Route.bc part9) (Route.bc part18))
private theorem part20 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part10)
private theorem part21 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21))))
private theorem part23 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 1 0 7 12 1 0 3 (Route.bc part19) (Route.bc part23))
private theorem part25 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part24)))))
private theorem part26 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part8)
private theorem part27 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part3 part26)
private theorem part28 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part15)
private theorem part29 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part28)) (Route.bc part4))
private theorem part30 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part4) part29)
private theorem part31 : Route 2 5 5 1 10 0 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 6 2 2 0 (Route.bc (Route.ab part27)) (Route.bc part30)))
private theorem part32 : Route 2 5 6 0 15 0 5 :=
  (Route.split 2 5 2 4 0 0 5 10 0 0 5 (Route.bc part5) (Route.bc part6))
private theorem part33 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part34 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part33)
private theorem part35 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part34) (Route.bc part34)))
private theorem part36 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part34) (Route.bc part35))
private theorem part37 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part36)) (Route.bc (Route.ab (Route.bc part36))))))
private theorem part38 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part39 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part38)
private theorem part40 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part39)
private theorem part41 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part40) (Route.bc (Route.ab part10))))
private theorem part42 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part41)) (Route.bc part26)))
private theorem part43 : Route 2 3 6 0 2 5 3 :=
  (Route.split 2 3 3 3 0 0 0 2 3 2 3 part37 part42)
private theorem part44 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part10) (Route.bc part10)))
private theorem part45 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part10) (Route.bc part44))
private theorem part46 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part47 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part46)) (Route.bc part4))
private theorem part48 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part47))))
private theorem part49 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part48) (Route.bc part48))
private theorem part50 : Route 3 5 6 0 15 2 6 :=
  (Route.bc (Route.split 3 6 2 3 0 0 5 10 3 3 2 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part49))))
private theorem part51 : Route 5 5 6 0 2 15 11 :=
  (Route.bc (Route.split 5 6 2 3 0 0 0 2 5 6 15 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part50))))
private theorem part52 : Route 5 5 8 1 2 19 10 :=
  (Route.split 5 5 2 6 1 0 0 2 4 15 10 (Route.bc (Route.ab part31)) part51)
private theorem part53 : Route 5 8 9 2 3 18 18 :=
  (Route.split 5 8 4 5 1 1 1 2 8 10 18 (Route.bc (Route.ab part25)) (Route.bc part52))
private theorem part54 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 1 0 0 0 1 2 1 part16 part3)
private theorem part55 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part3 part3)
private theorem part56 : Route 2 4 4 1 0 3 3 :=
  (Route.split 2 4 2 2 1 0 0 0 1 2 3 (Route.bc part54) (Route.bc part55))
private theorem part57 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part33) (Route.bc part33))
private theorem part58 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part57)) part4)
private theorem part59 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part58) (Route.bc part58))
private theorem part60 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part3 part8)
private theorem part61 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part60))))
private theorem part62 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part61))))
private theorem part63 : Route 4 4 6 1 9 12 0 :=
  (Route.split 4 4 2 4 1 0 3 6 3 9 0 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part62)))
private theorem part64 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part38)) part1)
private theorem part65 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part64) (Route.bc part10)))
private theorem part66 : Route 1 2 6 0 7 3 0 :=
  (Route.split 1 2 3 3 0 0 3 4 2 1 0 part65 part11)
private theorem part67 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part10 (Route.ab part10))
private theorem part68 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part67) (Route.bc part67)))
private theorem part69 : Route 1 4 6 0 13 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 7 6 0 0 3 (Route.bc part66) (Route.bc part68)))
private theorem part70 : Route 4 5 6 1 12 12 0 :=
  (Route.bc (Route.split 4 6 1 4 0 1 3 9 0 0 12 (Route.bc (Route.ab part69)) (Route.bc part63)))
private theorem part71 : Route 4 6 9 2 21 0 11 :=
  (Route.split 4 6 4 5 1 1 9 12 0 0 11 (Route.bc part63) (Route.bc part70))
private theorem part72 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part55))))
private theorem part73 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part8) (Route.ab (Route.bc part8)))
private theorem part74 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part73) (Route.bc (Route.ab part58)))
private theorem part75 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part74)))
private theorem part76 : Route 4 4 6 1 10 11 0 :=
  (Route.split 4 4 2 4 1 0 3 7 3 8 0 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part75)))
private theorem part77 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part4) part47)
private theorem part78 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part77))))
private theorem part79 : Route 4 5 6 0 12 12 2 :=
  (Route.split 4 5 3 3 0 0 6 6 6 6 2 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part78)))
private theorem part80 : Route 4 6 9 1 22 2 11 :=
  (Route.split 4 6 4 5 1 0 10 12 0 2 11 (Route.bc part76) (Route.bc part79))
private theorem part81 : Route 6 8 9 3 2 20 22 :=
  (Route.bc (Route.split 6 9 4 4 2 1 0 2 11 11 20 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part80))))
private theorem part82 : Route 8 9 11 5 38 40 0 :=
  (Route.split 8 9 5 6 2 3 18 20 18 22 0 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part81)))
private theorem part83 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46))))
private theorem part84 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part26 part83)
private theorem part85 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part84) (Route.bc part84)))
private theorem part86 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part4) (Route.bc part4))
private theorem part87 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part18)))
private theorem part88 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part86)) part87)
private theorem part89 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part88))))
private theorem part90 : Route 5 6 8 2 2 18 11 :=
  (Route.split 5 6 4 4 1 1 1 1 9 9 11 (Route.bc (Route.ab part89)) (Route.bc (Route.ab part89)))
private theorem part91 : Route 5 8 10 3 3 19 17 :=
  (Route.split 5 8 4 6 1 2 1 2 8 11 17 (Route.bc (Route.ab part25)) (Route.bc part90))
private theorem part92 : Route 2 3 10 0 12 2 3 :=
  (Route.split 2 3 5 5 0 0 6 6 1 1 3 part77 part77)
private theorem part93 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 5 5 1 0 6 6 0 1 2 part30 part77)
private theorem part94 : Route 2 6 10 1 24 1 5 :=
  (Route.bc (Route.split 2 10 3 3 0 1 12 12 3 2 1 (Route.bc part92) (Route.bc part93)))
private theorem part95 : Route 4 6 10 2 23 2 10 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 1 1 1 1 5 5 23 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94)))))
private theorem part96 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part84))))
private theorem part97 : Route 2 6 6 0 15 1 6 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 10 2 4 1 (Route.bc (Route.ab part84)) (Route.bc part96)))
private theorem part98 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part4) part86)
private theorem part99 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part45)))))
private theorem part100 : Route 2 3 6 0 6 0 4 :=
  (Route.split 2 3 3 3 0 0 3 3 0 0 4 part99 part99)
private theorem part101 : Route 2 6 6 0 15 0 7 :=
  (Route.bc (Route.split 2 6 3 3 0 0 9 6 3 4 0 (Route.bc part98) (Route.bc part100)))
private theorem part102 : Route 4 6 6 0 15 1 13 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 1 0 6 7 15 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part101)))))
private theorem part103 : Route 4 6 10 1 24 1 12 :=
  (Route.split 4 6 4 6 1 0 9 15 0 1 12 (Route.bc part63) part102)
private theorem part104 : Route 6 8 10 3 3 22 22 :=
  (Route.bc (Route.split 6 10 4 4 2 1 2 1 10 12 22 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part103))))
private theorem part105 : Route 8 10 11 6 41 39 0 :=
  (Route.split 8 10 5 6 3 3 19 22 17 22 0 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part104)))
private theorem part106 : Route 8 11 19 11 79 0 34 :=
  (Route.split 8 11 9 10 5 6 38 41 0 0 34 (Route.bc part82) (Route.bc part105))
private theorem part107 : Route 11 16 19 22 0 68 68 :=
  (Route.bc (Route.split 11 19 8 8 11 11 0 0 34 34 68 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part106))))
private theorem part108 : Route 11 19 32 44 0 136 46 :=
  (Route.split 11 19 16 16 22 22 0 0 68 68 46 (Route.bc part107) (Route.bc part107))
private theorem part109 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part83 part60)
private theorem part110 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part109) (Route.bc part109)))
private theorem part111 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part10)) (Route.bc part28))
private theorem part112 : Route 3 3 4 1 1 3 4 :=
  (Route.split 3 3 1 3 1 0 0 1 0 3 4 (Route.bc (Route.ab part111)) part48)
private theorem part113 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12)))
private theorem part114 : Route 3 4 4 0 0 4 8 :=
  (Route.split 3 4 2 2 0 0 0 0 2 2 8 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part113)))
private theorem part115 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 1 0 1 0 4 8 3 (Route.bc part112) (Route.bc part114))
private theorem part116 : Route 4 5 7 1 18 1 7 :=
  (Route.bc (Route.split 4 7 2 3 0 1 6 12 4 3 1 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part115))))
private theorem part117 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part20) (Route.bc part20)))
private theorem part118 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part20) (Route.bc part117)))
private theorem part119 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part117) (Route.bc part118))
private theorem part120 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part27)) (Route.bc part77)))
private theorem part121 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part120)))))
private theorem part122 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part119)))))
private theorem part123 : Route 4 5 5 0 10 1 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 6 5 10 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part120)))))
private theorem part124 : Route 5 5 7 0 2 19 10 :=
  (Route.split 5 5 3 4 0 0 1 1 8 11 10 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part123)))
private theorem part125 : Route 5 7 9 1 3 17 18 :=
  (Route.split 5 7 4 5 1 0 1 2 7 10 18 (Route.bc (Route.ab part116)) (Route.bc part124))
private theorem part126 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part26)) (Route.bc part29))
private theorem part127 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part118)))))
private theorem part128 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part127))))
private theorem part129 : Route 4 5 6 2 10 0 9 :=
  (Route.split 4 5 3 3 1 1 5 5 0 0 9 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part128)))
private theorem part130 : Route 4 5 9 3 15 0 8 :=
  (Route.split 4 5 3 6 1 2 5 10 0 0 8 (Route.bc (Route.ab part128)) part129)
private theorem part131 : Route 2 2 9 0 2 7 2 :=
  (Route.split 2 2 4 5 0 0 1 1 3 4 2 part60 part27)
private theorem part132 : Route 2 4 9 0 4 7 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 2 2 2 2 7 (Route.bc part131) (Route.bc part131)))
private theorem part133 : Route 3 4 9 1 3 10 5 :=
  (Route.split 3 4 4 5 1 0 1 2 4 6 5 part87 part78)
private theorem part134 : Route 4 5 9 1 17 3 9 :=
  (Route.bc (Route.split 4 9 2 3 0 1 7 10 4 5 3 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part133))))
private theorem part135 : Route 5 8 9 4 3 14 17 :=
  (Route.bc (Route.split 5 9 4 4 3 1 0 3 8 9 14 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part134))))
private theorem part136 : Route 5 9 15 5 6 35 13 :=
  (Route.split 5 9 7 8 1 4 3 3 18 17 13 (Route.bc part125) (Route.bc part135))
private theorem part137 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part29 part86)
private theorem part138 : Route 3 4 7 2 0 8 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 0 0 2 2 8 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part137))))
private theorem part139 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part45)) (Route.bc (Route.ab (Route.bc part45))))))
private theorem part140 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part139))))
private theorem part141 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part29)) part140)
private theorem part142 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part141) (Route.bc part78))
private theorem part143 : Route 3 7 9 3 4 9 7 :=
  (Route.split 3 7 4 5 2 1 0 4 4 5 7 (Route.bc part138) (Route.bc part142))
private theorem part144 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part86 part77)
private theorem part145 : Route 3 4 9 0 2 12 6 :=
  (Route.bc (Route.split 3 9 2 2 0 0 1 1 3 3 12 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part144))))
private theorem part146 : Route 3 8 9 0 4 12 12 :=
  (Route.bc (Route.split 3 9 4 4 0 0 2 2 6 6 12 (Route.bc part145) (Route.bc part145)))
private theorem part147 : Route 3 9 15 3 8 19 9 :=
  (Route.split 3 9 7 8 3 0 4 4 7 12 9 (Route.bc part143) (Route.bc part146))
private theorem part148 : Route 6 9 15 6 5 38 18 :=
  (Route.ab (Route.bc (Route.split 9 15 3 3 3 3 19 19 9 9 5 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part147)))))
private theorem part149 : Route 9 11 15 11 73 0 31 :=
  (Route.bc (Route.split 9 15 5 6 5 6 35 38 13 18 0 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part148))))
private theorem part150 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part10)) (Route.bc part11))
private theorem part151 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part150)) (Route.bc (Route.ab (Route.bc part150))))))
private theorem part152 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part26)) part151)
private theorem part153 : Route 2 2 3 1 0 2 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 1 1 (Route.bc (Route.ab part2)) part16)
private theorem part154 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part46)) (Route.bc part153))
private theorem part155 : Route 3 3 5 1 5 7 0 :=
  (Route.split 3 3 2 3 1 0 2 3 2 5 0 (Route.bc (Route.ab part154)) (Route.bc (Route.ab part48)))
private theorem part156 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part152)) (Route.bc part155))
private theorem part157 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part47) (Route.bc part29))
private theorem part158 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part151)))
private theorem part159 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 5 2 3 6 1 (Route.bc (Route.ab (Route.bc part48))) (Route.bc (Route.ab part158)))
private theorem part160 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part159))))
private theorem part161 : Route 3 5 11 2 22 13 0 :=
  (Route.split 3 5 5 6 1 1 8 14 7 6 0 (Route.bc part156) part160)
private theorem part162 : Route 2 4 6 0 12 6 0 :=
  (Route.split 2 4 3 3 0 0 6 6 3 3 0 (Route.bc part86) (Route.bc part86))
private theorem part163 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part83) (Route.bc part153))
private theorem part164 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part2) (Route.bc part2))
private theorem part165 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part164) (Route.bc part164))
private theorem part166 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part74)))))
private theorem part167 : Route 3 4 6 1 11 7 0 :=
  (Route.split 3 4 2 4 1 0 3 8 2 5 0 (Route.bc (Route.ab part163)) (Route.bc part166))
private theorem part168 : Route 4 5 6 1 13 11 0 :=
  (Route.bc (Route.split 4 6 2 3 0 1 6 7 0 0 11 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part167))))
private theorem part169 : Route 4 5 11 1 23 22 0 :=
  (Route.split 4 5 5 6 0 1 10 13 11 11 0 (Route.bc part123) part168)
private theorem part170 : Route 5 7 11 3 35 21 0 :=
  (Route.bc (Route.split 5 11 3 4 2 1 13 22 0 0 21 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part169))))
private theorem part171 : Route 5 8 11 2 44 22 0 :=
  (Route.bc (Route.split 5 11 4 4 1 1 22 22 0 0 22 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169))))
private theorem part172 : Route 5 11 15 5 79 0 19 :=
  (Route.split 5 11 7 8 3 2 35 44 0 0 19 (Route.bc part170) (Route.bc part171))
private theorem part173 : Route 10 11 15 10 74 0 38 :=
  (Route.ab (Route.bc (Route.split 11 15 5 5 5 5 0 0 19 19 74 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part172)))))
private theorem part174 : Route 11 15 19 21 0 69 63 :=
  (Route.split 11 15 9 10 11 10 0 0 31 38 63 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part173)))
private theorem part175 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part26)) (Route.bc part47))
private theorem part176 : Route 3 3 5 1 4 8 0 :=
  (Route.split 3 3 2 3 1 0 2 2 2 6 0 (Route.bc (Route.ab part154)) (Route.bc (Route.ab part158)))
private theorem part177 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part176)))
private theorem part178 : Route 5 5 5 0 1 10 14 :=
  (Route.bc (Route.split 5 5 2 3 0 0 0 1 6 8 10 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part121))))
private theorem part179 : Route 5 5 8 1 2 14 13 :=
  (Route.split 5 5 3 5 1 0 1 1 4 10 13 (Route.bc (Route.ab part177)) part178)
private theorem part180 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part155)))
private theorem part181 : Route 5 5 6 2 1 9 12 :=
  (Route.split 5 5 3 3 1 1 0 1 5 4 12 (Route.bc (Route.ab part180)) (Route.bc (Route.ab part177)))
private theorem part182 : Route 5 5 11 2 2 19 12 :=
  (Route.split 5 5 5 6 0 2 1 1 10 9 12 part178 part181)
private theorem part183 : Route 5 5 19 3 4 33 11 :=
  (Route.split 5 5 8 11 1 2 2 2 14 19 11 part179 part182)
private theorem part184 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part99)) (Route.bc part48))
private theorem part185 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc part184) (Route.bc part184))
private theorem part186 : Route 3 5 9 0 3 9 9 :=
  (Route.split 3 5 3 6 0 0 1 2 3 6 9 (Route.bc part184) part185)
private theorem part187 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part44) part45)
private theorem part188 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part187)))))
private theorem part189 : Route 3 4 5 0 0 5 8 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 4 4 5 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part188))))
private theorem part190 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part111)) part112)
private theorem part191 : Route 3 5 5 2 1 3 7 :=
  (Route.bc (Route.split 3 5 2 3 0 2 0 1 4 3 3 (Route.bc (Route.ab part188)) (Route.bc part190)))
private theorem part192 : Route 3 5 9 2 1 15 3 :=
  (Route.split 3 5 4 5 0 2 0 1 8 7 3 (Route.bc part189) (Route.bc part191))
private theorem part193 : Route 5 6 9 2 24 1 12 :=
  (Route.bc (Route.split 5 9 3 3 0 2 9 15 9 3 1 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part192))))
private theorem part194 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 2 4 0 1 4 5 0 1 1 (Route.bc (Route.ab part12)) part18)
private theorem part195 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part194)) (Route.bc part49)))
private theorem part196 : Route 3 5 10 1 3 17 4 :=
  (Route.split 3 5 4 6 0 1 0 3 8 9 4 (Route.bc part189) part195)
private theorem part197 : Route 2 3 4 0 4 0 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 0 4 (Route.bc part12) (Route.bc part12))
private theorem part198 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part197)) (Route.bc part112))
private theorem part199 : Route 3 5 7 1 2 6 8 :=
  (Route.split 3 5 3 4 0 1 1 1 3 3 8 (Route.bc part184) (Route.bc part198))
private theorem part200 : Route 3 5 10 1 3 9 8 :=
  (Route.split 3 5 3 7 0 1 1 2 3 6 8 (Route.bc part184) part199)
private theorem part201 : Route 5 6 10 2 26 2 12 :=
  (Route.bc (Route.split 5 10 3 3 1 1 17 9 4 8 2 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part200))))
private theorem part202 : Route 5 6 19 4 50 3 10 :=
  (Route.split 5 6 9 10 2 2 24 26 1 2 10 part193 part201)
private theorem part203 : Route 5 11 19 7 83 0 21 :=
  (Route.bc (Route.split 5 19 5 6 3 4 33 50 11 10 0 (Route.bc (Route.ab part183)) (Route.bc part202)))
private theorem part204 : Route 10 11 19 14 76 0 42 :=
  (Route.ab (Route.bc (Route.split 11 19 5 5 7 7 0 0 21 21 76 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part203)))))
private theorem part205 : Route 11 18 19 25 0 65 76 :=
  (Route.bc (Route.split 11 19 8 10 11 14 0 0 34 42 65 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part204))))
private theorem part206 : Route 11 19 33 46 0 139 44 :=
  (Route.split 11 19 15 18 21 25 0 0 63 76 44 (Route.bc part174) (Route.bc part205))
private theorem part207 : Route 11 19 65 90 0 275 0 :=
  (Route.split 11 19 32 33 44 46 0 0 136 139 0 part108 part206)
private theorem part208 : Route 11 38 65 180 0 185 0 :=
  (Route.bc (Route.split 11 65 19 19 90 90 0 0 0 0 185 (Route.bc part207) (Route.bc part207)))
private theorem part209 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part27) (Route.bc part27)))
private theorem part210 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part38 part39)
private theorem part211 : Route 1 2 3 0 1 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 0 2 (Route.bc part210) (Route.bc part10)))
private theorem part212 : Route 2 3 3 0 4 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 2 2 1 2 1 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part26))))
private theorem part213 : Route 2 3 5 0 7 1 3 :=
  (Route.split 2 3 2 3 0 0 3 4 0 1 3 (Route.bc part4) part212)
private theorem part214 : Route 3 4 5 1 1 6 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 0 3 2 6 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part30))))
private theorem part215 : Route 4 5 5 1 10 1 9 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 6 4 5 1 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part214))))
private theorem part216 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part11) (Route.bc part41))
private theorem part217 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part86))))
private theorem part218 : Route 3 4 5 1 9 6 0 :=
  (Route.split 3 4 2 3 1 0 3 6 2 4 0 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part217)))
private theorem part219 : Route 4 5 5 1 11 0 9 :=
  (Route.split 4 5 2 3 0 1 5 6 0 0 9 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part218)))
private theorem part220 : Route 4 5 10 2 21 1 8 :=
  (Route.split 4 5 5 5 1 1 10 11 1 0 8 part215 part219)
private theorem part221 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part46)
private theorem part222 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part221))))
private theorem part223 : Route 2 2 10 0 1 9 2 :=
  (Route.split 2 2 5 5 0 0 0 1 5 4 2 part222 part27)
private theorem part224 : Route 2 4 10 0 2 9 4 :=
  (Route.bc (Route.split 2 10 2 2 0 0 1 1 2 2 9 (Route.bc part223) (Route.bc part223)))
private theorem part225 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part86)))
private theorem part226 : Route 3 4 10 1 1 13 5 :=
  (Route.split 3 4 4 6 0 1 0 1 6 7 5 part225 part88)
private theorem part227 : Route 4 5 10 1 22 1 9 :=
  (Route.bc (Route.split 4 10 2 3 0 1 9 13 4 5 1 (Route.bc (Route.ab part224)) (Route.bc (Route.ab part226))))
private theorem part228 : Route 5 8 10 3 2 20 17 :=
  (Route.bc (Route.split 5 10 4 4 2 1 1 1 8 9 20 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part227))))
private theorem part229 : Route 2 4 10 0 4 8 4 :=
  (Route.split 2 4 5 5 0 0 2 2 4 4 4 part209 part209)
private theorem part230 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part26) (Route.bc (Route.ab part12)))
private theorem part231 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 2 4 0 0 4 5 0 2 2 (Route.bc (Route.ab part12)) part230)
private theorem part232 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part231))))
private theorem part233 : Route 3 4 10 1 3 14 4 :=
  (Route.split 3 4 4 6 1 0 1 2 5 9 4 (Route.bc part87) part232)
private theorem part234 : Route 4 5 10 1 22 3 8 :=
  (Route.bc (Route.split 4 10 2 3 0 1 8 14 4 4 3 (Route.bc (Route.ab part229)) (Route.bc (Route.ab part233))))
private theorem part235 : Route 5 8 10 2 4 21 17 :=
  (Route.bc (Route.split 5 10 4 4 1 1 3 1 8 9 21 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part227))))
private theorem part236 : Route 5 10 16 5 6 34 18 :=
  (Route.split 5 10 8 8 3 2 2 4 17 17 18 (Route.bc part228) (Route.bc part235))
private theorem part237 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part39))
private theorem part238 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part38)))
private theorem part239 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part13 part38)
private theorem part240 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 1 (Route.bc part238) (Route.bc part239))
private theorem part241 : Route 2 2 2 1 0 1 2 :=
  (Route.bc (Route.split 2 2 1 1 1 0 0 0 1 1 1 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part2))))
private theorem part242 : Route 2 2 3 1 2 3 0 :=
  (Route.split 2 2 1 2 0 1 1 1 1 2 0 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part241)))
private theorem part243 : Route 2 3 3 1 3 0 3 :=
  (Route.split 2 3 1 2 0 1 1 2 0 0 3 (Route.bc (Route.ab part11)) (Route.bc part242))
private theorem part244 : Route 2 3 5 1 5 0 3 :=
  (Route.split 2 3 2 3 0 1 2 3 0 0 3 (Route.bc part12) part243)
private theorem part245 : Route 3 4 5 1 1 5 6 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 0 3 3 5 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part244))))
private theorem part246 : Route 4 5 6 1 11 12 1 :=
  (Route.split 4 5 3 3 1 0 5 6 6 6 1 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part78)))
private theorem part247 : Route 4 6 10 2 23 1 11 :=
  (Route.split 4 6 5 5 1 1 12 11 0 1 11 (Route.bc part70) (Route.bc part246))
private theorem part248 : Route 6 8 10 3 2 22 23 :=
  (Route.bc (Route.split 6 10 4 4 1 2 1 1 12 11 22 (Route.bc (Route.ab part103)) (Route.bc (Route.ab part247))))
private theorem part249 : Route 6 10 16 6 5 45 19 :=
  (Route.split 6 10 8 8 3 3 2 3 23 22 19 (Route.bc part248) (Route.bc part104))
private theorem part250 : Route 10 11 16 11 79 0 37 :=
  (Route.bc (Route.split 10 16 5 6 5 6 34 45 18 19 0 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part249))))
private theorem part251 : Route 10 11 16 12 78 0 35 :=
  (Route.split 10 11 8 8 6 6 39 39 0 0 35 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part105)))
private theorem part252 : Route 11 16 20 23 0 72 67 :=
  (Route.split 11 16 10 10 11 12 0 0 37 35 67 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part251)))
private theorem part253 : Route 2 5 6 1 13 5 0 :=
  (Route.split 2 5 3 3 1 0 6 7 2 3 0 (Route.bc part30) (Route.bc part213))
private theorem part254 : Route 2 5 11 1 23 10 0 :=
  (Route.split 2 5 5 6 0 1 10 13 5 5 0 (Route.bc part120) part253)
private theorem part255 : Route 4 5 11 2 22 20 0 :=
  (Route.ab (Route.bc (Route.split 5 11 2 2 1 1 10 10 0 0 22 (Route.bc (Route.ab part254)) (Route.bc (Route.ab part254)))))
private theorem part256 : Route 5 8 11 3 42 21 0 :=
  (Route.bc (Route.split 5 11 4 4 2 1 20 22 0 0 21 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part169))))
private theorem part257 : Route 8 10 11 6 42 39 0 :=
  (Route.bc (Route.split 8 11 5 5 3 3 21 21 0 0 39 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part256))))
private theorem part258 : Route 8 11 20 12 83 0 33 :=
  (Route.split 8 11 10 10 6 6 41 42 0 0 33 (Route.bc part105) (Route.bc part257))
private theorem part259 : Route 11 16 20 24 0 71 66 :=
  (Route.bc (Route.split 11 20 8 8 12 12 0 0 33 33 71 (Route.bc (Route.ab part258)) (Route.bc (Route.ab part258))))
private theorem part260 : Route 11 20 32 47 0 133 48 :=
  (Route.split 11 20 16 16 23 24 0 0 67 66 48 (Route.bc part252) (Route.bc part259))
private theorem part261 : Route 2 3 5 1 8 2 0 :=
  (Route.split 2 3 2 3 1 0 2 6 1 1 0 (Route.bc (Route.ab part153)) part151)
private theorem part262 : Route 1 3 5 0 9 2 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 3 6 0 0 2 (Route.bc (Route.ab part20)) (Route.bc part21)))
private theorem part263 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part262)))))
private theorem part264 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab part261)) (Route.bc (Route.ab part263))))
private theorem part265 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part21) (Route.bc part262))
private theorem part266 : Route 2 5 5 0 15 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 2 2 15 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part265)))))
private theorem part267 : Route 1 2 2 0 4 0 0 :=
  (Route.split 1 2 1 1 0 0 2 2 0 0 0 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))
private theorem part268 : Route 2 2 2 0 0 0 4 :=
  (Route.split 2 2 1 1 0 0 0 0 0 0 4 (Route.bc (Route.ab part267)) (Route.bc (Route.ab part267)))
private theorem part269 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part268) part4)
private theorem part270 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part269)) (Route.bc part152))
private theorem part271 : Route 4 5 5 0 15 1 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 4 3 15 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part270)))))
private theorem part272 : Route 4 5 8 1 23 1 6 :=
  (Route.split 4 5 3 5 1 0 8 15 0 1 6 (Route.bc (Route.ab part264)) part271)
private theorem part273 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part60) (Route.bc part60)))
private theorem part274 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part4) (Route.bc part153))
private theorem part275 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part197))))
private theorem part276 : Route 4 4 5 1 6 10 1 :=
  (Route.split 4 4 2 3 0 1 3 3 4 6 1 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part275)))
private theorem part277 : Route 4 5 9 1 25 2 6 :=
  (Route.split 4 5 4 5 1 0 10 15 1 1 6 (Route.bc (Route.ab part276)) part271)
private theorem part278 : Route 4 5 17 2 48 3 5 :=
  (Route.split 4 5 8 9 1 1 23 25 1 2 5 part272 part277)
private theorem part279 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part55 part60)
private theorem part280 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part279) (Route.bc part279)))
private theorem part281 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 1 0 0 1 3 4 1 part54 part27)
private theorem part282 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part55 part27)
private theorem part283 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 1 1 1 2 7 (Route.bc part281) (Route.bc part282)))
private theorem part284 : Route 2 4 17 1 4 14 3 :=
  (Route.split 2 4 8 9 0 1 2 2 7 7 3 part280 part283)
private theorem part285 : Route 4 4 17 2 3 28 6 :=
  (Route.ab (Route.bc (Route.split 4 17 2 2 1 1 14 14 3 3 3 (Route.bc (Route.ab part284)) (Route.bc (Route.ab part284)))))
private theorem part286 : Route 4 6 17 3 42 2 9 :=
  (Route.bc (Route.split 4 17 2 4 1 2 14 28 3 6 2 (Route.bc (Route.ab part284)) (Route.bc (Route.ab part285))))
private theorem part287 : Route 4 11 17 5 90 0 14 :=
  (Route.bc (Route.split 4 17 5 6 2 3 48 42 5 9 0 (Route.bc part278) (Route.bc part286)))
private theorem part288 : Route 8 11 17 10 85 0 28 :=
  (Route.ab (Route.bc (Route.split 11 17 4 4 5 5 0 0 14 14 85 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part287)))))
private theorem part289 : Route 11 12 17 15 0 80 42 :=
  (Route.bc (Route.split 11 17 4 8 5 10 0 0 14 28 80 (Route.bc (Route.ab part287)) (Route.bc (Route.ab part288))))
private theorem part290 : Route 11 17 20 25 0 70 70 :=
  (Route.split 11 17 8 12 10 15 0 0 28 42 70 (Route.bc (Route.ab part288)) (Route.bc part289))
private theorem part291 : Route 11 20 33 48 0 137 47 :=
  (Route.split 11 20 16 17 23 25 0 0 67 70 47 (Route.bc part252) (Route.bc part290))
private theorem part292 : Route 11 20 65 95 0 270 0 :=
  (Route.split 11 20 32 33 47 48 0 0 133 137 0 part260 part291)
private theorem part293 : Route 11 39 65 185 0 180 0 :=
  (Route.bc (Route.split 11 65 19 20 90 95 0 0 0 0 180 (Route.bc part207) (Route.bc part292)))
private theorem part294 : Route 11 65 77 365 0 0 0 :=
  (Route.split 11 65 38 39 180 185 0 0 0 0 0 (Route.bc part208) (Route.bc part293))
theorem route_11_65_77 : Route 11 65 77 365 0 0 0 := part294
private theorem part295 : Route 4 5 16 2 38 2 7 :=
  (Route.split 4 5 8 8 1 1 19 19 1 1 7 part25 part25)
private theorem part296 : Route 2 3 8 1 9 1 2 :=
  (Route.split 2 3 4 4 1 0 3 6 1 0 2 part274 part86)
private theorem part297 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part86 part86)
private theorem part298 : Route 2 3 16 1 21 1 2 :=
  (Route.split 2 3 8 8 1 0 9 12 1 0 2 part296 part297)
private theorem part299 : Route 2 3 8 0 13 2 2 :=
  (Route.split 2 3 4 4 0 0 8 5 0 2 2 part113 part230)
private theorem part300 : Route 2 3 8 0 16 0 2 :=
  (Route.split 2 3 4 4 0 0 8 8 0 0 2 part113 part113)
private theorem part301 : Route 2 3 16 0 29 2 2 :=
  (Route.split 2 3 8 8 0 0 13 16 2 0 2 part299 part300)
private theorem part302 : Route 2 6 16 1 50 1 4 :=
  (Route.bc (Route.split 2 16 3 3 1 0 21 29 2 2 1 (Route.bc part298) (Route.bc part301)))
private theorem part303 : Route 4 6 16 2 49 2 8 :=
  (Route.ab (Route.bc (Route.split 6 16 2 2 1 1 1 1 4 4 49 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part302)))))
private theorem part304 : Route 4 11 16 4 87 0 15 :=
  (Route.bc (Route.split 4 16 5 6 2 2 38 49 7 8 0 (Route.bc part295) (Route.bc part303)))
private theorem part305 : Route 4 11 33 9 177 0 10 :=
  (Route.split 4 11 16 17 4 5 87 90 0 0 10 part304 part287)
private theorem part306 : Route 8 11 33 18 168 0 20 :=
  (Route.ab (Route.bc (Route.split 11 33 4 4 9 9 0 0 10 10 168 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part305)))))
private theorem part307 : Route 3 5 5 0 10 0 9 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 0 3 6 10 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part122)))))
private theorem part308 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 6 3 1 2 0 (Route.bc part150) (Route.bc part45))
private theorem part309 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part308)))))
private theorem part310 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part150)))))
private theorem part311 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part310)))
private theorem part312 : Route 3 3 6 0 9 9 0 :=
  (Route.split 3 3 3 3 0 0 3 6 6 3 0 (Route.bc (Route.ab part311)) (Route.bc (Route.ab (Route.bc part311))))
private theorem part313 : Route 3 5 6 0 15 9 0 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 9 0 0 9 (Route.bc (Route.ab part309)) (Route.bc part312)))
private theorem part314 : Route 3 5 11 0 25 18 0 :=
  (Route.split 3 5 5 6 0 0 10 15 9 9 0 (Route.bc part307) part313)
private theorem part315 : Route 3 3 6 0 6 10 1 :=
  (Route.split 3 3 3 3 0 0 3 3 5 5 1 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part48)))
private theorem part316 : Route 3 3 11 1 11 17 0 :=
  (Route.split 3 3 5 6 1 0 5 6 7 10 0 part155 part315)
private theorem part317 : Route 3 3 5 0 6 9 0 :=
  (Route.split 3 3 2 3 0 0 3 3 3 6 0 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part311)))
private theorem part318 : Route 3 3 11 0 15 18 0 :=
  (Route.split 3 3 5 6 0 0 6 9 9 9 0 part317 part312)
private theorem part319 : Route 3 6 11 1 26 17 0 :=
  (Route.bc (Route.split 3 11 3 3 1 0 11 15 0 0 17 (Route.bc part316) (Route.bc part318)))
private theorem part320 : Route 3 11 11 1 51 0 17 :=
  (Route.split 3 11 5 6 0 1 25 26 0 0 17 (Route.bc part314) (Route.bc part319))
private theorem part321 : Route 4 4 5 1 8 8 1 :=
  (Route.split 4 4 2 3 0 1 3 5 4 4 1 (Route.bc (Route.ab part273)) (Route.bc (Route.ab (Route.bc part87))))
private theorem part322 : Route 2 5 7 1 15 0 4 :=
  (Route.split 2 5 2 5 0 1 5 10 0 0 4 (Route.bc part5) part31)
private theorem part323 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part26 part60)
private theorem part324 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part310 part230)
private theorem part325 : Route 2 5 7 0 16 2 4 :=
  (Route.bc (Route.split 2 7 2 3 0 0 5 11 2 2 2 (Route.bc (Route.ab part323)) (Route.bc part324)))
private theorem part326 : Route 4 5 7 1 15 2 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 0 0 2 4 4 15 (Route.bc (Route.ab part322)) (Route.bc (Route.ab part325)))))
private theorem part327 : Route 4 5 11 2 23 3 7 :=
  (Route.split 4 5 4 7 1 1 8 15 1 2 7 (Route.bc part321) part326)
private theorem part328 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part26 part153)
private theorem part329 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 1 1 1 2 4 (Route.bc part328) (Route.bc part84)))
private theorem part330 : Route 2 4 11 1 4 8 3 :=
  (Route.split 2 4 5 6 0 1 2 2 4 4 3 part209 part329)
private theorem part331 : Route 4 4 11 2 3 16 6 :=
  (Route.ab (Route.bc (Route.split 4 11 2 2 1 1 8 8 3 3 3 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part330)))))
private theorem part332 : Route 4 6 11 3 24 2 9 :=
  (Route.bc (Route.split 4 11 2 4 1 2 8 16 3 6 2 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part331))))
private theorem part333 : Route 4 11 11 5 47 0 16 :=
  (Route.bc (Route.split 4 11 5 6 2 3 23 24 7 9 0 (Route.bc part327) (Route.bc part332)))
private theorem part334 : Route 7 11 11 6 46 0 33 :=
  (Route.ab (Route.bc (Route.split 11 11 3 4 1 5 0 0 17 16 46 (Route.bc (Route.ab part320)) (Route.bc (Route.ab part333)))))
private theorem part335 : Route 2 5 6 1 12 5 0 :=
  (Route.split 2 5 3 3 1 0 6 6 2 3 0 (Route.bc part30) (Route.bc part77))
private theorem part336 : Route 2 5 11 1 22 10 0 :=
  (Route.split 2 5 5 6 0 1 10 12 5 5 0 (Route.bc part120) part335)
private theorem part337 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part65)) (Route.bc part4))
private theorem part338 : Route 2 3 6 0 8 1 3 :=
  (Route.split 2 3 3 3 0 0 5 3 0 1 3 part337 part47)
private theorem part339 : Route 2 5 6 0 13 1 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 5 8 2 3 1 (Route.bc (Route.ab part84)) (Route.bc part338)))
private theorem part340 : Route 2 6 6 1 15 0 5 :=
  (Route.split 2 6 3 3 0 1 9 6 0 0 5 (Route.bc part309) (Route.bc part157))
private theorem part341 : Route 2 6 11 1 28 10 0 :=
  (Route.split 2 6 5 6 0 1 13 15 5 5 0 (Route.bc part339) (Route.bc part340))
private theorem part342 : Route 2 11 11 2 50 0 9 :=
  (Route.split 2 11 5 6 1 1 22 28 0 0 9 (Route.bc part336) (Route.bc part341))
private theorem part343 : Route 4 11 11 4 48 0 18 :=
  (Route.ab (Route.bc (Route.split 11 11 2 2 2 2 0 0 9 9 48 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part342)))))
private theorem part344 : Route 5 11 11 3 49 0 26 :=
  (Route.ab (Route.bc (Route.split 11 11 2 3 2 1 0 0 9 17 49 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part320)))))
private theorem part345 : Route 9 11 11 7 45 0 44 :=
  (Route.ab (Route.bc (Route.split 11 11 4 5 4 3 0 0 18 26 45 (Route.bc (Route.ab part343)) (Route.bc (Route.ab part344)))))
private theorem part346 : Route 11 11 16 13 0 77 39 :=
  (Route.split 11 11 7 9 6 7 0 0 33 44 39 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part345)))
private theorem part347 : Route 10 11 11 7 45 0 50 :=
  (Route.ab (Route.bc (Route.split 11 11 3 7 1 6 0 0 17 33 45 (Route.bc (Route.ab part320)) (Route.bc (Route.ab part334)))))
private theorem part348 : Route 11 11 17 13 0 83 39 :=
  (Route.split 11 11 7 10 6 7 0 0 33 50 39 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part347)))
private theorem part349 : Route 11 11 33 26 0 160 26 :=
  (Route.split 11 11 16 17 13 13 0 0 77 83 26 part346 part348)
private theorem part350 : Route 11 19 33 44 0 142 46 :=
  (Route.bc (Route.split 11 33 8 11 18 26 0 0 20 26 142 (Route.bc (Route.ab part306)) (Route.bc part349)))
private theorem part351 : Route 11 19 66 90 0 281 0 :=
  (Route.split 11 19 33 33 46 44 0 0 139 142 0 part206 part350)
private theorem part352 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 1 0 0 1 0 (Route.ab part38) part239)
private theorem part353 : Route 1 2 3 1 2 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 1 0 0 1 (Route.bc part10) (Route.bc part352)))
private theorem part354 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part38 (Route.ab part38))
private theorem part355 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part354)
private theorem part356 : Route 1 2 3 0 3 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 2 1 0 1 (Route.bc part355) (Route.bc (Route.ab part10))))
private theorem part357 : Route 2 2 3 1 2 2 1 :=
  (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 2 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part356))))
private theorem part358 : Route 2 3 4 1 5 1 2 :=
  (Route.split 2 3 2 2 0 1 3 2 0 1 2 (Route.bc part4) (Route.bc part357))
private theorem part359 : Route 3 4 4 1 1 5 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 2 5 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part358)))
private theorem part360 : Route 4 4 5 1 8 9 1 :=
  (Route.split 4 4 2 3 0 1 3 5 4 5 1 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part359)))
private theorem part361 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part237)) (Route.bc part8))
private theorem part362 : Route 2 3 4 0 7 1 2 :=
  (Route.split 2 3 2 2 0 0 4 3 0 1 2 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part361)))
private theorem part363 : Route 2 4 5 0 10 4 1 :=
  (Route.split 2 4 2 3 0 0 3 7 2 2 1 (Route.bc (Route.ab part60)) (Route.bc part362))
private theorem part364 : Route 4 4 5 0 9 10 1 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 5 1 0 10 (Route.bc (Route.ab part363)) (Route.bc (Route.ab part6))))
private theorem part365 : Route 4 5 8 1 19 2 8 :=
  (Route.split 4 5 4 4 1 0 9 10 1 1 8 (Route.bc (Route.ab part360)) (Route.bc (Route.ab part364)))
private theorem part366 : Route 4 5 16 2 38 3 7 :=
  (Route.split 4 5 8 8 1 1 19 19 2 1 7 part365 part25)
private theorem part367 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part47)))
private theorem part368 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part151)))
private theorem part369 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part367)) (Route.bc (Route.ab part368)))
private theorem part370 : Route 4 6 7 1 21 1 9 :=
  (Route.split 4 6 3 4 0 1 9 12 1 0 9 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part63)))
private theorem part371 : Route 4 5 6 1 14 9 1 :=
  (Route.split 4 5 3 3 1 0 8 6 3 6 1 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part78)))
private theorem part372 : Route 4 6 9 2 26 1 8 :=
  (Route.split 4 6 4 5 1 1 12 14 0 1 8 (Route.bc (Route.ab part63)) (Route.bc part371))
private theorem part373 : Route 4 6 16 3 47 2 7 :=
  (Route.split 4 6 7 9 1 2 21 26 1 1 7 part370 part372)
private theorem part374 : Route 4 11 16 5 85 0 14 :=
  (Route.bc (Route.split 4 16 5 6 2 3 38 47 7 7 0 (Route.bc part366) (Route.bc part373)))
private theorem part375 : Route 4 11 33 10 175 0 9 :=
  (Route.split 4 11 16 17 5 5 85 90 0 0 9 part374 part287)
private theorem part376 : Route 4 11 66 19 352 0 0 :=
  (Route.split 4 11 33 33 10 9 175 177 0 0 0 part375 part305)
private theorem part377 : Route 8 11 66 38 333 0 0 :=
  (Route.ab (Route.bc (Route.split 11 66 4 4 19 19 0 0 0 0 333 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part376)))))
private theorem part378 : Route 11 12 66 57 0 314 0 :=
  (Route.bc (Route.split 11 66 4 8 19 38 0 0 0 0 314 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part377))))
private theorem part379 : Route 11 20 66 95 0 276 0 :=
  (Route.bc (Route.split 11 66 8 12 38 57 0 0 0 0 276 (Route.bc (Route.ab part377)) (Route.bc part378)))
private theorem part380 : Route 11 39 66 185 0 186 0 :=
  (Route.bc (Route.split 11 66 19 20 90 95 0 0 0 0 186 (Route.bc part351) (Route.bc part379)))
private theorem part381 : Route 5 11 16 6 84 0 18 :=
  (Route.split 5 11 8 8 3 3 42 42 0 0 18 (Route.bc part256) (Route.bc part256))
private theorem part382 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part239)
private theorem part383 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part382) (Route.bc part10)))
private theorem part384 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part41)))))
private theorem part385 : Route 2 3 3 1 1 2 2 :=
  (Route.split 2 3 1 2 0 1 0 1 1 1 2 (Route.bc (Route.ab part46)) (Route.bc part384))
private theorem part386 : Route 2 3 5 1 1 4 2 :=
  (Route.split 2 3 2 3 0 1 0 1 2 2 2 (Route.bc part83) part385)
private theorem part387 : Route 2 5 5 1 1 4 4 :=
  (Route.split 2 5 2 3 0 1 0 1 2 2 4 (Route.bc part222) (Route.bc part386))
private theorem part388 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part337)) part48)
private theorem part389 : Route 3 5 5 0 2 6 8 :=
  (Route.bc (Route.split 3 5 2 3 0 0 1 1 3 5 6 (Route.bc (Route.ab part77)) (Route.bc part388)))
private theorem part390 : Route 5 5 5 1 1 10 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 0 4 6 4 8 1 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part389)))))
private theorem part391 : Route 1 5 6 0 15 3 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 6 9 0 0 3 (Route.bc part68) (Route.bc part308)))
private theorem part392 : Route 5 5 6 1 12 14 1 :=
  (Route.bc (Route.split 5 6 1 4 0 1 3 9 0 1 14 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part371))))
private theorem part393 : Route 5 5 11 2 22 26 0 :=
  (Route.split 5 5 5 6 1 1 10 12 12 14 0 (Route.bc (Route.ab part390)) part392)
private theorem part394 : Route 5 9 11 3 48 21 0 :=
  (Route.bc (Route.split 5 11 4 5 1 2 22 26 0 0 21 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part393))))
private theorem part395 : Route 5 11 17 6 90 0 18 :=
  (Route.split 5 11 8 9 3 3 42 48 0 0 18 (Route.bc part256) (Route.bc part394))
private theorem part396 : Route 5 11 33 12 174 0 12 :=
  (Route.split 5 11 16 17 6 6 84 90 0 0 12 part381 part395)
private theorem part397 : Route 1 3 5 0 6 0 2 :=
  (Route.split 1 3 2 3 0 0 3 3 0 0 2 (Route.bc part65) part45)
private theorem part398 : Route 1 5 5 0 11 0 3 :=
  (Route.bc (Route.split 1 5 2 3 0 0 5 6 1 2 0 (Route.bc part221) (Route.bc part397)))
private theorem part399 : Route 3 5 5 1 10 0 7 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 1 0 0 3 4 10 (Route.bc (Route.ab part398)) (Route.bc (Route.ab part31)))))
private theorem part400 : Route 2 5 12 0 30 0 5 :=
  (Route.split 2 5 6 6 0 0 15 15 0 0 5 part32 part32)
private theorem part401 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part83) (Route.bc part83))
private theorem part402 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part83) (Route.bc part4))
private theorem part403 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 4 4 0 1 3 0 2 3 2 part402 part163)
private theorem part404 : Route 2 3 12 1 3 9 2 :=
  (Route.split 2 3 4 8 0 1 0 3 4 5 2 part401 part403)
private theorem part405 : Route 3 3 12 0 4 20 3 :=
  (Route.split 3 3 6 6 0 0 2 2 10 10 3 part49 part49)
private theorem part406 : Route 3 5 12 1 29 3 5 :=
  (Route.bc (Route.split 3 12 2 3 1 0 9 20 2 3 3 (Route.bc (Route.ab part404)) (Route.bc (Route.ab part405))))
private theorem part407 : Route 5 5 12 1 3 29 10 :=
  (Route.bc (Route.split 5 12 2 3 0 1 0 3 5 5 29 (Route.bc (Route.ab part400)) (Route.bc (Route.ab part406))))
private theorem part408 : Route 5 5 14 2 3 33 9 :=
  (Route.split 5 5 2 12 1 1 0 3 4 29 9 (Route.bc (Route.ab part31)) part407)
private theorem part409 : Route 5 5 17 3 3 40 8 :=
  (Route.split 5 5 3 14 1 2 0 3 7 33 8 (Route.bc (Route.ab part399)) part408)
private theorem part410 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 2 3 4 3 0 part12 part4)
private theorem part411 : Route 2 3 6 0 8 7 0 :=
  (Route.split 2 3 3 3 0 0 5 3 3 4 0 (Route.bc part337) (Route.bc part99))
private theorem part412 : Route 2 5 6 0 13 7 0 :=
  (Route.bc (Route.split 2 6 2 3 0 0 5 8 0 0 7 (Route.bc part410) (Route.bc part411)))
private theorem part413 : Route 5 6 7 1 21 1 12 :=
  (Route.split 5 6 2 5 0 1 7 14 0 1 12 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part392)))
private theorem part414 : Route 5 6 10 2 28 2 11 :=
  (Route.split 5 6 5 5 1 1 14 14 1 1 11 (Route.bc (Route.ab part392)) (Route.bc (Route.ab part392)))
private theorem part415 : Route 5 6 17 3 49 3 10 :=
  (Route.split 5 6 7 10 1 2 21 28 1 2 10 part413 part414)
private theorem part416 : Route 5 11 17 6 89 0 18 :=
  (Route.bc (Route.split 5 17 5 6 3 3 40 49 8 10 0 (Route.bc (Route.ab part409)) (Route.bc part415)))
private theorem part417 : Route 5 11 33 12 173 0 12 :=
  (Route.split 5 11 16 17 6 6 84 89 0 0 12 part381 part416)
private theorem part418 : Route 5 11 66 24 347 0 0 :=
  (Route.split 5 11 33 33 12 12 174 173 0 0 0 part396 part417)
private theorem part419 : Route 9 11 66 43 328 0 0 :=
  (Route.ab (Route.bc (Route.split 11 66 4 5 19 24 0 0 0 0 328 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part418)))))
private theorem part420 : Route 10 11 66 48 323 0 0 :=
  (Route.ab (Route.bc (Route.split 11 66 5 5 24 24 0 0 0 0 323 (Route.bc (Route.ab part418)) (Route.bc (Route.ab part418)))))
private theorem part421 : Route 11 19 66 91 0 280 0 :=
  (Route.bc (Route.split 11 66 9 10 43 48 0 0 0 0 280 (Route.bc (Route.ab part419)) (Route.bc (Route.ab part420))))
private theorem part422 : Route 11 39 66 186 0 185 0 :=
  (Route.bc (Route.split 11 66 19 20 91 95 0 0 0 0 185 (Route.bc part421) (Route.bc part379)))
private theorem part423 : Route 11 66 78 371 0 0 0 :=
  (Route.split 11 66 39 39 185 186 0 0 0 0 0 (Route.bc part380) (Route.bc part422))
theorem route_11_66_78 : Route 11 66 78 371 0 0 0 := part423
private theorem part424 : Route 3 3 6 0 1 5 6 :=
  (Route.split 3 3 3 3 0 0 0 1 3 2 6 part311 part158)
private theorem part425 : Route 1 2 6 0 6 0 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 0 1 part46 part46)
private theorem part426 : Route 1 4 6 0 12 0 2 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 1 1 0 (Route.bc part425) (Route.bc part425)))
private theorem part427 : Route 1 6 8 0 24 4 0 :=
  (Route.split 1 6 4 4 0 0 12 12 2 2 0 (Route.bc part426) (Route.bc part426))
private theorem part428 : Route 2 2 4 0 4 4 0 :=
  (Route.split 2 2 2 2 0 0 2 2 2 2 0 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3)))
private theorem part429 : Route 2 2 8 0 7 9 0 :=
  (Route.split 2 2 4 4 0 0 4 3 4 5 0 part428 part58)
private theorem part430 : Route 2 4 4 1 6 0 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 3 3 2 1 0 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part54))))
private theorem part431 : Route 2 4 8 1 14 6 0 :=
  (Route.split 2 4 4 4 1 0 6 8 3 3 0 (Route.bc part430) (Route.bc part74))
private theorem part432 : Route 2 6 8 1 23 6 0 :=
  (Route.bc (Route.split 2 8 2 4 0 1 9 14 0 0 6 (Route.bc (Route.ab part429)) (Route.bc part431)))
private theorem part433 : Route 3 6 8 1 23 10 0 :=
  (Route.ab (Route.bc (Route.split 6 8 1 2 0 1 4 6 0 0 23 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part432)))))
private theorem part434 : Route 3 6 11 1 28 16 0 :=
  (Route.split 3 6 3 8 0 1 5 23 6 10 0 (Route.bc (Route.ab part424)) part433)
private theorem part435 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part10) (Route.bc part65))
private theorem part436 : Route 1 3 5 0 7 3 0 :=
  (Route.split 1 3 2 3 0 0 3 4 1 2 0 (Route.bc part46) (Route.bc part435))
private theorem part437 : Route 1 5 6 0 13 0 3 :=
  (Route.split 1 5 3 3 0 0 6 7 0 0 3 (Route.bc part118) (Route.bc part436))
private theorem part438 : Route 5 5 6 1 1 12 12 :=
  (Route.bc (Route.split 5 6 1 4 0 1 0 1 3 9 12 (Route.bc (Route.ab part437)) (Route.bc (Route.ab part89))))
private theorem part439 : Route 5 6 6 1 15 1 14 :=
  (Route.split 5 6 1 5 0 1 3 12 0 1 14 (Route.bc (Route.ab part391)) (Route.bc part392))
private theorem part440 : Route 5 6 11 2 27 26 0 :=
  (Route.split 5 6 5 6 1 1 12 15 12 14 0 (Route.bc (Route.ab part438)) (Route.bc part439))
private theorem part441 : Route 6 8 11 3 42 26 0 :=
  (Route.bc (Route.split 6 11 3 5 1 2 16 26 0 0 26 (Route.bc (Route.ab part434)) (Route.bc (Route.ab part440))))
private theorem part442 : Route 8 11 11 6 47 0 39 :=
  (Route.split 8 11 5 6 3 3 21 26 0 0 39 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part441)))
private theorem part443 : Route 8 11 20 11 85 0 34 :=
  (Route.split 8 11 9 11 5 6 38 47 0 0 34 (Route.bc part82) part442)
private theorem part444 : Route 8 11 39 22 164 0 23 :=
  (Route.split 8 11 19 20 11 11 79 85 0 0 23 part106 part443)
private theorem part445 : Route 11 16 39 44 0 142 46 :=
  (Route.bc (Route.split 11 39 8 8 22 22 0 0 23 23 142 (Route.bc (Route.ab part444)) (Route.bc (Route.ab part444))))
private theorem part446 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part46) (Route.bc part46))
private theorem part447 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part83)))
private theorem part448 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part447)) (Route.bc (Route.ab part18)))
private theorem part449 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 1 4 0 1 2 5 0 1 5 (Route.bc (Route.ab part446)) part448)
private theorem part450 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 1 5 0 1 2 7 0 1 5 (Route.bc (Route.ab part446)) part449)
private theorem part451 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 1 6 0 1 2 9 0 1 5 (Route.bc (Route.ab part446)) part450)
private theorem part452 : Route 3 4 8 1 13 1 5 :=
  (Route.split 3 4 1 7 0 1 2 11 0 1 5 (Route.bc (Route.ab part446)) part451)
private theorem part453 : Route 3 4 9 1 15 1 5 :=
  (Route.split 3 4 1 8 0 1 2 13 0 1 5 (Route.bc (Route.ab part446)) part452)
private theorem part454 : Route 4 6 9 2 2 14 10 :=
  (Route.bc (Route.split 4 9 3 3 1 1 1 1 5 5 14 (Route.bc (Route.ab part453)) (Route.bc (Route.ab part453))))
private theorem part455 : Route 4 9 9 3 3 13 15 :=
  (Route.bc (Route.split 4 9 3 6 1 2 1 2 5 10 13 (Route.bc (Route.ab part453)) (Route.bc part454)))
private theorem part456 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part457 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part10 part456)
private theorem part458 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part457) (Route.bc part457)))
private theorem part459 : Route 1 3 7 0 9 4 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 3 6 0 0 4 (Route.bc part457) (Route.bc part458)))
private theorem part460 : Route 3 3 8 0 2 14 3 :=
  (Route.split 3 3 4 4 0 0 1 1 7 7 3 part367 part367)
private theorem part461 : Route 3 7 8 1 27 1 8 :=
  (Route.bc (Route.split 3 8 3 4 0 1 14 13 3 5 1 (Route.bc (Route.ab part460)) (Route.bc part452)))
private theorem part462 : Route 3 7 9 1 31 1 8 :=
  (Route.split 3 7 1 8 0 1 4 27 0 1 8 (Route.bc (Route.ab part459)) part461)
private theorem part463 : Route 6 7 9 2 30 2 16 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 1 1 1 8 8 30 (Route.bc (Route.ab part462)) (Route.bc (Route.ab part462)))))
private theorem part464 : Route 7 9 9 3 3 24 29 :=
  (Route.split 7 9 3 6 1 2 1 2 8 16 29 (Route.bc (Route.ab part462)) (Route.bc (Route.ab part463)))
private theorem part465 : Route 9 9 11 6 37 44 0 :=
  (Route.split 9 9 4 7 3 3 13 24 15 29 0 (Route.bc (Route.ab part455)) (Route.bc (Route.ab part464)))
private theorem part466 : Route 9 11 17 11 84 0 32 :=
  (Route.split 9 11 8 9 5 6 40 44 0 0 32 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part465)))
private theorem part467 : Route 10 11 17 12 83 0 36 :=
  (Route.ab (Route.bc (Route.split 11 17 5 5 6 6 0 0 18 18 83 (Route.bc (Route.ab part416)) (Route.bc (Route.ab part416)))))
private theorem part468 : Route 11 17 19 23 0 68 72 :=
  (Route.split 11 17 9 10 11 12 0 0 32 36 72 (Route.bc (Route.ab part466)) (Route.bc (Route.ab part467)))
private theorem part469 : Route 11 17 39 48 0 138 47 :=
  (Route.split 11 17 19 20 23 25 0 0 68 70 47 part468 part290)
private theorem part470 : Route 11 33 39 92 0 94 93 :=
  (Route.bc (Route.split 11 39 16 17 44 48 0 0 46 47 94 (Route.bc part445) (Route.bc part469)))
private theorem part471 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part472 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part2 part41)
private theorem part473 : Route 1 2 9 0 8 1 1 :=
  (Route.split 1 2 4 5 0 0 4 4 0 1 1 part471 part472)
private theorem part474 : Route 2 3 9 0 2 8 3 :=
  (Route.bc (Route.split 2 9 1 2 0 0 1 1 1 2 8 (Route.bc (Route.ab part473)) (Route.bc part282)))
private theorem part475 : Route 1 2 3 0 4 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 2 (Route.bc part64) (Route.bc part64)))
private theorem part476 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 1 4 0 0 2 (Route.bc part10) (Route.bc part475))
private theorem part477 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part435)) (Route.bc (Route.ab part29))))
private theorem part478 : Route 3 3 6 1 1 6 4 :=
  (Route.split 3 3 3 3 0 1 1 0 3 3 4 part48 part477)
private theorem part479 : Route 3 3 8 1 1 9 4 :=
  (Route.split 3 3 2 6 0 1 0 1 3 6 4 (Route.bc (Route.ab part337)) part478)
private theorem part480 : Route 3 3 9 1 1 11 4 :=
  (Route.split 3 3 1 8 0 1 0 1 2 9 4 (Route.bc (Route.ab part476)) part479)
private theorem part481 : Route 3 5 9 1 19 1 7 :=
  (Route.bc (Route.split 3 9 2 3 0 1 8 11 3 4 1 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part480))))
private theorem part482 : Route 2 6 9 1 3 7 5 :=
  (Route.bc (Route.split 2 9 2 4 0 1 1 2 2 3 7 (Route.bc part282) (Route.bc part283)))
private theorem part483 : Route 2 3 9 1 11 1 2 :=
  (Route.split 2 3 1 8 0 1 2 9 0 1 2 (Route.bc (Route.ab part65)) part296)
private theorem part484 : Route 3 4 9 1 2 11 5 :=
  (Route.bc (Route.split 3 9 2 2 0 1 1 1 3 2 11 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part483))))
private theorem part485 : Route 3 6 9 1 3 11 8 :=
  (Route.bc (Route.split 3 9 2 4 0 1 1 2 3 5 11 (Route.bc (Route.ab part144)) (Route.bc part484)))
private theorem part486 : Route 5 6 9 2 2 18 13 :=
  (Route.ab (Route.bc (Route.split 6 9 2 3 1 1 7 11 5 8 2 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part485)))))
private theorem part487 : Route 5 9 9 3 3 17 20 :=
  (Route.bc (Route.split 5 9 3 6 1 2 1 2 7 13 17 (Route.bc (Route.ab part481)) (Route.bc part486)))
private theorem part488 : Route 2 8 9 1 4 7 7 :=
  (Route.bc (Route.split 2 9 2 6 0 1 1 3 2 5 7 (Route.bc part282) (Route.bc part482)))
private theorem part489 : Route 2 9 9 1 5 7 8 :=
  (Route.bc (Route.split 2 9 1 8 0 1 1 4 1 7 7 (Route.bc (Route.ab part473)) (Route.bc part488)))
private theorem part490 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part448)))
private theorem part491 : Route 4 4 9 1 2 19 5 :=
  (Route.split 4 4 4 5 0 1 1 1 9 10 5 (Route.bc part62) part490)
private theorem part492 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part27))))
private theorem part493 : Route 1 1 4 0 2 3 0 :=
  (Route.split 1 1 2 2 0 0 1 1 2 1 0 part238 part1)
private theorem part494 : Route 1 2 4 0 5 2 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 2 3 0 0 2 (Route.bc part456) (Route.bc (Route.ab part493))))
private theorem part495 : Route 2 3 4 0 5 5 0 :=
  (Route.bc (Route.split 2 4 1 2 0 0 2 3 0 0 5 (Route.bc (Route.ab part494)) (Route.bc part58)))
private theorem part496 : Route 2 4 5 0 8 0 5 :=
  (Route.split 2 4 2 3 0 0 3 5 0 0 5 (Route.bc part58) (Route.bc part495))
private theorem part497 : Route 4 4 5 0 1 8 9 :=
  (Route.bc (Route.split 4 5 2 2 0 0 1 0 4 5 8 (Route.bc (Route.ab part492)) (Route.bc (Route.ab part496))))
private theorem part498 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part238)))
private theorem part499 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part498)
private theorem part500 : Route 1 2 5 0 6 0 1 :=
  (Route.split 1 2 2 3 0 0 2 4 0 0 1 part2 part499)
private theorem part501 : Route 1 4 5 0 11 0 2 :=
  (Route.bc (Route.split 1 5 2 2 0 0 5 6 1 1 0 (Route.bc part221) (Route.bc part500)))
private theorem part502 : Route 4 5 5 1 1 7 10 :=
  (Route.split 4 5 1 4 0 1 0 1 2 5 10 (Route.bc (Route.ab part501)) (Route.bc part490))
private theorem part503 : Route 4 5 9 1 2 19 7 :=
  (Route.split 4 5 4 5 0 1 1 1 9 10 7 (Route.bc part497) (Route.bc part502))
private theorem part504 : Route 4 9 9 2 4 12 18 :=
  (Route.split 4 9 4 5 1 1 2 2 5 7 18 (Route.bc part491) (Route.bc part503))
private theorem part505 : Route 6 9 9 3 3 20 25 :=
  (Route.ab (Route.bc (Route.split 9 9 2 4 1 2 8 12 7 18 3 (Route.bc (Route.ab (Route.bc part489))) (Route.bc (Route.ab part504)))))
private theorem part506 : Route 9 9 11 6 37 45 0 :=
  (Route.split 9 9 5 6 3 3 17 20 20 25 0 (Route.bc (Route.ab part487)) (Route.bc (Route.ab part505)))
private theorem part507 : Route 9 10 11 6 42 45 0 :=
  (Route.bc (Route.split 9 11 5 5 3 3 21 21 0 0 45 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part394))))
private theorem part508 : Route 9 11 19 12 79 0 39 :=
  (Route.split 9 11 9 10 6 6 37 42 0 0 39 (Route.bc part506) (Route.bc part507))
private theorem part509 : Route 3 4 7 0 15 8 1 :=
  (Route.split 3 4 3 4 0 0 7 8 3 5 1 (Route.bc (Route.ab part367)) (Route.bc part166))
private theorem part510 : Route 1 2 7 0 8 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part457)) (Route.bc (Route.ab part457))))
private theorem part511 : Route 1 3 7 0 12 3 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 4 8 0 0 3 (Route.bc (Route.ab part457)) (Route.bc part510)))
private theorem part512 : Route 1 5 7 0 20 3 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 8 12 0 0 3 (Route.bc part510) (Route.bc part511)))
private theorem part513 : Route 2 2 7 0 5 9 0 :=
  (Route.split 2 2 3 4 0 0 2 3 4 5 0 part12 part58)
private theorem part514 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part153)))
private theorem part515 : Route 2 3 7 1 10 4 0 :=
  (Route.split 2 3 3 4 0 1 6 4 1 3 0 part151 part514)
private theorem part516 : Route 2 5 7 1 19 4 0 :=
  (Route.bc (Route.split 2 7 2 3 0 1 9 10 0 0 4 (Route.bc (Route.ab part513)) (Route.bc part515)))
private theorem part517 : Route 3 5 7 1 19 7 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 3 4 0 0 19 (Route.bc (Route.ab part512)) (Route.bc (Route.ab part516)))))
private theorem part518 : Route 3 7 9 1 34 1 7 :=
  (Route.split 3 7 4 5 0 1 15 19 1 0 7 (Route.bc part509) (Route.bc part517))
private theorem part519 : Route 3 9 11 2 49 12 0 :=
  (Route.split 3 9 4 7 1 1 15 34 5 7 0 (Route.bc part453) (Route.bc part518))
private theorem part520 : Route 6 6 11 2 27 32 0 :=
  (Route.ab (Route.bc (Route.split 6 11 3 3 1 1 16 16 0 0 27 (Route.bc (Route.ab part434)) (Route.bc (Route.ab part434)))))
private theorem part521 : Route 6 9 11 3 48 26 0 :=
  (Route.bc (Route.split 6 11 3 6 1 2 16 32 0 0 26 (Route.bc (Route.ab part434)) (Route.bc (Route.ab part520))))
private theorem part522 : Route 9 9 11 5 38 46 0 :=
  (Route.bc (Route.split 9 11 3 6 2 3 12 26 0 0 46 (Route.bc (Route.ab part519)) (Route.bc (Route.ab part521))))
private theorem part523 : Route 9 11 20 12 83 0 39 :=
  (Route.split 9 11 9 11 5 7 38 45 0 0 39 (Route.bc part522) part345)
private theorem part524 : Route 9 11 39 24 162 0 27 :=
  (Route.split 9 11 19 20 12 12 79 83 0 0 27 part508 part523)
private theorem part525 : Route 11 17 39 46 0 140 50 :=
  (Route.bc (Route.split 11 39 8 9 22 24 0 0 23 27 140 (Route.bc (Route.ab part444)) (Route.bc (Route.ab part524))))
private theorem part526 : Route 11 34 39 94 0 92 97 :=
  (Route.bc (Route.split 11 39 17 17 46 48 0 0 50 47 92 (Route.bc part525) (Route.bc part469)))
private theorem part527 : Route 11 39 67 186 0 190 0 :=
  (Route.split 11 39 33 34 92 94 0 0 93 97 0 (Route.bc part470) (Route.bc part526))
private theorem part528 : Route 8 11 16 8 83 0 30 :=
  (Route.ab (Route.bc (Route.split 11 16 4 4 4 4 0 0 15 15 83 (Route.bc (Route.ab part304)) (Route.bc (Route.ab part304)))))
private theorem part529 : Route 11 12 16 12 0 79 45 :=
  (Route.bc (Route.split 11 16 4 8 4 8 0 0 15 30 79 (Route.bc (Route.ab part304)) (Route.bc (Route.ab part528))))
private theorem part530 : Route 11 16 20 20 0 75 71 :=
  (Route.split 11 16 8 12 8 12 0 0 30 45 71 (Route.bc (Route.ab part528)) (Route.bc part529))
private theorem part531 : Route 11 20 33 45 0 141 50 :=
  (Route.split 11 20 16 17 20 25 0 0 71 70 50 (Route.bc part530) (Route.bc part290))
private theorem part532 : Route 11 20 34 50 0 140 45 :=
  (Route.split 11 20 17 17 25 25 0 0 70 70 45 (Route.bc part290) (Route.bc part290))
private theorem part533 : Route 11 20 67 95 0 281 0 :=
  (Route.split 11 20 33 34 45 50 0 0 141 140 0 part531 part532)
private theorem part534 : Route 11 40 67 190 0 186 0 :=
  (Route.bc (Route.split 11 67 20 20 95 95 0 0 0 0 186 (Route.bc part533) (Route.bc part533)))
private theorem part535 : Route 11 67 79 376 0 0 0 :=
  (Route.split 11 67 39 40 186 190 0 0 0 0 0 (Route.bc part527) (Route.bc part534))
theorem route_11_67_79 : Route 11 67 79 376 0 0 0 := part535
private theorem part536 : Route 9 11 17 10 86 0 33 :=
  (Route.split 9 11 8 9 5 5 40 46 0 0 33 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part522)))
private theorem part537 : Route 11 17 20 23 0 72 73 :=
  (Route.split 11 17 9 11 10 13 0 0 33 39 73 (Route.bc (Route.ab part536)) (Route.bc part348))
private theorem part538 : Route 11 20 34 48 0 143 47 :=
  (Route.split 11 20 17 17 23 25 0 0 73 70 47 (Route.bc part537) (Route.bc part290))
private theorem part539 : Route 2 2 3 0 0 4 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part499)) (Route.bc (Route.ab part499))))
private theorem part540 : Route 1 2 2 0 1 0 2 :=
  (Route.split 1 2 1 1 0 0 1 0 0 0 2 (Route.bc part238) (Route.bc part33))
private theorem part541 : Route 2 2 3 0 1 4 1 :=
  (Route.split 2 2 1 2 0 0 0 1 2 2 1 (Route.bc (Route.ab part540)) (Route.bc part8))
private theorem part542 : Route 2 3 3 0 1 2 4 :=
  (Route.split 2 3 1 2 0 0 0 1 1 1 4 (Route.bc (Route.ab part499)) (Route.bc part541))
private theorem part543 : Route 2 3 5 0 1 4 4 :=
  (Route.split 2 3 2 3 0 0 0 1 2 2 4 (Route.bc part539) part542)
private theorem part544 : Route 2 5 5 0 2 4 6 :=
  (Route.bc (Route.split 2 5 2 3 0 0 1 1 2 4 4 (Route.bc part27) (Route.bc part543)))
private theorem part545 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part4) part337)
private theorem part546 : Route 3 3 5 1 1 7 3 :=
  (Route.split 3 3 2 3 0 1 1 0 3 4 3 (Route.bc (Route.ab part212)) (Route.bc part477))
private theorem part547 : Route 3 5 5 1 1 6 7 :=
  (Route.split 3 5 2 3 0 1 0 1 3 3 7 (Route.bc (Route.ab part545)) (Route.bc part546))
private theorem part548 : Route 5 5 5 1 1 10 13 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 0 1 4 6 6 7 1 (Route.bc (Route.ab part544)) (Route.bc (Route.ab part547)))))
private theorem part549 : Route 5 5 11 2 22 27 0 :=
  (Route.split 5 5 5 6 1 1 10 12 13 14 0 (Route.bc (Route.ab part548)) part392)
private theorem part550 : Route 5 9 11 4 47 20 0 :=
  (Route.bc (Route.split 5 11 4 5 2 2 20 27 0 0 20 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part549))))
private theorem part551 : Route 9 11 11 7 46 0 44 :=
  (Route.split 9 11 5 6 4 3 20 26 0 0 44 (Route.bc (Route.ab part550)) (Route.bc (Route.ab part521)))
private theorem part552 : Route 11 11 17 13 0 83 40 :=
  (Route.split 11 11 8 9 6 7 0 0 39 44 40 (Route.bc (Route.ab part442)) (Route.bc (Route.ab part551)))
private theorem part553 : Route 11 17 20 23 0 73 73 :=
  (Route.split 11 17 9 11 10 13 0 0 33 40 73 (Route.bc (Route.ab part536)) (Route.bc part552))
private theorem part554 : Route 11 17 20 24 0 72 71 :=
  (Route.split 11 17 10 10 12 12 0 0 36 36 71 (Route.bc (Route.ab part467)) (Route.bc (Route.ab part467)))
private theorem part555 : Route 11 20 34 47 0 144 49 :=
  (Route.split 11 20 17 17 23 24 0 0 73 71 49 (Route.bc part553) (Route.bc part554))
private theorem part556 : Route 11 34 40 95 0 96 96 :=
  (Route.split 11 34 20 20 48 47 0 0 47 49 96 (Route.bc part538) (Route.bc part555))
private theorem part557 : Route 5 11 34 12 179 0 12 :=
  (Route.split 5 11 17 17 6 6 90 89 0 0 12 part395 part416)
private theorem part558 : Route 10 11 34 24 167 0 24 :=
  (Route.ab (Route.bc (Route.split 11 34 5 5 12 12 0 0 12 12 167 (Route.bc (Route.ab part557)) (Route.bc (Route.ab part557)))))
private theorem part559 : Route 11 20 34 48 0 143 48 :=
  (Route.bc (Route.split 11 34 10 10 24 24 0 0 24 24 143 (Route.bc (Route.ab part558)) (Route.bc (Route.ab part558))))
private theorem part560 : Route 11 34 40 96 0 95 95 :=
  (Route.split 11 34 20 20 48 48 0 0 47 48 95 (Route.bc part538) (Route.bc part559))
private theorem part561 : Route 11 34 80 191 0 191 0 :=
  (Route.split 11 34 40 40 95 96 0 0 96 95 0 part556 part560)
private theorem part562 : Route 11 68 80 382 0 0 0 :=
  (Route.bc (Route.split 11 80 34 34 191 191 0 0 0 0 0 (Route.bc part561) (Route.bc part561)))
theorem route_11_68_80 : Route 11 68 80 382 0 0 0 := part562
private theorem part563 : Route 1 3 11 0 15 6 0 :=
  (Route.split 1 3 5 6 0 0 6 9 3 3 0 part118 part308)
private theorem part564 : Route 2 3 11 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 6 6 0 0 15 (Route.bc (Route.ab part563)) (Route.bc (Route.ab part563)))))
private theorem part565 : Route 2 3 6 0 9 4 1 :=
  (Route.split 2 3 3 3 0 0 3 6 3 1 1 (Route.bc part47) part151)
private theorem part566 : Route 2 3 11 1 14 8 0 :=
  (Route.split 2 3 5 6 1 0 5 9 4 4 0 part126 part565)
private theorem part567 : Route 3 4 11 1 20 14 0 :=
  (Route.bc (Route.split 3 11 2 2 0 1 12 8 0 0 14 (Route.bc (Route.ab part564)) (Route.bc (Route.ab part566))))
private theorem part568 : Route 3 4 11 0 24 15 0 :=
  (Route.bc (Route.split 3 11 2 2 0 0 12 12 0 0 15 (Route.bc (Route.ab part564)) (Route.bc (Route.ab part564))))
private theorem part569 : Route 3 8 11 1 44 14 0 :=
  (Route.bc (Route.split 3 11 4 4 1 0 20 24 0 0 14 (Route.bc part567) (Route.bc part568)))
private theorem part570 : Route 8 9 11 4 40 41 0 :=
  (Route.bc (Route.split 8 11 3 6 1 3 14 26 0 0 41 (Route.bc (Route.ab part569)) (Route.bc (Route.ab part441))))
private theorem part571 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part310)) part158)
private theorem part572 : Route 3 5 6 0 13 9 1 :=
  (Route.split 3 5 3 3 0 0 9 4 3 6 1 (Route.bc (Route.ab part184)) (Route.bc (Route.ab part571)))
private theorem part573 : Route 3 5 11 1 26 14 0 :=
  (Route.split 3 5 5 6 1 0 13 13 5 9 0 (Route.bc part180) part572)
private theorem part574 : Route 3 9 11 1 50 14 0 :=
  (Route.bc (Route.split 3 11 4 5 0 1 24 26 0 0 14 (Route.bc part568) (Route.bc part573)))
private theorem part575 : Route 9 9 11 4 40 47 0 :=
  (Route.bc (Route.split 9 11 3 6 1 3 14 26 0 0 47 (Route.bc (Route.ab part574)) (Route.bc (Route.ab part521))))
private theorem part576 : Route 9 11 17 8 88 0 36 :=
  (Route.split 9 11 8 9 4 4 41 47 0 0 36 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part575)))
private theorem part577 : Route 11 17 20 21 0 75 75 :=
  (Route.split 11 17 9 11 8 13 0 0 36 39 75 (Route.bc (Route.ab part576)) (Route.bc part348))
private theorem part578 : Route 11 20 34 45 0 146 51 :=
  (Route.split 11 20 17 17 21 24 0 0 75 71 51 (Route.bc part577) (Route.bc part554))
private theorem part579 : Route 11 34 40 93 0 98 98 :=
  (Route.split 11 34 20 20 45 48 0 0 51 47 98 (Route.bc part578) (Route.bc part538))
private theorem part580 : Route 9 11 11 8 44 0 42 :=
  (Route.ab (Route.bc (Route.split 11 11 4 5 5 3 0 0 16 26 44 (Route.bc (Route.ab part333)) (Route.bc (Route.ab part344)))))
private theorem part581 : Route 9 11 20 14 81 0 36 :=
  (Route.split 9 11 9 11 6 8 37 44 0 0 36 (Route.bc part465) part580)
private theorem part582 : Route 11 18 20 26 0 69 75 :=
  (Route.bc (Route.split 11 20 9 9 12 14 0 0 39 36 69 (Route.bc (Route.ab part523)) (Route.bc (Route.ab part581))))
private theorem part583 : Route 11 20 35 51 0 145 44 :=
  (Route.split 11 20 17 18 25 26 0 0 70 75 44 (Route.bc part290) (Route.bc part582))
private theorem part584 : Route 3 4 5 0 12 6 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 6 6 0 0 6 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part127))))
private theorem part585 : Route 3 5 9 1 25 0 5 :=
  (Route.split 3 5 4 5 0 1 12 13 0 0 5 (Route.bc part584) part180)
private theorem part586 : Route 5 7 9 2 2 24 11 :=
  (Route.bc (Route.split 5 9 3 4 1 1 0 2 5 6 24 (Route.bc (Route.ab part585)) (Route.bc (Route.ab part277))))
private theorem part587 : Route 5 9 11 3 4 17 23 :=
  (Route.split 5 9 4 7 1 2 2 2 6 11 23 (Route.bc (Route.ab part277)) (Route.bc part586))
private theorem part588 : Route 2 5 9 0 3 8 5 :=
  (Route.bc (Route.split 2 9 2 3 0 0 1 2 2 3 8 (Route.bc part282) (Route.bc part474)))
private theorem part589 : Route 2 9 11 1 6 10 7 :=
  (Route.split 2 9 5 6 0 1 3 3 5 5 7 (Route.bc part588) (Route.bc part482))
private theorem part590 : Route 2 4 9 0 16 1 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 8 8 2 2 1 (Route.bc (Route.ab part282)) (Route.bc (Route.ab part282))))
private theorem part591 : Route 4 5 9 1 2 15 9 :=
  (Route.bc (Route.split 4 9 2 3 0 1 1 1 4 5 15 (Route.bc (Route.ab part590)) (Route.bc (Route.ab part453))))
private theorem part592 : Route 4 9 11 3 4 19 13 :=
  (Route.split 4 9 5 6 1 2 2 2 9 10 13 (Route.bc part591) (Route.bc part454))
private theorem part593 : Route 6 9 11 4 3 29 20 :=
  (Route.ab (Route.bc (Route.split 9 11 2 4 1 3 10 19 7 13 3 (Route.bc (Route.ab part589)) (Route.bc (Route.ab part592)))))
private theorem part594 : Route 9 11 11 7 46 0 43 :=
  (Route.bc (Route.split 9 11 5 6 3 4 17 29 23 20 0 (Route.bc (Route.ab part587)) (Route.bc (Route.ab part593))))
private theorem part595 : Route 9 11 20 13 83 0 37 :=
  (Route.split 9 11 9 11 6 7 37 46 0 0 37 (Route.bc part465) part594)
private theorem part596 : Route 11 18 20 26 0 70 74 :=
  (Route.bc (Route.split 11 20 9 9 13 13 0 0 37 37 70 (Route.bc (Route.ab part595)) (Route.bc (Route.ab part595))))
private theorem part597 : Route 11 20 35 47 0 149 49 :=
  (Route.split 11 20 17 18 21 26 0 0 75 74 49 (Route.bc part577) (Route.bc part596))
private theorem part598 : Route 11 35 40 98 0 93 98 :=
  (Route.split 11 35 20 20 51 47 0 0 44 49 98 (Route.bc part583) (Route.bc part597))
private theorem part599 : Route 11 40 69 191 0 196 0 :=
  (Route.split 11 40 34 35 93 98 0 0 98 98 0 (Route.bc part579) (Route.bc part598))
private theorem part600 : Route 1 3 3 1 3 0 1 :=
  (Route.split 1 3 1 2 0 1 1 2 0 0 1 (Route.bc part10) (Route.bc part353))
private theorem part601 : Route 1 3 5 1 5 0 1 :=
  (Route.split 1 3 2 3 0 1 2 3 0 0 1 (Route.bc part44) part600)
private theorem part602 : Route 1 5 5 1 9 0 2 :=
  (Route.bc (Route.split 1 5 2 3 0 1 4 5 1 1 0 (Route.bc part472) (Route.bc part601)))
private theorem part603 : Route 2 5 5 1 9 0 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 1 0 0 0 2 3 9 (Route.bc (Route.ab part602)) (Route.bc (Route.ab part119)))))
private theorem part604 : Route 4 5 5 1 9 0 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 0 0 0 5 6 9 (Route.bc (Route.ab part603)) (Route.bc (Route.ab part122)))))
private theorem part605 : Route 5 5 8 1 1 22 9 :=
  (Route.split 5 5 4 4 0 1 1 0 11 11 9 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part604)))
private theorem part606 : Route 2 3 5 0 2 4 3 :=
  (Route.bc (Route.split 2 5 1 2 0 0 1 1 1 2 4 (Route.bc (Route.ab part472)) (Route.bc part27)))
private theorem part607 : Route 2 3 9 1 2 7 2 :=
  (Route.split 2 3 4 5 1 0 0 2 3 4 2 part163 part606)
private theorem part608 : Route 2 5 9 1 3 7 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 1 2 2 2 7 (Route.bc part282) (Route.bc part607)))
private theorem part609 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part44)) (Route.bc part17))
private theorem part610 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part12)) part609)
private theorem part611 : Route 2 3 9 1 15 1 1 :=
  (Route.split 2 3 4 5 0 1 8 7 0 1 1 part113 part610)
private theorem part612 : Route 3 3 9 0 2 16 3 :=
  (Route.split 3 3 4 5 0 0 1 1 7 9 3 part367 part184)
private theorem part613 : Route 3 5 9 1 3 15 4 :=
  (Route.bc (Route.split 3 9 2 3 1 0 1 2 1 3 15 (Route.bc (Route.ab part611)) (Route.bc part612)))
private theorem part614 : Route 5 5 9 2 2 22 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 3 1 1 7 15 4 4 2 (Route.bc (Route.ab part608)) (Route.bc (Route.ab part613)))))
private theorem part615 : Route 5 5 17 3 3 44 7 :=
  (Route.split 5 5 8 9 1 2 1 2 22 22 7 part605 part614)
private theorem part616 : Route 2 5 8 0 24 0 4 :=
  (Route.split 2 5 4 4 0 0 12 12 0 0 4 (Route.bc part23) (Route.bc part23))
private theorem part617 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 1 4 0 0 2 5 0 2 2 (Route.bc (Route.ab part44)) part230)
private theorem part618 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part113 part617)
private theorem part619 : Route 2 5 9 1 22 1 3 :=
  (Route.bc (Route.split 2 9 2 3 1 0 7 15 1 2 1 (Route.bc (Route.ab part281)) (Route.bc part618)))
private theorem part620 : Route 2 5 17 1 46 1 3 :=
  (Route.split 2 5 8 9 0 1 24 22 0 1 3 part616 part619)
private theorem part621 : Route 2 3 8 1 0 7 2 :=
  (Route.split 2 3 4 4 1 0 0 0 3 4 2 part163 part401)
private theorem part622 : Route 2 3 17 1 2 15 2 :=
  (Route.split 2 3 8 9 1 0 0 2 7 8 2 part621 part474)
private theorem part623 : Route 3 3 4 0 0 8 3 :=
  (Route.split 3 3 2 2 0 0 0 0 4 4 3 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part99)))
private theorem part624 : Route 3 3 8 0 1 15 3 :=
  (Route.split 3 3 4 4 0 0 1 0 7 8 3 part367 part623)
private theorem part625 : Route 3 3 17 0 3 31 3 :=
  (Route.split 3 3 8 9 0 0 1 2 15 16 3 part624 part612)
private theorem part626 : Route 3 5 17 1 46 2 5 :=
  (Route.bc (Route.split 3 17 2 3 1 0 15 31 2 3 2 (Route.bc (Route.ab part622)) (Route.bc (Route.ab part625))))
private theorem part627 : Route 5 5 17 2 3 45 8 :=
  (Route.bc (Route.split 5 17 2 3 1 1 1 2 3 5 45 (Route.bc (Route.ab part620)) (Route.bc (Route.ab part626))))
private theorem part628 : Route 5 10 17 5 6 42 15 :=
  (Route.bc (Route.split 5 17 5 5 3 2 3 3 7 8 42 (Route.bc part615) (Route.bc part627)))
private theorem part629 : Route 3 4 6 0 12 9 0 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 0 0 9 (Route.bc (Route.ab part309)) (Route.bc (Route.ab part309))))
private theorem part630 : Route 4 6 7 1 19 0 11 :=
  (Route.split 4 6 3 4 0 1 9 10 0 0 11 (Route.bc (Route.ab part629)) (Route.bc part76))
private theorem part631 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 5 3 3 5 1 (Route.bc (Route.ab (Route.bc part48))) (Route.bc (Route.ab part48)))
private theorem part632 : Route 3 6 7 1 19 1 7 :=
  (Route.split 3 6 3 4 0 1 8 11 1 0 7 (Route.bc part631) (Route.bc part167))
private theorem part633 : Route 6 6 7 2 2 18 14 :=
  (Route.bc (Route.split 6 7 3 3 1 1 1 1 7 7 18 (Route.bc (Route.ab part632)) (Route.bc (Route.ab part632))))
private theorem part634 : Route 6 7 10 3 2 25 17 :=
  (Route.split 6 7 4 6 1 2 0 2 11 14 17 (Route.bc (Route.ab part630)) (Route.bc part633))
private theorem part635 : Route 3 3 5 0 0 5 6 :=
  (Route.split 3 3 2 3 0 0 0 0 2 3 6 (Route.bc (Route.ab part310)) part311)
private theorem part636 : Route 3 5 5 0 0 5 10 :=
  (Route.bc (Route.split 3 5 2 3 0 0 0 0 4 6 5 (Route.bc (Route.ab part188)) (Route.bc part635)))
private theorem part637 : Route 5 5 6 0 15 15 0 :=
  (Route.split 5 5 3 3 0 0 5 10 10 5 0 (Route.bc (Route.ab part636)) (Route.bc (Route.ab (Route.bc part636))))
private theorem part638 : Route 5 6 10 1 27 1 14 :=
  (Route.split 5 6 5 5 1 0 12 15 1 0 14 (Route.bc part392) (Route.bc part637))
private theorem part639 : Route 6 10 10 3 3 25 26 :=
  (Route.bc (Route.split 6 10 5 5 2 1 2 1 12 14 25 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part638))))
private theorem part640 : Route 6 10 17 6 5 43 22 :=
  (Route.split 6 10 7 10 3 3 2 3 17 26 22 (Route.bc part634) (Route.bc part639))
private theorem part641 : Route 10 11 17 11 85 0 37 :=
  (Route.bc (Route.split 10 17 5 6 5 6 42 43 15 22 0 (Route.bc (Route.ab part628)) (Route.bc (Route.ab part640))))
private theorem part642 : Route 11 17 21 24 0 76 72 :=
  (Route.split 11 17 10 11 11 13 0 0 37 39 72 (Route.bc (Route.ab part641)) (Route.bc part348))
private theorem part643 : Route 11 17 21 26 0 74 69 :=
  (Route.split 11 17 9 12 11 15 0 0 32 42 69 (Route.bc (Route.ab part466)) (Route.bc part289))
private theorem part644 : Route 11 21 34 50 0 141 50 :=
  (Route.split 11 21 17 17 24 26 0 0 72 69 50 (Route.bc part642) (Route.bc part643))
private theorem part645 : Route 11 34 41 97 0 99 94 :=
  (Route.split 11 34 20 21 47 50 0 0 49 50 94 (Route.bc part555) (Route.bc part644))
private theorem part646 : Route 2 4 5 0 0 5 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 0 0 2 2 5 (Route.bc part222) (Route.bc part222)))
private theorem part647 : Route 4 4 5 0 0 10 8 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 0 5 5 4 4 0 (Route.bc (Route.ab part646)) (Route.bc (Route.ab part646)))))
private theorem part648 : Route 4 4 9 0 1 17 8 :=
  (Route.split 4 4 4 5 0 0 1 0 7 10 8 part75 part647)
private theorem part649 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part3 part153)
private theorem part650 : Route 2 2 9 1 0 8 1 :=
  (Route.split 2 2 4 5 0 1 0 0 4 4 1 part55 part649)
private theorem part651 : Route 2 4 9 1 16 0 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 8 8 2 1 0 (Route.bc (Route.ab part282)) (Route.bc (Route.ab part650))))
private theorem part652 : Route 1 1 4 0 0 4 0 :=
  (Route.split 1 1 2 2 0 0 0 0 2 2 0 part33 part33)
private theorem part653 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part33 part10)
private theorem part654 : Route 1 1 9 0 1 8 0 :=
  (Route.split 1 1 4 5 0 0 0 1 4 4 0 part652 part653)
private theorem part655 : Route 1 2 9 0 2 8 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 1 1 0 0 8 (Route.bc part654) (Route.bc part654)))
private theorem part656 : Route 1 3 9 0 3 8 0 :=
  (Route.bc (Route.split 1 9 1 2 0 0 1 2 0 0 8 (Route.bc part654) (Route.bc part655)))
private theorem part657 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part48 part48)
private theorem part658 : Route 3 3 9 0 3 9 5 :=
  (Route.split 3 3 3 6 0 0 1 2 3 6 5 part48 part657)
private theorem part659 : Route 3 4 9 0 17 3 5 :=
  (Route.bc (Route.split 3 9 1 3 0 0 8 9 0 5 3 (Route.bc (Route.ab part656)) (Route.bc (Route.ab part658))))
private theorem part660 : Route 4 5 9 1 3 16 8 :=
  (Route.bc (Route.split 4 9 2 3 1 0 0 3 3 5 16 (Route.bc (Route.ab part651)) (Route.bc (Route.ab part659))))
private theorem part661 : Route 4 9 9 1 4 16 16 :=
  (Route.split 4 9 4 5 0 1 1 3 8 8 16 (Route.bc part648) (Route.bc part660))
private theorem part662 : Route 3 4 9 1 1 16 3 :=
  (Route.split 3 4 4 5 0 1 0 1 8 8 3 (Route.bc part114) part198)
private theorem part663 : Route 3 9 9 3 2 6 14 :=
  (Route.split 3 9 4 5 1 2 1 1 3 3 14 (Route.bc part662) (Route.bc part192))
private theorem part664 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part282) (Route.bc part282)))
private theorem part665 : Route 4 4 9 0 2 16 8 :=
  (Route.ab (Route.bc (Route.split 4 9 2 2 0 0 8 8 4 4 2 (Route.bc (Route.ab part664)) (Route.bc (Route.ab part664)))))
private theorem part666 : Route 4 9 9 1 4 15 17 :=
  (Route.bc (Route.split 4 9 4 5 0 1 2 2 8 9 15 (Route.bc part665) (Route.bc part591)))
private theorem part667 : Route 7 9 9 4 1 23 29 :=
  (Route.ab (Route.bc (Route.split 9 9 3 4 3 1 6 17 14 15 1 (Route.bc (Route.ab part663)) (Route.bc (Route.ab (Route.bc part666))))))
private theorem part668 : Route 9 9 11 5 39 45 0 :=
  (Route.split 9 9 4 7 1 4 16 23 16 29 0 (Route.bc (Route.ab part661)) (Route.bc (Route.ab part667)))
private theorem part669 : Route 9 11 17 9 86 0 35 :=
  (Route.split 9 11 8 9 4 5 41 45 0 0 35 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part668)))
private theorem part670 : Route 11 17 21 24 0 77 71 :=
  (Route.split 11 17 9 12 9 15 0 0 35 42 71 (Route.bc (Route.ab part669)) (Route.bc part289))
private theorem part671 : Route 11 17 41 49 0 147 46 :=
  (Route.split 11 17 20 21 25 24 0 0 70 77 46 part290 part670)
private theorem part672 : Route 9 11 18 11 90 0 32 :=
  (Route.split 9 11 9 9 5 6 46 44 0 0 32 (Route.bc (Route.ab part522)) (Route.bc (Route.ab part465)))
private theorem part673 : Route 11 18 18 22 0 64 79 :=
  (Route.split 11 18 9 9 11 11 0 0 32 32 79 (Route.bc (Route.ab part672)) (Route.bc (Route.ab part672)))
private theorem part674 : Route 4 5 7 2 14 0 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 0 0 4 4 14 (Route.bc (Route.ab part322)) (Route.bc (Route.ab part322)))))
private theorem part675 : Route 5 7 8 3 2 16 13 :=
  (Route.split 5 7 4 4 1 2 2 0 8 8 13 (Route.bc (Route.ab part326)) (Route.bc (Route.ab part674)))
private theorem part676 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part83) part47)
private theorem part677 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part83) part37)
private theorem part678 : Route 2 3 10 0 3 8 3 :=
  (Route.split 2 3 5 5 0 0 3 0 3 5 3 part676 part677)
private theorem part679 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part47)) (Route.bc part48))
private theorem part680 : Route 3 3 10 0 3 17 3 :=
  (Route.split 3 3 5 5 0 0 2 1 8 9 3 part679 part184)
private theorem part681 : Route 3 5 10 0 25 3 6 :=
  (Route.bc (Route.split 3 10 2 3 0 0 8 17 3 3 3 (Route.bc (Route.ab part678)) (Route.bc (Route.ab part680))))
private theorem part682 : Route 2 5 10 0 25 0 5 :=
  (Route.split 2 5 4 6 0 0 10 15 0 0 5 (Route.bc part6) part32)
private theorem part683 : Route 4 5 10 0 25 0 10 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 0 0 0 0 5 5 25 (Route.bc (Route.ab part682)) (Route.bc (Route.ab part682)))))
private theorem part684 : Route 5 7 10 0 3 25 16 :=
  (Route.bc (Route.split 5 10 3 4 0 0 3 0 6 10 25 (Route.bc (Route.ab part681)) (Route.bc (Route.ab part683))))
private theorem part685 : Route 5 7 18 3 5 41 13 :=
  (Route.split 5 7 8 10 3 0 2 3 16 25 13 part675 part684)
private theorem part686 : Route 4 5 5 2 9 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 0 0 4 4 9 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31)))))
private theorem part687 : Route 5 5 10 2 2 23 9 :=
  (Route.split 5 5 4 6 2 0 0 2 8 15 9 (Route.bc (Route.ab part686)) part51)
private theorem part688 : Route 5 7 10 2 2 23 14 :=
  (Route.bc (Route.split 5 10 2 5 0 2 0 2 5 9 23 (Route.bc (Route.ab part682)) (Route.bc part687)))
private theorem part689 : Route 5 7 18 5 4 39 11 :=
  (Route.split 5 7 8 10 3 2 2 2 16 23 11 part675 part688)
private theorem part690 : Route 5 14 18 8 9 36 24 :=
  (Route.bc (Route.split 5 18 7 7 3 5 5 4 13 11 36 (Route.bc part685) (Route.bc part689)))
private theorem part691 : Route 4 6 14 2 33 1 11 :=
  (Route.split 4 6 4 10 1 1 9 24 0 1 11 (Route.bc part63) part103)
private theorem part692 : Route 6 8 14 4 2 31 22 :=
  (Route.bc (Route.split 6 14 4 4 2 2 1 1 11 11 31 (Route.bc (Route.ab part691)) (Route.bc (Route.ab part691))))
private theorem part693 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 2 1 4 5 3 (Route.bc part140) (Route.bc part48))
private theorem part694 : Route 3 6 7 0 5 8 9 :=
  (Route.split 3 6 3 4 0 0 3 2 3 5 9 (Route.bc part693) (Route.bc part232))
private theorem part695 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part47 part86)
private theorem part696 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part695)) (Route.bc (Route.ab part695))))
private theorem part697 : Route 3 6 7 0 3 9 9 :=
  (Route.bc (Route.split 3 7 2 4 0 0 1 2 3 6 9 (Route.bc (Route.ab part695)) (Route.bc part696)))
private theorem part698 : Route 3 6 14 0 8 17 9 :=
  (Route.split 3 6 7 7 0 0 5 3 8 9 9 part694 part697)
private theorem part699 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part29)))
private theorem part700 : Route 3 4 7 3 1 6 3 :=
  (Route.split 3 4 3 4 2 1 0 1 2 4 3 (Route.bc part699) part87)
private theorem part701 : Route 3 6 7 3 2 6 6 :=
  (Route.bc (Route.split 3 7 2 4 0 3 1 1 3 3 6 (Route.bc (Route.ab part695)) (Route.bc part700)))
private theorem part702 : Route 3 6 14 3 5 15 6 :=
  (Route.split 3 6 7 7 3 0 2 3 6 9 6 part701 part697)
private theorem part703 : Route 6 6 14 3 5 32 15 :=
  (Route.ab (Route.bc (Route.split 6 14 3 3 0 3 17 15 9 6 5 (Route.bc (Route.ab part698)) (Route.bc (Route.ab part702)))))
private theorem part704 : Route 6 10 14 5 6 30 26 :=
  (Route.bc (Route.split 6 14 4 6 2 3 1 5 11 15 30 (Route.bc (Route.ab part691)) (Route.bc part703)))
private theorem part705 : Route 6 14 18 9 8 48 26 :=
  (Route.split 6 14 8 10 4 5 2 6 22 26 26 (Route.bc part692) (Route.bc part704))
private theorem part706 : Route 11 14 18 17 0 84 50 :=
  (Route.ab (Route.bc (Route.split 14 18 5 6 8 9 36 48 24 26 0 (Route.bc (Route.ab part690)) (Route.bc (Route.ab part705)))))
private theorem part707 : Route 11 18 23 28 0 82 73 :=
  (Route.split 11 18 9 14 11 17 0 0 32 50 73 (Route.bc (Route.ab part672)) (Route.bc part706))
private theorem part708 : Route 11 18 41 50 0 146 51 :=
  (Route.split 11 18 18 23 22 28 0 0 64 82 51 part673 part707)
private theorem part709 : Route 11 35 41 99 0 97 97 :=
  (Route.bc (Route.split 11 41 17 18 49 50 0 0 46 51 97 (Route.bc part671) (Route.bc part708)))
private theorem part710 : Route 11 41 69 196 0 191 0 :=
  (Route.split 11 41 34 35 97 99 0 0 94 97 0 (Route.bc part645) (Route.bc part709))
private theorem part711 : Route 11 69 81 387 0 0 0 :=
  (Route.split 11 69 40 41 191 196 0 0 0 0 0 (Route.bc part599) (Route.bc part710))
theorem route_11_69_81 : Route 11 69 81 387 0 0 0 := part711
private theorem part712 : Route 11 17 41 47 0 149 49 :=
  (Route.split 11 17 20 21 23 24 0 0 73 76 49 part553 part642)
private theorem part713 : Route 11 35 41 97 0 99 100 :=
  (Route.bc (Route.split 11 41 17 18 47 50 0 0 49 51 99 (Route.bc part712) (Route.bc part708)))
private theorem part714 : Route 11 41 70 196 0 197 0 :=
  (Route.split 11 41 35 35 99 97 0 0 97 100 0 (Route.bc part709) (Route.bc part713))
private theorem part715 : Route 2 5 5 0 3 4 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 1 2 2 3 4 (Route.bc part27) (Route.bc part606)))
private theorem part716 : Route 5 5 5 2 1 8 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 0 2 5 3 4 7 1 (Route.bc (Route.ab (Route.bc part715))) (Route.bc (Route.ab part191)))))
private theorem part717 : Route 5 5 10 2 2 25 8 :=
  (Route.split 5 5 5 5 0 2 1 1 14 11 8 (Route.bc part178) (Route.bc part716))
private theorem part718 : Route 5 10 11 4 51 20 0 :=
  (Route.split 5 10 5 6 2 2 25 26 8 12 0 (Route.bc (Route.ab part717)) (Route.bc part201))
private theorem part719 : Route 5 11 18 6 95 0 18 :=
  (Route.split 5 11 8 10 2 4 44 51 0 0 18 (Route.bc part171) (Route.bc part718))
private theorem part720 : Route 5 11 35 12 184 0 12 :=
  (Route.split 5 11 17 18 6 6 89 95 0 0 12 part416 part719)
private theorem part721 : Route 10 11 35 24 172 0 24 :=
  (Route.ab (Route.bc (Route.split 11 35 5 5 12 12 0 0 12 12 172 (Route.bc (Route.ab part720)) (Route.bc (Route.ab part720)))))
private theorem part722 : Route 11 20 35 48 0 148 48 :=
  (Route.bc (Route.split 11 35 10 10 24 24 0 0 24 24 148 (Route.bc (Route.ab part721)) (Route.bc (Route.ab part721))))
private theorem part723 : Route 1 2 2 1 0 0 1 :=
  (Route.split 1 2 1 1 0 1 0 0 0 0 1 (Route.bc part33) (Route.bc part239))
private theorem part724 : Route 2 2 3 1 1 3 0 :=
  (Route.split 2 2 1 2 1 0 0 1 1 2 0 (Route.bc (Route.ab part723)) (Route.bc part8))
private theorem part725 : Route 2 3 3 1 2 0 3 :=
  (Route.split 2 3 1 2 0 1 1 1 0 0 3 (Route.bc (Route.ab part11)) (Route.bc part724))
private theorem part726 : Route 2 3 5 1 4 0 3 :=
  (Route.split 2 3 2 3 0 1 2 2 0 0 3 (Route.bc part12) part725)
private theorem part727 : Route 2 5 5 1 8 0 5 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 4 2 3 0 (Route.bc (Route.ab part27)) (Route.bc part726)))
private theorem part728 : Route 5 5 5 2 1 7 12 :=
  (Route.bc (Route.split 5 5 2 3 1 1 0 1 5 7 7 (Route.bc (Route.ab part727)) (Route.bc (Route.ab part156))))
private theorem part729 : Route 5 5 10 2 2 17 12 :=
  (Route.split 5 5 5 5 0 2 1 1 10 7 12 part178 part728)
private theorem part730 : Route 5 10 11 4 43 24 0 :=
  (Route.split 5 10 5 6 2 2 17 26 12 12 0 (Route.bc (Route.ab part729)) (Route.bc part201))
private theorem part731 : Route 10 10 11 8 39 48 0 :=
  (Route.ab (Route.bc (Route.split 10 11 5 5 4 4 24 24 0 0 39 (Route.bc (Route.ab part730)) (Route.bc (Route.ab part730)))))
private theorem part732 : Route 10 11 18 14 87 0 33 :=
  (Route.split 10 11 8 10 6 8 39 48 0 0 33 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part731)))
private theorem part733 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab part447)) (Route.bc (Route.ab part447)))
private theorem part734 : Route 4 4 6 0 0 12 8 :=
  (Route.split 4 4 3 3 0 0 0 0 6 6 8 (Route.bc (Route.ab part733)) (Route.bc (Route.ab part733)))
private theorem part735 : Route 2 4 6 0 12 0 4 :=
  (Route.split 2 4 3 3 0 0 6 6 0 0 4 (Route.bc part447) (Route.bc part447))
private theorem part736 : Route 3 4 6 1 11 1 4 :=
  (Route.split 3 4 2 4 1 0 3 8 0 1 4 (Route.bc (Route.ab part514)) part166)
private theorem part737 : Route 4 5 6 1 1 11 8 :=
  (Route.bc (Route.split 4 6 2 3 0 1 0 1 4 4 11 (Route.bc (Route.ab part735)) (Route.bc (Route.ab part736))))
private theorem part738 : Route 4 6 9 1 1 16 11 :=
  (Route.split 4 6 4 5 0 1 0 1 8 8 11 (Route.bc part734) (Route.bc part737))
private theorem part739 : Route 4 9 11 2 4 19 15 :=
  (Route.split 4 9 5 6 1 1 3 1 8 11 15 (Route.bc part660) (Route.bc part738))
private theorem part740 : Route 2 4 5 1 0 4 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 0 0 1 2 4 (Route.bc part649) (Route.bc part222)))
private theorem part741 : Route 4 5 7 1 14 14 0 :=
  (Route.split 4 5 2 5 1 0 4 10 3 11 0 (Route.bc (Route.ab part740)) (Route.bc part123))
private theorem part742 : Route 2 6 7 0 18 7 1 :=
  (Route.split 2 6 3 4 0 0 8 10 3 4 1 (Route.bc part338) (Route.bc part96))
private theorem part743 : Route 2 3 7 0 9 8 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 4 4 0 0 9 (Route.bc (Route.ab part459)) (Route.bc (Route.ab part459)))))
private theorem part744 : Route 2 6 7 0 18 8 0 :=
  (Route.bc (Route.split 2 7 3 3 0 0 9 9 0 0 8 (Route.bc part743) (Route.bc part743)))
private theorem part745 : Route 4 6 7 0 18 15 1 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 0 0 7 8 1 0 18 (Route.bc (Route.ab part742)) (Route.bc (Route.ab part744)))))
private theorem part746 : Route 4 7 11 1 32 1 14 :=
  (Route.split 4 7 5 6 1 0 14 18 0 1 14 (Route.bc part741) (Route.bc part745))
private theorem part747 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 2 5 0 1 4 10 2 4 0 (Route.bc (Route.ab part27)) (Route.bc part31))
private theorem part748 : Route 1 5 7 0 15 4 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 6 9 0 0 4 (Route.bc part458) (Route.bc part459)))
private theorem part749 : Route 3 5 7 1 14 10 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 4 6 0 0 14 (Route.bc (Route.ab part748)) (Route.bc (Route.ab part747)))))
private theorem part750 : Route 5 5 7 2 13 16 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 1 1 6 10 0 0 13 (Route.bc (Route.ab part747)) (Route.bc (Route.ab part749)))))
private theorem part751 : Route 5 6 7 1 17 17 1 :=
  (Route.split 5 6 3 4 0 1 6 11 9 8 1 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part737)))
private theorem part752 : Route 5 7 11 3 30 1 15 :=
  (Route.split 5 7 5 6 2 1 13 17 0 1 15 (Route.bc part750) (Route.bc part751))
private theorem part753 : Route 7 9 11 4 2 29 29 :=
  (Route.bc (Route.split 7 11 4 5 1 3 1 1 14 15 29 (Route.bc (Route.ab part746)) (Route.bc (Route.ab part752))))
private theorem part754 : Route 9 11 11 6 48 0 44 :=
  (Route.bc (Route.split 9 11 4 7 2 4 19 29 15 29 0 (Route.bc (Route.ab part739)) (Route.bc (Route.ab part753))))
private theorem part755 : Route 1 1 5 0 3 3 0 :=
  (Route.split 1 1 2 3 0 0 1 2 1 2 0 part1 part64)
private theorem part756 : Route 1 2 5 0 5 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 2 0 0 3 (Route.bc part755) (Route.bc part20)))
private theorem part757 : Route 2 2 5 0 5 6 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 0 3 3 0 0 5 (Route.bc (Route.ab part756)) (Route.bc (Route.ab part756)))))
private theorem part758 : Route 2 4 5 0 11 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 6 0 0 5 (Route.bc part5) (Route.bc (Route.ab part757))))
private theorem part759 : Route 2 4 5 0 8 6 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 0 0 6 (Route.bc part22) (Route.bc part22)))
private theorem part760 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part361) (Route.bc part4))
private theorem part761 : Route 2 4 5 0 8 5 1 :=
  (Route.split 2 4 2 3 0 0 3 5 2 3 1 (Route.bc (Route.ab part60)) (Route.bc part760))
private theorem part762 : Route 4 4 5 0 8 11 1 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 0 6 5 0 1 8 (Route.bc (Route.ab part759)) (Route.bc (Route.ab part761)))))
private theorem part763 : Route 4 5 6 0 13 1 11 :=
  (Route.split 4 5 2 4 0 0 5 8 0 1 11 (Route.bc (Route.ab part758)) (Route.bc part762))
private theorem part764 : Route 4 6 6 1 16 0 11 :=
  (Route.split 4 6 3 3 1 0 7 9 0 0 11 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part629)))
private theorem part765 : Route 4 6 11 1 29 22 0 :=
  (Route.split 4 6 5 6 0 1 13 16 11 11 0 (Route.bc part763) (Route.bc part764))
private theorem part766 : Route 3 3 5 0 1 8 4 :=
  (Route.split 3 3 1 4 0 0 0 1 2 6 4 (Route.bc (Route.ab part435)) part217)
private theorem part767 : Route 3 5 6 0 14 9 1 :=
  (Route.split 3 5 3 3 0 0 6 8 5 4 1 (Route.bc (Route.ab part388)) (Route.bc (Route.ab part766)))
private theorem part768 : Route 3 5 11 1 27 14 0 :=
  (Route.split 3 5 5 6 1 0 13 14 5 9 0 (Route.bc part180) part767)
private theorem part769 : Route 5 6 11 2 28 26 0 :=
  (Route.bc (Route.split 5 11 3 3 1 1 14 14 0 0 26 (Route.bc (Route.ab part768)) (Route.bc (Route.ab part768))))
private theorem part770 : Route 6 9 11 3 48 27 0 :=
  (Route.bc (Route.split 6 11 4 5 1 2 22 26 0 0 27 (Route.bc (Route.ab part765)) (Route.bc (Route.ab part769))))
private theorem part771 : Route 9 11 11 6 48 0 45 :=
  (Route.split 9 11 5 6 3 3 21 27 0 0 45 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part770)))
private theorem part772 : Route 11 11 18 12 0 89 42 :=
  (Route.split 11 11 9 9 6 6 0 0 44 45 42 (Route.bc (Route.ab part754)) (Route.bc (Route.ab part771)))
private theorem part773 : Route 11 18 21 26 0 75 75 :=
  (Route.split 11 18 10 11 14 12 0 0 33 42 75 (Route.bc (Route.ab part732)) (Route.bc part772))
private theorem part774 : Route 11 21 35 50 0 146 51 :=
  (Route.split 11 21 17 18 24 26 0 0 71 75 51 (Route.bc part670) (Route.bc part773))
private theorem part775 : Route 11 35 41 98 0 99 98 :=
  (Route.split 11 35 20 21 48 50 0 0 48 51 98 (Route.bc part722) (Route.bc part774))
private theorem part776 : Route 5 11 35 12 185 0 12 :=
  (Route.split 5 11 17 18 6 6 90 95 0 0 12 part395 part719)
private theorem part777 : Route 10 11 35 24 173 0 24 :=
  (Route.ab (Route.bc (Route.split 11 35 5 5 12 12 0 0 12 12 173 (Route.bc (Route.ab part776)) (Route.bc (Route.ab part776)))))
private theorem part778 : Route 11 20 35 48 0 149 48 :=
  (Route.bc (Route.split 11 35 10 10 24 24 0 0 24 24 149 (Route.bc (Route.ab part777)) (Route.bc (Route.ab part777))))
private theorem part779 : Route 10 11 17 12 84 0 36 :=
  (Route.ab (Route.bc (Route.split 11 17 5 5 6 6 0 0 18 18 84 (Route.bc (Route.ab part395)) (Route.bc (Route.ab part395)))))
private theorem part780 : Route 11 17 21 25 0 76 71 :=
  (Route.split 11 17 10 11 12 13 0 0 36 40 71 (Route.bc (Route.ab part779)) (Route.bc part552))
private theorem part781 : Route 11 21 35 51 0 146 50 :=
  (Route.split 11 21 17 18 25 26 0 0 71 75 50 (Route.bc part780) (Route.bc part773))
private theorem part782 : Route 11 35 41 99 0 98 98 :=
  (Route.split 11 35 20 21 48 51 0 0 48 50 98 (Route.bc part778) (Route.bc part781))
private theorem part783 : Route 11 41 70 197 0 196 0 :=
  (Route.split 11 41 35 35 98 99 0 0 98 98 0 (Route.bc part775) (Route.bc part782))
private theorem part784 : Route 11 70 82 393 0 0 0 :=
  (Route.split 11 70 41 41 196 197 0 0 0 0 0 (Route.bc part714) (Route.bc part783))
theorem route_11_70_82 : Route 11 70 82 393 0 0 0 := part784
private theorem part785 : Route 5 5 7 0 1 20 10 :=
  (Route.split 5 5 3 4 0 0 0 1 9 11 10 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part123)))
private theorem part786 : Route 3 5 5 0 15 1 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 2 3 15 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part270)))))
private theorem part787 : Route 3 5 7 0 20 2 5 :=
  (Route.split 3 5 2 5 0 0 5 15 1 1 5 (Route.bc (Route.ab part175)) part786)
private theorem part788 : Route 3 5 7 1 19 0 5 :=
  (Route.split 3 5 3 4 0 1 9 10 0 0 5 (Route.bc (Route.ab part317)) (Route.bc part128))
private theorem part789 : Route 5 6 7 1 2 19 10 :=
  (Route.bc (Route.split 5 7 3 3 0 1 2 0 5 5 19 (Route.bc (Route.ab part787)) (Route.bc (Route.ab part788))))
private theorem part790 : Route 5 7 11 1 3 20 19 :=
  (Route.split 5 7 5 6 0 1 1 2 10 10 19 (Route.bc part785) (Route.bc part789))
private theorem part791 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 1 0 5 8 3 (Route.bc part48) part623)
private theorem part792 : Route 3 7 7 1 2 6 12 :=
  (Route.split 3 7 3 4 0 1 1 1 3 3 12 (Route.bc part791) (Route.bc part115))
private theorem part793 : Route 6 7 7 2 1 18 18 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 1 1 6 12 12 6 1 (Route.bc (Route.ab part792)) (Route.bc (Route.ab (Route.bc part792))))))
private theorem part794 : Route 6 7 11 3 1 29 17 :=
  (Route.split 6 7 4 7 1 2 0 1 11 18 17 (Route.bc (Route.ab part630)) part793)
private theorem part795 : Route 7 11 11 4 49 0 36 :=
  (Route.bc (Route.split 7 11 5 6 1 3 20 29 19 17 0 (Route.bc (Route.ab part790)) (Route.bc (Route.ab part794))))
private theorem part796 : Route 11 11 16 11 0 79 42 :=
  (Route.split 11 11 7 9 4 7 0 0 36 43 42 (Route.bc (Route.ab part795)) (Route.bc (Route.ab part594)))
private theorem part797 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 5 5 1 0 0 1 4 4 1 part649 part27)
private theorem part798 : Route 2 2 19 1 2 16 1 :=
  (Route.split 2 2 9 10 0 1 1 1 8 8 1 part282 part797)
private theorem part799 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part83) part154)
private theorem part800 : Route 2 3 9 1 0 8 2 :=
  (Route.split 2 3 4 5 0 1 0 0 4 4 2 part401 part799)
private theorem part801 : Route 2 3 19 1 3 16 2 :=
  (Route.split 2 3 9 10 1 0 0 3 8 8 2 part800 part678)
private theorem part802 : Route 2 5 19 2 5 15 3 :=
  (Route.bc (Route.split 2 19 2 3 1 1 2 3 1 2 15 (Route.bc part798) (Route.bc part801)))
private theorem part803 : Route 2 3 9 0 3 7 3 :=
  (Route.split 2 3 4 5 0 0 0 3 4 3 3 part401 part676)
private theorem part804 : Route 2 3 10 0 0 10 3 :=
  (Route.split 2 3 5 5 0 0 0 0 5 5 3 part677 part677)
private theorem part805 : Route 2 3 19 0 3 17 3 :=
  (Route.split 2 3 9 10 0 0 3 0 7 10 3 part803 part804)
private theorem part806 : Route 2 6 19 1 6 16 5 :=
  (Route.bc (Route.split 2 19 3 3 1 0 3 3 2 3 16 (Route.bc part801) (Route.bc part805)))
private theorem part807 : Route 2 11 19 3 11 14 8 :=
  (Route.bc (Route.split 2 19 5 6 2 1 5 6 3 5 14 (Route.bc part802) (Route.bc part806)))
private theorem part808 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 part86 part30)
private theorem part809 : Route 3 4 9 2 0 11 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 0 0 2 2 11 (Route.bc (Route.ab part808)) (Route.bc (Route.ab part808))))
private theorem part810 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part29)) part141)
private theorem part811 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab part695)) (Route.bc part810)))
private theorem part812 : Route 3 7 9 2 5 11 7 :=
  (Route.split 3 7 4 5 0 2 2 3 6 5 7 (Route.bc part696) (Route.bc part811))
private theorem part813 : Route 3 9 11 4 5 11 9 :=
  (Route.split 3 9 4 7 2 2 0 5 4 7 9 (Route.bc part809) (Route.bc part812))
private theorem part814 : Route 2 3 11 0 15 1 3 :=
  (Route.split 2 3 5 6 0 0 6 9 1 0 3 part77 part98)
private theorem part815 : Route 3 4 11 0 2 15 6 :=
  (Route.bc (Route.split 3 11 2 2 0 0 1 1 3 3 15 (Route.bc (Route.ab part814)) (Route.bc (Route.ab part814))))
private theorem part816 : Route 3 6 11 0 3 15 9 :=
  (Route.bc (Route.split 3 11 2 4 0 0 1 2 3 6 15 (Route.bc (Route.ab part814)) (Route.bc part815)))
private theorem part817 : Route 3 10 11 0 5 15 15 :=
  (Route.bc (Route.split 3 11 4 6 0 0 2 3 6 9 15 (Route.bc part815) (Route.bc part816)))
private theorem part818 : Route 3 11 19 4 10 24 11 :=
  (Route.split 3 11 9 10 4 0 5 5 9 15 11 (Route.bc part813) (Route.bc part817))
private theorem part819 : Route 5 11 19 7 7 38 19 :=
  (Route.ab (Route.bc (Route.split 11 19 2 3 3 4 14 24 8 11 7 (Route.bc (Route.ab part807)) (Route.bc (Route.ab part818)))))
private theorem part820 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part37 part402)
private theorem part821 : Route 3 4 7 0 10 3 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 5 5 3 3 3 (Route.bc (Route.ab part820)) (Route.bc (Route.ab part820))))
private theorem part822 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part26)))
private theorem part823 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part15)
private theorem part824 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part33 part1)
private theorem part825 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part824)) (Route.bc (Route.ab part824))))
private theorem part826 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part823) (Route.bc part825))
private theorem part827 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58)))
private theorem part828 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part826)) (Route.bc (Route.ab part827)))))
private theorem part829 : Route 3 4 6 1 13 1 3 :=
  (Route.split 3 4 2 4 0 1 4 9 1 0 3 (Route.bc (Route.ab part822)) part828)
private theorem part830 : Route 4 4 6 0 1 14 6 :=
  (Route.split 4 4 2 4 0 0 0 1 5 9 6 (Route.bc (Route.ab part59)) (Route.bc part62))
private theorem part831 : Route 4 6 7 1 2 9 13 :=
  (Route.split 4 6 3 4 1 0 1 1 3 6 13 (Route.bc (Route.ab part829)) (Route.bc part830))
private theorem part832 : Route 4 7 9 1 5 19 9 :=
  (Route.split 4 7 3 6 0 1 3 2 6 13 9 (Route.bc (Route.ab part821)) (Route.bc part831))
private theorem part833 : Route 4 9 11 2 7 14 18 :=
  (Route.split 4 9 4 7 1 1 2 5 5 9 18 (Route.bc part491) (Route.bc part832))
private theorem part834 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part827)) (Route.bc (Route.ab part828)))
private theorem part835 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part58) part59)
private theorem part836 : Route 4 4 6 0 0 9 10 :=
  (Route.bc (Route.split 4 6 2 2 0 0 0 0 5 5 9 (Route.bc (Route.ab part835)) (Route.bc (Route.ab part835))))
private theorem part837 : Route 4 4 11 1 0 15 9 :=
  (Route.split 4 4 5 6 1 0 0 0 6 9 9 part834 part836)
private theorem part838 : Route 4 6 11 1 3 15 13 :=
  (Route.split 4 6 4 7 0 1 1 2 6 9 13 (Route.bc part830) part831)
private theorem part839 : Route 4 10 11 2 3 14 22 :=
  (Route.bc (Route.split 4 11 4 6 1 1 0 3 9 13 14 (Route.bc part837) (Route.bc part838)))
private theorem part840 : Route 4 11 19 4 10 40 12 :=
  (Route.split 4 11 9 10 2 2 7 3 18 22 12 (Route.bc part833) (Route.bc part839))
private theorem part841 : Route 6 11 19 7 7 54 20 :=
  (Route.ab (Route.bc (Route.split 11 19 2 4 3 4 14 40 8 12 7 (Route.bc (Route.ab part807)) (Route.bc (Route.ab part840)))))
private theorem part842 : Route 11 11 19 14 0 92 39 :=
  (Route.ab (Route.bc (Route.split 11 19 5 6 7 7 38 54 19 20 0 (Route.bc (Route.ab part819)) (Route.bc (Route.ab part841)))))
private theorem part843 : Route 11 11 35 25 0 171 28 :=
  (Route.split 11 11 16 19 11 14 0 0 79 92 28 part796 part842)
private theorem part844 : Route 11 22 35 50 0 146 56 :=
  (Route.bc (Route.split 11 35 11 11 25 25 0 0 28 28 146 (Route.bc part843) (Route.bc part843)))
private theorem part845 : Route 11 35 42 97 0 105 99 :=
  (Route.split 11 35 20 22 47 50 0 0 49 56 99 (Route.bc part597) (Route.bc part844))
private theorem part846 : Route 11 35 83 196 0 202 0 :=
  (Route.split 11 35 41 42 99 97 0 0 97 105 0 part709 part845)
private theorem part847 : Route 9 11 11 6 47 0 45 :=
  (Route.split 9 11 5 6 3 3 21 26 0 0 45 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part521)))
private theorem part848 : Route 11 11 18 13 0 88 40 :=
  (Route.split 11 11 9 9 6 7 0 0 45 43 40 (Route.bc (Route.ab part847)) (Route.bc (Route.ab part594)))
private theorem part849 : Route 11 18 22 25 0 82 76 :=
  (Route.split 11 18 11 11 13 12 0 0 40 42 76 (Route.bc part848) (Route.bc part772))
private theorem part850 : Route 11 18 42 51 0 151 50 :=
  (Route.split 11 18 20 22 26 25 0 0 69 82 50 part582 part849)
private theorem part851 : Route 11 18 83 101 0 297 0 :=
  (Route.split 11 18 41 42 50 51 0 0 146 151 0 part708 part850)
private theorem part852 : Route 11 36 83 202 0 196 0 :=
  (Route.bc (Route.split 11 83 18 18 101 101 0 0 0 0 196 (Route.bc part851) (Route.bc part851)))
private theorem part853 : Route 11 71 83 398 0 0 0 :=
  (Route.bc (Route.split 11 83 35 36 196 202 0 0 0 0 0 (Route.bc part846) (Route.bc part852)))
theorem route_11_71_83 : Route 11 71 83 398 0 0 0 := part853
private theorem part854 : Route 10 11 18 12 89 0 36 :=
  (Route.ab (Route.bc (Route.split 11 18 5 5 6 6 0 0 18 18 89 (Route.bc (Route.ab part719)) (Route.bc (Route.ab part719)))))
private theorem part855 : Route 11 18 21 25 0 76 76 :=
  (Route.split 11 18 10 11 12 13 0 0 36 40 76 (Route.bc (Route.ab part854)) (Route.bc part848))
private theorem part856 : Route 11 21 36 51 0 151 50 :=
  (Route.split 11 21 18 18 25 26 0 0 76 75 50 (Route.bc part855) (Route.bc part773))
private theorem part857 : Route 11 21 36 50 0 152 51 :=
  (Route.split 11 21 18 18 25 25 0 0 76 76 51 (Route.bc part855) (Route.bc part855))
private theorem part858 : Route 11 36 42 101 0 101 101 :=
  (Route.split 11 36 21 21 51 50 0 0 50 51 101 (Route.bc part856) (Route.bc part857))
private theorem part859 : Route 11 42 72 202 0 202 0 :=
  (Route.split 11 42 36 36 101 101 0 0 101 101 0 (Route.bc part858) (Route.bc part858))
private theorem part860 : Route 11 72 84 404 0 0 0 :=
  (Route.split 11 72 42 42 202 202 0 0 0 0 0 (Route.bc part859) (Route.bc part859))
theorem route_11_72_84 : Route 11 72 84 404 0 0 0 := part860
private theorem part861 : Route 5 11 11 4 57 0 20 :=
  (Route.split 5 11 4 7 1 3 22 35 0 0 20 (Route.bc (Route.ab part169)) (Route.bc part170))
private theorem part862 : Route 5 11 19 6 101 0 18 :=
  (Route.split 5 11 8 11 2 4 44 57 0 0 18 (Route.bc part171) part861)
private theorem part863 : Route 10 11 19 12 95 0 36 :=
  (Route.ab (Route.bc (Route.split 11 19 5 5 6 6 0 0 18 18 95 (Route.bc (Route.ab part862)) (Route.bc (Route.ab part862)))))
private theorem part864 : Route 6 10 11 4 52 25 0 :=
  (Route.bc (Route.split 6 11 5 5 2 2 26 26 0 0 25 (Route.bc (Route.ab part440)) (Route.bc (Route.ab part440))))
private theorem part865 : Route 6 11 19 7 100 0 22 :=
  (Route.split 6 11 9 10 3 4 48 52 0 0 22 (Route.bc part521) (Route.bc part864))
private theorem part866 : Route 11 11 19 13 0 94 40 :=
  (Route.bc (Route.split 11 19 5 6 6 7 0 0 18 22 94 (Route.bc (Route.ab part862)) (Route.bc (Route.ab part865))))
private theorem part867 : Route 11 19 21 25 0 76 82 :=
  (Route.split 11 19 10 11 12 13 0 0 36 40 82 (Route.bc (Route.ab part863)) (Route.bc part866))
private theorem part868 : Route 11 21 36 49 0 153 52 :=
  (Route.split 11 21 17 19 24 25 0 0 71 82 52 (Route.bc part670) (Route.bc part867))
private theorem part869 : Route 2 5 7 0 19 1 4 :=
  (Route.split 2 5 3 4 0 0 9 10 0 1 4 (Route.bc part263) (Route.bc part363))
private theorem part870 : Route 5 6 7 1 2 18 11 :=
  (Route.bc (Route.split 5 7 2 4 0 1 1 1 4 7 18 (Route.bc (Route.ab part869)) (Route.bc (Route.ab part116))))
private theorem part871 : Route 5 7 10 2 3 18 17 :=
  (Route.split 5 7 4 6 1 1 1 2 7 11 17 (Route.bc (Route.ab part116)) (Route.bc part870))
private theorem part872 : Route 7 10 11 5 43 34 0 :=
  (Route.split 7 10 5 6 2 3 18 25 17 17 0 (Route.bc (Route.ab part871)) (Route.bc (Route.ab part634)))
private theorem part873 : Route 10 11 11 8 53 0 40 :=
  (Route.ab (Route.bc (Route.split 11 11 5 5 4 4 0 0 20 20 53 (Route.bc (Route.ab part861)) (Route.bc (Route.ab part861)))))
private theorem part874 : Route 10 11 18 13 87 0 35 :=
  (Route.split 10 11 7 11 5 8 34 53 0 0 35 (Route.bc (Route.ab part872)) part873)
private theorem part875 : Route 11 11 18 14 0 86 39 :=
  (Route.split 11 11 9 9 7 7 0 0 43 43 39 (Route.bc (Route.ab part594)) (Route.bc (Route.ab part594)))
private theorem part876 : Route 11 18 21 27 0 74 73 :=
  (Route.split 11 18 10 11 13 14 0 0 35 39 73 (Route.bc (Route.ab part874)) (Route.bc part875))
private theorem part877 : Route 11 21 37 52 0 155 49 :=
  (Route.split 11 21 18 19 27 25 0 0 73 82 49 (Route.bc part876) (Route.bc part867))
private theorem part878 : Route 11 21 73 101 0 308 0 :=
  (Route.split 11 21 36 37 49 52 0 0 153 155 0 part868 part877)
private theorem part879 : Route 11 42 73 202 0 207 0 :=
  (Route.bc (Route.split 11 73 21 21 101 101 0 0 0 0 207 (Route.bc part878) (Route.bc part878)))
private theorem part880 : Route 5 11 11 4 49 0 24 :=
  (Route.split 5 11 5 6 2 2 22 27 0 0 24 (Route.bc part393) (Route.bc part440))
private theorem part881 : Route 2 5 6 0 15 6 0 :=
  (Route.ab (Route.bc (Route.split 5 6 1 1 0 0 3 3 0 0 15 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part391)))))
private theorem part882 : Route 3 3 5 1 0 6 4 :=
  (Route.split 3 3 2 3 0 1 0 0 3 3 4 (Route.bc (Route.ab part337)) part477)
private theorem part883 : Route 3 5 6 1 14 8 0 :=
  (Route.split 3 5 3 3 0 1 8 6 4 4 0 (Route.bc (Route.ab part766)) (Route.bc (Route.ab part882)))
private theorem part884 : Route 5 5 6 1 14 14 0 :=
  (Route.bc (Route.split 5 6 2 3 0 1 6 8 0 0 14 (Route.bc (Route.ab part881)) (Route.bc (Route.ab part883))))
private theorem part885 : Route 5 5 11 1 24 28 0 :=
  (Route.split 5 5 5 6 0 1 10 14 14 14 0 (Route.bc (Route.ab part178)) part884)
private theorem part886 : Route 3 5 6 0 18 6 1 :=
  (Route.split 3 5 3 3 0 0 9 9 3 3 1 (Route.bc (Route.ab part184)) (Route.bc (Route.ab part184)))
private theorem part887 : Route 3 5 11 1 28 13 0 :=
  (Route.split 3 5 5 6 1 0 10 18 7 6 0 (Route.bc part399) part886)
private theorem part888 : Route 5 6 11 2 26 27 0 :=
  (Route.bc (Route.split 5 11 3 3 1 1 13 13 0 0 27 (Route.bc (Route.ab part887)) (Route.bc (Route.ab part887))))
private theorem part889 : Route 5 11 11 3 50 0 26 :=
  (Route.split 5 11 5 6 1 2 24 26 0 0 26 (Route.bc part885) (Route.bc part888))
private theorem part890 : Route 10 11 11 7 46 0 50 :=
  (Route.ab (Route.bc (Route.split 11 11 5 5 4 3 0 0 24 26 46 (Route.bc (Route.ab part880)) (Route.bc (Route.ab part889)))))
private theorem part891 : Route 11 11 19 14 0 93 39 :=
  (Route.split 11 11 9 10 7 7 0 0 43 50 39 (Route.bc (Route.ab part594)) (Route.bc (Route.ab part890)))
private theorem part892 : Route 11 11 38 28 0 185 25 :=
  (Route.split 11 11 19 19 14 14 0 0 92 93 25 part842 part891)
private theorem part893 : Route 11 11 73 53 0 356 0 :=
  (Route.split 11 11 35 38 25 28 0 0 171 185 0 part843 part892)
private theorem part894 : Route 11 22 73 106 0 303 0 :=
  (Route.bc (Route.split 11 73 11 11 53 53 0 0 0 0 303 (Route.bc part893) (Route.bc part893)))
private theorem part895 : Route 11 43 73 207 0 202 0 :=
  (Route.bc (Route.split 11 73 21 22 101 106 0 0 0 0 202 (Route.bc part878) (Route.bc part894)))
private theorem part896 : Route 11 73 85 409 0 0 0 :=
  (Route.split 11 73 42 43 202 207 0 0 0 0 0 (Route.bc part879) (Route.bc part895))
theorem route_11_73_85 : Route 11 73 85 409 0 0 0 := part896
private theorem part897 : Route 11 21 37 50 0 158 51 :=
  (Route.split 11 21 18 19 25 25 0 0 76 82 51 (Route.bc part855) (Route.bc part867))
private theorem part898 : Route 11 11 37 26 0 182 27 :=
  (Route.split 11 11 18 19 13 13 0 0 88 94 27 part848 part866)
private theorem part899 : Route 11 22 37 52 0 156 54 :=
  (Route.bc (Route.split 11 37 11 11 26 26 0 0 27 27 156 (Route.bc part898) (Route.bc part898)))
private theorem part900 : Route 11 37 43 102 0 105 106 :=
  (Route.split 11 37 21 22 50 52 0 0 51 54 106 (Route.bc part897) (Route.bc part899))
private theorem part901 : Route 10 11 37 25 182 0 23 :=
  (Route.split 10 11 18 19 13 12 87 95 0 0 23 part874 part863)
private theorem part902 : Route 11 20 37 50 0 157 46 :=
  (Route.bc (Route.split 11 37 10 10 25 25 0 0 23 23 157 (Route.bc (Route.ab part901)) (Route.bc (Route.ab part901))))
private theorem part903 : Route 2 5 7 0 15 1 5 :=
  (Route.bc (Route.split 2 7 2 3 0 0 6 9 2 3 1 (Route.bc (Route.ab part109)) (Route.bc part695)))
private theorem part904 : Route 2 6 7 1 18 0 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 9 9 3 2 0 (Route.bc part695) (Route.bc part137)))
private theorem part905 : Route 2 7 11 1 33 10 0 :=
  (Route.split 2 7 5 6 0 1 15 18 5 5 0 (Route.bc part903) (Route.bc part904))
private theorem part906 : Route 4 7 11 2 32 20 0 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 1 1 10 10 0 0 32 (Route.bc (Route.ab part905)) (Route.bc (Route.ab part905)))))
private theorem part907 : Route 7 8 11 4 40 30 0 :=
  (Route.bc (Route.split 7 11 4 4 2 2 20 20 0 0 30 (Route.bc (Route.ab part906)) (Route.bc (Route.ab part906))))
private theorem part908 : Route 8 11 14 8 60 0 36 :=
  (Route.split 8 11 7 7 4 4 30 30 0 0 36 (Route.bc (Route.ab part907)) (Route.bc (Route.ab part907)))
private theorem part909 : Route 4 5 6 0 12 0 12 :=
  (Route.split 4 5 3 3 0 0 6 6 0 0 12 (Route.bc (Route.ab part584)) (Route.bc (Route.ab part584)))
private theorem part910 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part361)))
private theorem part911 : Route 2 3 5 0 7 4 1 :=
  (Route.split 2 3 2 3 0 0 2 5 2 2 1 (Route.bc (Route.ab part26)) (Route.bc part910))
private theorem part912 : Route 2 5 6 0 16 1 4 :=
  (Route.split 2 5 3 3 0 0 9 7 0 1 4 (Route.bc part263) (Route.bc part911))
private theorem part913 : Route 1 4 5 0 8 3 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 4 4 0 0 3 (Route.bc part117) (Route.bc part117)))
private theorem part914 : Route 4 4 5 1 7 9 1 :=
  (Route.split 4 4 2 3 0 1 3 4 4 5 1 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part87)))
private theorem part915 : Route 4 5 5 1 12 1 7 :=
  (Route.split 4 5 1 4 0 1 3 9 0 1 7 (Route.bc (Route.ab part913)) (Route.bc (Route.ab part914)))
private theorem part916 : Route 4 5 6 1 15 1 7 :=
  (Route.split 4 5 1 5 0 1 3 12 0 1 7 (Route.bc (Route.ab part913)) part915)
private theorem part917 : Route 5 6 6 1 2 11 15 :=
  (Route.split 5 6 2 4 0 1 1 1 4 7 15 (Route.bc (Route.ab part912)) (Route.bc (Route.ab part916)))
private theorem part918 : Route 5 6 10 1 2 27 11 :=
  (Route.split 5 6 4 6 0 1 0 2 12 15 11 (Route.bc (Route.ab part909)) (Route.bc part917))
private theorem part919 : Route 5 5 8 1 1 15 13 :=
  (Route.split 5 5 3 5 1 0 0 1 5 10 13 (Route.bc (Route.ab part180)) part178)
private theorem part920 : Route 5 8 10 2 2 26 14 :=
  (Route.split 5 8 5 5 1 1 1 1 13 13 14 (Route.bc part919) (Route.bc part919))
private theorem part921 : Route 5 10 14 3 4 25 25 :=
  (Route.split 5 10 6 8 1 2 2 2 11 14 25 (Route.bc part918) (Route.bc part920))
private theorem part922 : Route 2 5 6 0 3 6 4 :=
  (Route.split 2 5 2 4 0 0 1 2 2 4 4 (Route.bc part27) (Route.bc part209))
private theorem part923 : Route 4 5 6 1 2 9 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 1 1 4 5 9 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part450))))
private theorem part924 : Route 5 6 6 1 15 2 13 :=
  (Route.bc (Route.split 5 6 2 4 0 1 6 9 4 9 2 (Route.bc (Route.ab part922)) (Route.bc (Route.ab part923))))
private theorem part925 : Route 5 6 8 2 22 0 12 :=
  (Route.split 5 6 4 4 1 1 11 11 0 0 12 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part168)))
private theorem part926 : Route 5 6 14 3 37 2 11 :=
  (Route.split 5 6 6 8 1 2 15 22 2 0 11 part924 part925)
private theorem part927 : Route 5 6 7 1 18 1 14 :=
  (Route.split 5 6 3 4 0 1 9 9 0 1 14 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part371)))
private theorem part928 : Route 4 5 6 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 6 0 0 15 (Route.bc (Route.ab part881)) (Route.bc (Route.ab part881)))))
private theorem part929 : Route 5 6 7 0 21 0 15 :=
  (Route.split 5 6 3 4 0 0 9 12 0 0 15 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part928)))
private theorem part930 : Route 5 6 14 1 39 1 14 :=
  (Route.split 5 6 7 7 1 0 18 21 1 0 14 part927 part929)
private theorem part931 : Route 6 10 14 4 3 36 25 :=
  (Route.bc (Route.split 6 14 5 5 3 1 2 1 11 14 36 (Route.bc (Route.ab part926)) (Route.bc (Route.ab part930))))
private theorem part932 : Route 10 11 14 7 61 0 50 :=
  (Route.bc (Route.split 10 14 5 6 3 4 25 36 25 25 0 (Route.bc (Route.ab part921)) (Route.bc (Route.ab part931))))
private theorem part933 : Route 11 14 18 15 0 86 53 :=
  (Route.split 11 14 8 10 8 7 0 0 36 50 53 (Route.bc (Route.ab part908)) (Route.bc (Route.ab part932)))
private theorem part934 : Route 11 18 23 26 0 85 75 :=
  (Route.split 11 18 9 14 11 15 0 0 32 53 75 (Route.bc (Route.ab part672)) (Route.bc part933))
private theorem part935 : Route 9 11 12 6 52 0 45 :=
  (Route.split 9 11 6 6 3 3 26 26 0 0 45 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part521)))
private theorem part936 : Route 3 3 11 1 14 14 0 :=
  (Route.split 3 3 5 6 1 0 7 7 5 9 0 (Route.ab part155) part159)
private theorem part937 : Route 3 6 11 1 32 14 0 :=
  (Route.bc (Route.split 3 11 3 3 1 0 14 18 0 0 14 (Route.bc part936) (Route.bc (Route.ab part318))))
private theorem part938 : Route 4 6 6 1 16 1 10 :=
  (Route.bc (Route.split 4 6 3 3 1 0 7 9 5 5 1 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part232))))
private theorem part939 : Route 4 6 11 2 31 17 0 :=
  (Route.split 4 6 5 6 1 1 15 16 7 10 0 (Route.bc part916) (Route.bc part938))
private theorem part940 : Route 6 7 11 3 31 30 0 :=
  (Route.bc (Route.split 6 11 3 4 1 2 14 17 0 0 30 (Route.bc (Route.ab part937)) (Route.bc (Route.ab part939))))
private theorem part941 : Route 7 10 11 5 50 29 0 :=
  (Route.bc (Route.split 7 11 4 6 2 3 20 30 0 0 29 (Route.bc (Route.ab part906)) (Route.bc (Route.ab part940))))
private theorem part942 : Route 10 11 12 9 49 0 46 :=
  (Route.split 10 11 5 7 4 5 20 29 0 0 46 (Route.bc (Route.ab part718)) (Route.bc (Route.ab part941)))
private theorem part943 : Route 11 12 19 15 0 91 43 :=
  (Route.split 11 12 9 10 6 9 0 0 45 46 43 (Route.bc (Route.ab part935)) (Route.bc (Route.ab part942)))
private theorem part944 : Route 11 19 23 29 0 82 77 :=
  (Route.split 11 19 11 12 14 15 0 0 39 43 77 (Route.bc part842) (Route.bc part943))
private theorem part945 : Route 11 23 37 55 0 152 56 :=
  (Route.split 11 23 18 19 26 29 0 0 75 77 56 (Route.bc part934) (Route.bc part944))
private theorem part946 : Route 11 37 43 105 0 102 102 :=
  (Route.split 11 37 20 23 50 55 0 0 46 56 102 (Route.bc part902) (Route.bc part945))
private theorem part947 : Route 11 43 74 207 0 208 0 :=
  (Route.split 11 43 37 37 102 105 0 0 106 102 0 (Route.bc part900) (Route.bc part946))
private theorem part948 : Route 1 4 5 0 9 3 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 5 4 0 0 3 (Route.bc part756) (Route.bc part117)))
private theorem part949 : Route 4 5 9 1 22 1 8 :=
  (Route.split 4 5 1 8 0 1 3 19 0 1 8 (Route.bc (Route.ab part948)) part25)
private theorem part950 : Route 5 6 9 2 2 21 11 :=
  (Route.split 5 6 4 5 1 1 1 1 9 12 11 (Route.bc (Route.ab part89)) (Route.bc part438))
private theorem part951 : Route 5 9 10 3 3 19 20 :=
  (Route.split 5 9 4 6 1 2 1 2 8 11 20 (Route.bc (Route.ab part949)) (Route.bc part950))
private theorem part952 : Route 4 5 6 1 12 11 1 :=
  (Route.split 4 5 3 3 0 1 6 6 6 5 1 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part214)))
private theorem part953 : Route 5 6 9 2 25 2 11 :=
  (Route.split 5 6 4 5 1 1 11 14 1 1 11 (Route.bc (Route.ab part952)) (Route.bc (Route.ab part392)))
private theorem part954 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part955 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part954)
private theorem part956 : Route 1 1 5 0 0 0 1 :=
  (Route.split 1 1 2 3 0 0 0 0 0 0 1 part954 part955)
private theorem part957 : Route 1 2 5 0 0 0 2 :=
  (Route.bc (Route.split 1 5 1 1 0 0 0 0 1 1 0 (Route.bc part956) (Route.bc part956)))
private theorem part958 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part955) (Route.bc (Route.ab part40))))
private theorem part959 : Route 1 3 3 0 1 0 3 :=
  (Route.bc (Route.split 1 3 1 2 0 0 0 1 1 2 0 (Route.bc part955) (Route.bc part958)))
private theorem part960 : Route 1 3 5 0 1 0 3 :=
  (Route.split 1 3 2 3 0 0 0 1 0 0 3 (Route.bc part35) part959)
private theorem part961 : Route 1 5 5 0 1 0 5 :=
  (Route.bc (Route.split 1 5 2 3 0 0 0 1 2 3 0 (Route.bc part957) (Route.bc part960)))
private theorem part962 : Route 5 5 6 0 14 15 1 :=
  (Route.split 5 5 1 5 0 0 0 14 5 10 1 (Route.bc (Route.ab part961)) (Route.bc (Route.ab (Route.bc part178))))
private theorem part963 : Route 5 6 9 1 26 1 13 :=
  (Route.split 5 6 4 5 1 0 11 15 0 1 13 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part962)))
private theorem part964 : Route 6 9 10 3 3 24 24 :=
  (Route.split 6 9 5 5 2 1 2 1 11 13 24 (Route.bc (Route.ab part953)) (Route.bc (Route.ab part963)))
private theorem part965 : Route 9 10 11 6 43 44 0 :=
  (Route.split 9 10 5 6 3 3 19 24 20 24 0 (Route.bc (Route.ab part951)) (Route.bc (Route.ab part964)))
private theorem part966 : Route 1 2 5 0 5 1 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 1 1 part2 part356)
private theorem part967 : Route 2 2 5 0 1 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 1 1 1 5 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part966))))
private theorem part968 : Route 2 4 5 0 1 5 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 0 2 2 5 (Route.bc part967) (Route.bc part222)))
private theorem part969 : Route 2 3 5 0 6 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 6 (Route.bc (Route.ab part397)) (Route.bc (Route.ab part397)))))
private theorem part970 : Route 3 4 5 0 1 6 7 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 1 4 3 6 (Route.bc (Route.ab part969)) (Route.bc (Route.ab part77))))
private theorem part971 : Route 4 5 5 0 11 1 11 :=
  (Route.bc (Route.split 4 5 2 3 0 0 5 6 4 7 1 (Route.bc (Route.ab part968)) (Route.bc (Route.ab part970))))
private theorem part972 : Route 5 5 9 1 2 24 10 :=
  (Route.split 5 5 4 5 0 1 1 1 11 13 10 (Route.bc (Route.ab part971)) (Route.bc part548))
private theorem part973 : Route 5 9 11 3 48 22 0 :=
  (Route.split 5 9 5 6 1 2 24 24 10 12 0 (Route.bc (Route.ab part972)) (Route.bc part193))
private theorem part974 : Route 9 10 11 6 43 45 0 :=
  (Route.bc (Route.split 9 11 5 5 3 3 21 22 0 0 45 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part973))))
private theorem part975 : Route 10 11 18 12 89 0 37 :=
  (Route.split 10 11 9 9 6 6 44 45 0 0 37 (Route.bc (Route.ab part965)) (Route.bc (Route.ab part974)))
private theorem part976 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc part410) (Route.bc part410)))
private theorem part977 : Route 4 5 6 0 16 10 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 7 9 0 1 10 (Route.bc (Route.ab part976)) (Route.bc (Route.ab part369))))
private theorem part978 : Route 4 5 11 1 27 19 0 :=
  (Route.split 4 5 5 6 1 0 11 16 9 10 0 (Route.bc part219) part977)
private theorem part979 : Route 5 10 11 3 46 25 0 :=
  (Route.bc (Route.split 5 11 4 6 1 2 19 27 0 0 25 (Route.bc (Route.ab part978)) (Route.bc part440)))
private theorem part980 : Route 10 10 11 6 43 50 0 :=
  (Route.ab (Route.bc (Route.split 10 11 5 5 3 3 25 25 0 0 43 (Route.bc (Route.ab part979)) (Route.bc (Route.ab part979)))))
private theorem part981 : Route 10 11 19 12 94 0 37 :=
  (Route.split 10 11 9 10 6 6 44 50 0 0 37 (Route.bc (Route.ab part965)) (Route.bc (Route.ab part980)))
private theorem part982 : Route 10 11 37 24 183 0 25 :=
  (Route.split 10 11 18 19 12 12 89 94 0 0 25 part975 part981)
private theorem part983 : Route 11 20 37 49 0 158 48 :=
  (Route.bc (Route.split 11 37 10 10 24 25 0 0 25 23 158 (Route.bc (Route.ab part982)) (Route.bc (Route.ab part901))))
private theorem part984 : Route 11 37 43 104 0 104 103 :=
  (Route.split 11 37 20 23 49 55 0 0 48 56 103 (Route.bc part983) (Route.bc part945))
private theorem part985 : Route 2 3 3 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part435)) (Route.bc (Route.ab part435)))))
private theorem part986 : Route 3 3 5 1 0 8 3 :=
  (Route.split 3 3 2 3 0 1 0 0 4 4 3 (Route.bc (Route.ab part985)) (Route.bc part477))
private theorem part987 : Route 3 3 9 1 1 14 3 :=
  (Route.split 3 3 4 5 0 1 1 0 6 8 3 part217 part986)
private theorem part988 : Route 3 5 9 1 22 1 6 :=
  (Route.bc (Route.split 3 9 2 3 0 1 8 14 3 3 1 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part987))))
private theorem part989 : Route 3 6 9 1 27 1 7 :=
  (Route.bc (Route.split 3 9 3 3 1 0 11 16 4 3 1 (Route.bc (Route.ab part480)) (Route.bc (Route.ab part612))))
private theorem part990 : Route 3 9 11 2 49 13 0 :=
  (Route.split 3 9 5 6 1 1 22 27 6 7 0 (Route.bc part988) (Route.bc part989))
private theorem part991 : Route 6 9 11 4 47 26 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 3 2 2 13 13 0 0 47 (Route.bc (Route.ab part990)) (Route.bc (Route.ab part990)))))
private theorem part992 : Route 9 11 11 7 47 0 44 :=
  (Route.split 9 11 5 6 3 4 21 26 0 0 44 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part991)))
private theorem part993 : Route 11 11 18 14 0 88 40 :=
  (Route.split 11 11 9 9 7 7 0 0 44 44 40 (Route.bc (Route.ab part992)) (Route.bc (Route.ab part992)))
private theorem part994 : Route 5 5 9 1 2 23 10 :=
  (Route.split 5 5 4 5 0 1 1 1 11 12 10 (Route.bc (Route.ab part971)) (Route.bc part390))
private theorem part995 : Route 5 9 11 3 47 22 0 :=
  (Route.split 5 9 5 6 1 2 23 24 10 12 0 (Route.bc (Route.ab part994)) (Route.bc part193))
private theorem part996 : Route 3 5 6 0 15 8 1 :=
  (Route.split 3 5 3 3 0 0 6 9 5 3 1 (Route.bc (Route.ab part388)) (Route.bc (Route.ab part184)))
private theorem part997 : Route 3 6 9 1 26 1 7 :=
  (Route.split 3 6 4 5 1 0 11 15 0 1 7 (Route.bc part167) (Route.bc part996))
private theorem part998 : Route 6 6 9 2 2 25 14 :=
  (Route.bc (Route.split 6 9 3 3 1 1 1 1 7 7 25 (Route.bc (Route.ab part997)) (Route.bc (Route.ab part997))))
private theorem part999 : Route 6 9 11 4 46 25 0 :=
  (Route.split 6 9 5 6 2 2 21 25 11 14 0 (Route.bc (Route.ab part950)) (Route.bc (Route.ab part998)))
private theorem part1000 : Route 9 11 11 7 47 0 43 :=
  (Route.split 9 11 5 6 3 4 22 25 0 0 43 (Route.bc (Route.ab part995)) (Route.bc (Route.ab part999)))
private theorem part1001 : Route 1 5 5 0 12 0 3 :=
  (Route.split 1 5 2 3 0 0 5 7 0 0 3 (Route.bc part756) (Route.bc part436))
private theorem part1002 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part545))))
private theorem part1003 : Route 4 5 5 1 11 1 8 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 7 4 4 1 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part1002))))
private theorem part1004 : Route 5 5 5 1 1 11 11 :=
  (Route.split 5 5 1 4 0 1 0 1 3 8 11 (Route.bc (Route.ab part1001)) (Route.bc (Route.ab part1003)))
private theorem part1005 : Route 5 5 11 2 23 25 0 :=
  (Route.split 5 5 5 6 1 1 11 12 11 14 0 (Route.bc (Route.ab part1004)) part392)
private theorem part1006 : Route 5 10 11 3 53 22 0 :=
  (Route.bc (Route.split 5 11 5 5 1 2 28 25 0 0 22 (Route.bc (Route.ab part885)) (Route.bc (Route.ab part1005))))
private theorem part1007 : Route 10 11 11 7 47 0 49 :=
  (Route.split 10 11 5 6 3 4 22 25 0 0 49 (Route.bc (Route.ab part1006)) (Route.bc (Route.ab part864)))
private theorem part1008 : Route 11 11 19 14 0 92 40 :=
  (Route.split 11 11 9 10 7 7 0 0 43 49 40 (Route.bc (Route.ab part1000)) (Route.bc (Route.ab part1007)))
private theorem part1009 : Route 11 11 37 28 0 180 26 :=
  (Route.split 11 11 18 19 14 14 0 0 88 92 26 part993 part1008)
private theorem part1010 : Route 11 22 37 54 0 154 53 :=
  (Route.bc (Route.split 11 37 11 11 26 28 0 0 27 26 154 (Route.bc part898) (Route.bc part1009)))
private theorem part1011 : Route 11 37 43 104 0 104 104 :=
  (Route.split 11 37 21 22 50 54 0 0 51 53 104 (Route.bc part897) (Route.bc part1010))
private theorem part1012 : Route 11 43 74 208 0 207 0 :=
  (Route.split 11 43 37 37 104 104 0 0 103 104 0 (Route.bc part984) (Route.bc part1011))
private theorem part1013 : Route 11 74 86 415 0 0 0 :=
  (Route.split 11 74 43 43 207 208 0 0 0 0 0 (Route.bc part947) (Route.bc part1012))
theorem route_11_74_86 : Route 11 74 86 415 0 0 0 := part1013

end RectangularH3.SplitRoute26
