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
private theorem part3 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part4 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part2 part3)
private theorem part5 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part4) (Route.bc part4)))
private theorem part6 : Route 1 3 7 0 9 4 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 3 6 0 0 4 (Route.bc part4) (Route.bc part5)))
private theorem part7 : Route 1 5 7 0 15 4 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 6 9 0 0 4 (Route.bc part5) (Route.bc part6)))
private theorem part8 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part9 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part10 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part9)
private theorem part11 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part10)) (Route.bc part8))
private theorem part12 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part8) part11)
private theorem part13 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part9)))
private theorem part14 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part15 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part14)
private theorem part16 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part0 part15)
private theorem part17 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part16)))
private theorem part18 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part17))))
private theorem part19 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part13 part18)
private theorem part20 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part9)) (Route.bc (Route.ab (Route.bc part9))))
private theorem part21 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part9)) part20)
private theorem part22 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part13 part21)
private theorem part23 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 3 4 0 1 6 8 3 3 0 (Route.bc part12) (Route.bc part23))
private theorem part25 : Route 3 5 7 1 14 10 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 4 6 0 0 14 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part24)))))
private theorem part26 : Route 2 5 7 0 15 8 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 4 4 0 0 15 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part7)))))
private theorem part27 : Route 4 5 7 1 14 14 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 0 6 8 0 0 14 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part26)))))
private theorem part28 : Route 5 7 7 2 24 0 13 :=
  (Route.split 5 7 3 4 1 1 10 14 0 0 13 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part27)))
private theorem part29 : Route 4 5 7 2 13 12 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 6 6 0 0 13 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24)))))
private theorem part30 : Route 5 7 8 3 26 0 12 :=
  (Route.split 5 7 4 4 1 2 14 12 0 0 12 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part29)))
private theorem part31 : Route 5 7 15 5 50 0 10 :=
  (Route.split 5 7 7 8 2 3 24 26 0 0 10 part28 part30)
private theorem part32 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part33 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part32))
private theorem part34 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part32) part33)
private theorem part35 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34)))))
private theorem part36 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part17))
private theorem part37 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part32) (Route.bc part32))
private theorem part38 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part18) (Route.bc part8))
private theorem part39 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part38))))
private theorem part40 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part36)) part39)
private theorem part41 : Route 3 5 5 2 1 3 7 :=
  (Route.bc (Route.split 3 5 2 3 0 2 0 1 4 3 3 (Route.bc (Route.ab part35)) (Route.bc part40)))
private theorem part42 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part43 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part42 part1)
private theorem part44 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part43) (Route.bc part43)))
private theorem part45 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part44)))))
private theorem part46 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part20) (Route.bc part20))
private theorem part47 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part46))))
private theorem part48 : Route 2 4 5 0 13 1 2 :=
  (Route.split 2 4 2 3 0 0 6 7 0 1 2 (Route.bc (Route.ab part45)) (Route.bc part47))
private theorem part49 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part43) (Route.bc part44)))
private theorem part50 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part49)))))
private theorem part51 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part15) (Route.bc part1))
private theorem part52 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part9)))
private theorem part53 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part9)) (Route.ab part52))
private theorem part54 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part21) (Route.bc part53))
private theorem part55 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part54)))))
private theorem part56 : Route 3 4 5 1 12 1 2 :=
  (Route.split 3 4 2 3 0 1 6 6 0 1 2 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part55)))
private theorem part57 : Route 4 5 5 1 2 4 12 :=
  (Route.split 4 5 2 3 0 1 1 1 2 2 12 (Route.bc (Route.ab part48)) (Route.bc (Route.ab part56)))
private theorem part58 : Route 5 5 7 3 11 15 0 :=
  (Route.split 5 5 3 4 2 1 7 4 3 12 0 (Route.bc (Route.ab (Route.bc part41))) (Route.bc (Route.ab part57)))
private theorem part59 : Route 1 2 7 0 8 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4))))
private theorem part60 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part61 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part60))
private theorem part62 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part10) (Route.bc part10))
private theorem part63 : Route 1 3 7 0 12 3 0 :=
  (Route.split 1 3 3 4 0 0 6 6 1 2 0 (Route.bc part61) part62)
private theorem part64 : Route 1 5 7 0 20 3 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 8 12 0 0 3 (Route.bc part59) (Route.bc part63)))
private theorem part65 : Route 2 5 7 0 20 6 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 3 3 0 0 20 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part64)))))
private theorem part66 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part60))))
private theorem part67 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part42) (Route.bc part42))
private theorem part68 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part67)) part8)
private theorem part69 : Route 2 2 7 0 5 9 0 :=
  (Route.split 2 2 3 4 0 0 2 3 4 5 0 part66 part68)
private theorem part70 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part61)) (Route.bc (Route.ab (Route.bc part61))))))
private theorem part71 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part18)))
private theorem part72 : Route 2 3 7 1 10 4 0 :=
  (Route.split 2 3 3 4 0 1 6 4 1 3 0 part70 part71)
private theorem part73 : Route 2 5 7 1 19 4 0 :=
  (Route.bc (Route.split 2 7 2 3 0 1 9 10 0 0 4 (Route.bc (Route.ab part69)) (Route.bc part72)))
private theorem part74 : Route 3 5 7 1 19 7 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 3 4 0 0 19 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part73)))))
private theorem part75 : Route 5 5 7 1 13 19 0 :=
  (Route.bc (Route.split 5 7 2 3 0 1 6 7 0 0 19 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part74))))
private theorem part76 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part17)) (Route.bc part8))
private theorem part77 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part33)) (Route.bc (Route.ab (Route.bc part33))))))
private theorem part78 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part77))))
private theorem part79 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part76)) part78)
private theorem part80 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part12)) (Route.bc part79)))
private theorem part81 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part52 part21)
private theorem part82 : Route 2 4 5 2 6 0 2 :=
  (Route.bc (Route.split 2 5 2 2 1 1 3 3 1 1 0 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part81))))
private theorem part83 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10))))
private theorem part84 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part83)))
private theorem part85 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part66)) (Route.bc part53))
private theorem part86 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part85))))
private theorem part87 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part84)) (Route.bc part86))
private theorem part88 : Route 4 5 5 3 1 5 7 :=
  (Route.bc (Route.split 4 5 2 3 2 1 0 1 2 5 5 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part87))))
private theorem part89 : Route 5 5 7 4 10 13 0 :=
  (Route.split 5 5 3 4 1 3 5 5 6 7 0 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part88)))
private theorem part90 : Route 5 7 10 5 32 0 9 :=
  (Route.split 5 7 5 5 1 4 19 13 0 0 9 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part89)))
private theorem part91 : Route 5 7 15 8 47 0 6 :=
  (Route.split 5 7 5 10 3 5 15 32 0 0 6 (Route.bc (Route.ab part58)) part90)
private theorem part92 : Route 7 10 15 13 0 42 16 :=
  (Route.bc (Route.split 7 15 5 5 5 8 0 0 10 6 42 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part91))))
private theorem part93 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part94 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part93)
private theorem part95 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part94)
private theorem part96 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part95) (Route.bc (Route.ab part2))))
private theorem part97 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 1 2 1 0 2 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part32)))))
private theorem part98 : Route 2 3 5 1 5 1 2 :=
  (Route.split 2 3 2 3 0 1 2 3 1 0 2 (Route.bc part97) part76)
private theorem part99 : Route 3 4 5 1 2 5 5 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 1 2 3 5 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part12))))
private theorem part100 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 1 1 2 3 (Route.bc part81) (Route.bc part22)))
private theorem part101 : Route 4 4 5 2 1 6 6 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 3 3 3 3 1 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100)))))
private theorem part102 : Route 4 5 7 3 11 11 0 :=
  (Route.split 4 5 3 4 1 2 5 6 5 6 0 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part101)))
private theorem part103 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part32)) (Route.bc part53))
private theorem part104 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part66)) part103)
private theorem part105 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part93)) part1)
private theorem part106 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part105) (Route.bc part2)))
private theorem part107 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part106)) (Route.bc part8))
private theorem part108 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part8) part107)
private theorem part109 : Route 3 4 5 1 1 7 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 0 1 3 7 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part108))))
private theorem part110 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part45)))
private theorem part111 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part9 part51)
private theorem part112 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43))))
private theorem part113 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part111) (Route.bc part112))
private theorem part114 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part68)))
private theorem part115 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part114)))))
private theorem part116 : Route 4 4 5 1 1 5 9 :=
  (Route.split 4 4 2 3 0 1 1 0 2 3 9 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part115)))
private theorem part117 : Route 4 5 7 2 12 13 0 :=
  (Route.split 4 5 3 4 1 1 7 5 4 9 0 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part116)))
private theorem part118 : Route 5 7 8 5 24 0 9 :=
  (Route.split 5 7 4 4 3 2 11 13 0 0 9 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part117)))
private theorem part119 : Route 7 8 10 8 0 21 21 :=
  (Route.split 7 8 5 5 3 5 0 0 12 9 21 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part118)))
private theorem part120 : Route 5 5 7 2 13 16 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 1 1 6 10 0 0 13 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part25)))))
private theorem part121 : Route 5 7 9 3 30 0 12 :=
  (Route.split 5 7 4 5 1 2 14 16 0 0 12 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part120)))
private theorem part122 : Route 5 7 9 5 28 0 9 :=
  (Route.split 5 7 4 5 2 3 13 15 0 0 9 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part58)))
private theorem part123 : Route 7 9 10 8 0 21 25 :=
  (Route.split 7 9 5 5 3 5 0 0 12 9 25 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part122)))
private theorem part124 : Route 7 10 17 16 0 46 13 :=
  (Route.split 7 10 8 9 8 8 0 0 21 25 13 (Route.bc part119) (Route.bc part123))
private theorem part125 : Route 7 10 32 29 0 88 0 :=
  (Route.split 7 10 15 17 13 16 0 0 42 46 0 part92 part124)
private theorem part126 : Route 7 20 32 58 0 59 0 :=
  (Route.bc (Route.split 7 32 10 10 29 29 0 0 0 0 59 (Route.bc part125) (Route.bc part125)))
private theorem part127 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part93) part93)
private theorem part128 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part127)
private theorem part129 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 0 1 0 0 1 0 0 part93 part14)
private theorem part130 : Route 1 1 4 1 1 2 0 :=
  (Route.split 1 1 2 2 1 0 0 1 1 1 0 part129 part127)
private theorem part131 : Route 1 1 7 1 2 3 0 :=
  (Route.split 1 1 3 4 0 1 1 1 1 2 0 part128 part130)
private theorem part132 : Route 1 2 7 1 5 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 1 3 2 0 0 3 (Route.bc part4) (Route.bc part131)))
private theorem part133 : Route 1 3 7 1 8 3 0 :=
  (Route.bc (Route.split 1 7 1 2 0 1 3 5 0 0 3 (Route.bc part4) (Route.bc part132)))
private theorem part134 : Route 1 5 7 1 14 3 0 :=
  (Route.bc (Route.split 1 7 2 3 0 1 6 8 0 0 3 (Route.bc part5) (Route.bc part133)))
private theorem part135 : Route 2 5 7 1 14 7 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 1 4 3 0 0 14 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part134)))))
private theorem part136 : Route 4 5 7 2 13 13 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 7 6 0 0 13 (Route.bc (Route.ab part135)) (Route.bc (Route.ab part24)))))
private theorem part137 : Route 5 7 8 4 25 0 11 :=
  (Route.split 5 7 4 4 2 2 13 12 0 0 11 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part29)))
private theorem part138 : Route 5 7 16 7 51 0 8 :=
  (Route.split 5 7 8 8 4 3 25 26 0 0 8 part137 part30)
private theorem part139 : Route 5 7 8 4 26 0 11 :=
  (Route.split 5 7 4 4 2 2 13 13 0 0 11 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part136)))
private theorem part140 : Route 5 7 16 8 51 0 7 :=
  (Route.split 5 7 8 8 4 4 25 26 0 0 7 part137 part139)
private theorem part141 : Route 5 7 32 15 102 0 0 :=
  (Route.split 5 7 16 16 7 8 51 51 0 0 0 part138 part140)
private theorem part142 : Route 7 10 32 30 0 87 0 :=
  (Route.bc (Route.split 7 32 5 5 15 15 0 0 0 0 87 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part141))))
private theorem part143 : Route 7 20 32 59 0 58 0 :=
  (Route.bc (Route.split 7 32 10 10 30 29 0 0 0 0 58 (Route.bc part142) (Route.bc part125)))
private theorem part144 : Route 7 32 40 117 0 0 0 :=
  (Route.split 7 32 20 20 58 59 0 0 0 0 0 (Route.bc part126) (Route.bc part143))
theorem route_7_32_40 : Route 7 32 40 117 0 0 0 := part144
private theorem part145 : Route 5 6 7 2 20 13 0 :=
  (Route.bc (Route.split 5 7 3 3 1 1 10 10 0 0 13 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part25))))
private theorem part146 : Route 5 7 14 5 46 0 10 :=
  (Route.split 5 7 6 8 2 3 20 26 0 0 10 (Route.bc part145) part30)
private theorem part147 : Route 5 7 7 3 22 0 12 :=
  (Route.split 5 7 3 4 1 2 10 12 0 0 12 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part29)))
private theorem part148 : Route 5 7 7 3 23 0 12 :=
  (Route.split 5 7 3 4 1 2 10 13 0 0 12 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part136)))
private theorem part149 : Route 5 7 14 6 45 0 9 :=
  (Route.split 5 7 7 7 3 3 22 23 0 0 9 part147 part148)
private theorem part150 : Route 7 10 14 11 0 40 19 :=
  (Route.bc (Route.split 7 14 5 5 5 6 0 0 10 9 40 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part149))))
private theorem part151 : Route 5 7 14 8 43 0 6 :=
  (Route.split 5 7 5 9 3 5 15 28 0 0 6 (Route.bc (Route.ab part58)) part122)
private theorem part152 : Route 7 10 14 13 0 38 16 :=
  (Route.bc (Route.split 7 14 5 5 8 5 0 0 6 10 38 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part146))))
private theorem part153 : Route 7 14 20 24 0 35 27 :=
  (Route.split 7 14 10 10 11 13 0 0 19 16 27 (Route.bc part150) (Route.bc part152))
private theorem part154 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part11))))
private theorem part155 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part2) (Route.bc part106))
private theorem part156 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part76))))
private theorem part157 : Route 3 3 6 1 1 6 4 :=
  (Route.split 3 3 3 3 0 1 1 0 3 3 4 part154 part156)
private theorem part158 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part42)
private theorem part159 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part158) (Route.bc part158)))
private theorem part160 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part158) (Route.bc part159))
private theorem part161 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part160)) (Route.bc (Route.ab (Route.bc part160))))))
private theorem part162 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part161)))
private theorem part163 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part162) (Route.bc part86))
private theorem part164 : Route 3 6 7 2 15 9 0 :=
  (Route.split 3 6 3 4 1 1 6 9 4 5 0 (Route.bc (Route.ab part157)) (Route.bc part163))
private theorem part165 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part8) (Route.bc part8))
private theorem part166 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part85)))
private theorem part167 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part165)) part166)
private theorem part168 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part68) (Route.bc part68))
private theorem part169 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part68) part168)
private theorem part170 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part21 part21)
private theorem part171 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 1 0 0 1 2 2 1 part18 part21)
private theorem part172 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 4 2 1 1 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part171))))
private theorem part173 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 0 1 0 1 5 3 8 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part172))))
private theorem part174 : Route 4 6 7 2 15 13 0 :=
  (Route.split 4 6 3 4 1 1 7 8 5 8 0 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part173)))
private theorem part175 : Route 6 7 7 4 22 0 13 :=
  (Route.split 6 7 3 4 2 2 9 13 0 0 13 (Route.bc (Route.ab part164)) (Route.bc (Route.ab part174)))
private theorem part176 : Route 7 7 11 6 0 26 20 :=
  (Route.split 7 7 5 6 2 4 0 0 13 13 20 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part175)))
private theorem part177 : Route 2 3 7 2 8 2 0 :=
  (Route.split 2 3 3 4 1 1 3 5 1 1 0 part103 part85)
private theorem part178 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part61)))))
private theorem part179 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part178)) (Route.bc (Route.ab part70)))
private theorem part180 : Route 3 4 7 1 12 9 0 :=
  (Route.split 3 4 3 4 0 1 3 9 6 3 0 (Route.bc (Route.ab part179)) (Route.bc part115))
private theorem part181 : Route 3 6 7 3 14 7 0 :=
  (Route.bc (Route.split 3 7 2 4 2 1 2 12 0 0 7 (Route.bc (Route.ab part177)) (Route.bc part180)))
private theorem part182 : Route 6 7 7 5 20 0 12 :=
  (Route.split 6 7 3 4 3 2 7 13 0 0 12 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part174)))
private theorem part183 : Route 7 7 11 8 0 24 17 :=
  (Route.split 7 7 5 6 3 5 0 0 12 12 17 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part182)))
private theorem part184 : Route 7 11 14 14 0 37 18 :=
  (Route.split 7 11 7 7 6 8 0 0 20 17 18 (Route.bc part176) (Route.bc part183))
private theorem part185 : Route 7 14 21 27 0 34 24 :=
  (Route.split 7 14 10 11 13 14 0 0 16 18 24 (Route.bc part152) (Route.bc part184))
private theorem part186 : Route 7 14 41 51 0 69 0 :=
  (Route.split 7 14 20 21 24 27 0 0 35 34 0 part153 part185)
private theorem part187 : Route 7 9 10 6 0 24 27 :=
  (Route.split 7 9 5 5 3 3 0 0 12 12 27 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part121)))
private theorem part188 : Route 7 9 20 14 0 45 19 :=
  (Route.split 7 9 10 10 8 6 0 0 21 24 19 part123 part187)
private theorem part189 : Route 5 7 10 5 24 0 13 :=
  (Route.split 5 7 5 5 3 2 11 13 0 0 13 (Route.bc part58) (Route.bc part120))
private theorem part190 : Route 5 7 10 4 26 0 14 :=
  (Route.split 5 7 5 5 2 2 13 13 0 0 14 (Route.bc part120) (Route.bc part120))
private theorem part191 : Route 5 7 20 9 50 0 9 :=
  (Route.split 5 7 10 10 5 4 24 26 0 0 9 part189 part190)
private theorem part192 : Route 7 10 20 18 0 41 18 :=
  (Route.bc (Route.split 7 20 5 5 9 9 0 0 9 9 41 (Route.bc (Route.ab part191)) (Route.bc (Route.ab part191))))
private theorem part193 : Route 7 19 20 32 0 27 37 :=
  (Route.bc (Route.split 7 20 9 10 14 18 0 0 19 18 27 (Route.bc part188) (Route.bc part192)))
private theorem part194 : Route 2 3 8 1 9 1 2 :=
  (Route.split 2 3 4 4 0 1 6 3 0 1 2 part165 part38)
private theorem part195 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part13 part20)
private theorem part196 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part13 part52)
private theorem part197 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part195 part196)
private theorem part198 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part195 part195)
private theorem part199 : Route 2 4 8 1 12 1 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 6 6 1 2 1 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part198))))
private theorem part200 : Route 2 7 8 2 21 0 5 :=
  (Route.bc (Route.split 2 8 3 4 1 1 9 12 2 3 0 (Route.bc part194) (Route.bc part199)))
private theorem part201 : Route 4 7 8 4 19 0 10 :=
  (Route.ab (Route.bc (Route.split 7 8 2 2 2 2 0 0 5 5 19 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part200)))))
private theorem part202 : Route 4 5 7 1 19 10 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 0 4 6 0 0 19 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part65)))))
private theorem part203 : Route 4 5 7 0 20 12 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 0 6 6 0 0 20 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part65)))))
private theorem part204 : Route 5 7 8 1 22 0 19 :=
  (Route.split 5 7 4 4 1 0 10 12 0 0 19 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part203)))
private theorem part205 : Route 7 8 9 5 0 29 18 :=
  (Route.split 7 8 4 5 4 1 0 0 10 19 18 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part204)))
private theorem part206 : Route 6 7 8 6 17 0 15 :=
  (Route.ab (Route.bc (Route.split 7 8 2 4 2 4 0 0 5 10 17 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part201)))))
private theorem part207 : Route 7 8 10 10 0 25 13 :=
  (Route.split 7 8 4 6 4 6 0 0 10 15 13 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part206)))
private theorem part208 : Route 7 8 19 15 0 54 8 :=
  (Route.split 7 8 9 10 5 10 0 0 29 25 8 part205 part207)
private theorem part209 : Route 5 5 7 1 14 18 0 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 0 1 8 10 0 0 14 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part25)))))
private theorem part210 : Route 5 7 9 2 32 0 13 :=
  (Route.split 5 7 4 5 1 1 14 18 0 0 13 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part209)))
private theorem part211 : Route 7 9 13 7 0 31 27 :=
  (Route.split 7 9 5 8 2 5 0 0 13 18 27 (Route.bc (Route.ab part210)) (Route.bc part205))
private theorem part212 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))))
private theorem part213 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part212)) (Route.bc part154))
private theorem part214 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part11)) (Route.bc part154))
private theorem part215 : Route 3 3 10 0 3 17 3 :=
  (Route.split 3 3 5 5 0 0 1 2 9 8 3 part213 part214)
private theorem part216 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part83) (Route.bc part83))
private theorem part217 : Route 3 4 4 0 8 0 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 4 4 3 3 0 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part216))))
private theorem part218 : Route 2 2 3 2 0 1 0 :=
  (Route.bc (Route.split 2 3 1 1 1 1 0 0 0 0 1 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17))))
private theorem part219 : Route 2 3 3 3 0 0 0 :=
  (Route.split 2 3 1 2 1 2 0 0 0 0 0 (Route.bc (Route.ab part17)) (Route.bc part218))
private theorem part220 : Route 3 3 4 3 1 3 0 :=
  (Route.split 3 3 2 2 0 3 1 0 3 0 0 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part219)))
private theorem part221 : Route 3 4 6 3 7 0 3 :=
  (Route.split 3 4 3 3 0 3 6 1 0 0 3 (Route.bc part162) (Route.bc part220))
private theorem part222 : Route 3 4 10 3 15 0 3 :=
  (Route.split 3 4 4 6 0 3 8 7 0 0 3 part217 part221)
private theorem part223 : Route 3 7 10 3 32 0 6 :=
  (Route.bc (Route.split 3 10 3 4 0 3 17 15 3 3 0 (Route.bc (Route.ab part215)) (Route.bc part222)))
private theorem part224 : Route 6 7 10 6 29 0 12 :=
  (Route.ab (Route.bc (Route.split 7 10 3 3 3 3 0 0 6 6 29 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part223)))))
private theorem part225 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part20 part52)
private theorem part226 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part225))))
private theorem part227 : Route 2 4 7 2 9 4 0 :=
  (Route.split 2 4 3 4 1 1 3 6 2 2 0 (Route.bc part38) (Route.bc part226))
private theorem part228 : Route 3 3 4 2 1 3 2 :=
  (Route.split 3 3 2 2 1 1 0 1 2 1 2 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part103)))
private theorem part229 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part83) (Route.bc part8))
private theorem part230 : Route 3 4 4 1 5 2 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 2 3 3 1 2 (Route.bc (Route.ab part229)) (Route.bc (Route.ab part54))))
private theorem part231 : Route 3 4 7 3 8 6 0 :=
  (Route.split 3 4 3 4 2 1 3 5 2 4 0 (Route.bc (Route.ab part228)) (Route.bc part230))
private theorem part232 : Route 4 5 7 5 10 6 0 :=
  (Route.bc (Route.split 4 7 2 3 2 3 4 6 0 0 6 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part231))))
private theorem part233 : Route 4 7 10 6 29 0 5 :=
  (Route.split 4 7 5 5 5 1 10 19 0 0 5 (Route.bc part232) (Route.bc part202))
private theorem part234 : Route 7 7 10 9 0 26 11 :=
  (Route.bc (Route.split 7 10 3 4 3 6 0 0 6 5 26 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part233))))
private theorem part235 : Route 7 10 13 15 0 23 20 :=
  (Route.split 7 10 6 7 6 9 0 0 12 11 20 (Route.bc (Route.ab part224)) (Route.bc part234))
private theorem part236 : Route 7 13 19 22 0 47 16 :=
  (Route.split 7 13 9 10 7 15 0 0 27 20 16 (Route.bc part211) (Route.bc part235))
private theorem part237 : Route 7 19 21 37 0 24 32 :=
  (Route.split 7 19 8 13 15 22 0 0 8 16 32 (Route.bc part208) (Route.bc part236))
private theorem part238 : Route 7 19 41 69 0 51 0 :=
  (Route.split 7 19 20 21 32 37 0 0 27 24 0 part193 part237)
private theorem part239 : Route 7 33 41 120 0 0 0 :=
  (Route.bc (Route.split 7 41 14 19 51 69 0 0 0 0 0 (Route.bc part186) (Route.bc part238)))
theorem route_7_33_41 : Route 7 33 41 120 0 0 0 := part239
private theorem part240 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part129)
private theorem part241 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part240) (Route.bc part2)))
private theorem part242 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part241))
private theorem part243 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 0 0 2 1 2 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part242)))))
private theorem part244 : Route 3 3 4 1 0 7 2 :=
  (Route.split 3 3 2 2 0 1 0 0 4 3 2 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part243)))
private theorem part245 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part11)))
private theorem part246 : Route 3 3 8 1 1 14 2 :=
  (Route.split 3 3 4 4 1 0 0 1 7 7 2 part244 part245)
private theorem part247 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part85)))
private theorem part248 : Route 3 4 8 1 13 1 5 :=
  (Route.split 3 4 4 4 0 1 8 5 0 1 5 part217 part247)
private theorem part249 : Route 3 7 8 2 27 0 7 :=
  (Route.bc (Route.split 3 8 3 4 1 1 14 13 2 5 0 (Route.bc (Route.ab part246)) (Route.bc part248)))
private theorem part250 : Route 6 7 8 4 25 0 14 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 2 2 0 0 7 7 25 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part249)))))
private theorem part251 : Route 7 8 11 7 0 26 22 :=
  (Route.split 7 8 5 6 3 4 0 0 12 14 22 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part250)))
private theorem part252 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part2)) (Route.bc part96))
private theorem part253 : Route 1 3 4 1 4 1 0 :=
  (Route.split 1 3 2 2 1 0 2 2 0 1 0 (Route.bc part17) (Route.bc part96))
private theorem part254 : Route 1 3 7 1 8 2 0 :=
  (Route.split 1 3 3 4 0 1 4 4 1 1 0 part252 part253)
private theorem part255 : Route 2 3 7 1 8 6 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 1 4 2 0 0 8 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part254)))))
private theorem part256 : Route 2 3 7 0 9 8 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 4 4 0 0 9 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6)))))
private theorem part257 : Route 3 4 7 1 14 8 0 :=
  (Route.bc (Route.split 3 7 2 2 1 0 6 8 0 0 8 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part256))))
private theorem part258 : Route 3 3 7 1 8 10 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 2 0 1 4 6 0 0 8 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part255)))))
private theorem part259 : Route 3 5 7 2 16 7 0 :=
  (Route.bc (Route.split 3 7 2 3 1 1 6 10 0 0 7 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part258))))
private theorem part260 : Route 3 7 9 3 30 0 6 :=
  (Route.split 3 7 4 5 1 2 14 16 0 0 6 (Route.bc part257) (Route.bc part259))
private theorem part261 : Route 3 3 9 1 1 16 2 :=
  (Route.split 3 3 4 5 1 0 0 1 7 9 2 part244 part213)
private theorem part262 : Route 3 4 9 1 15 1 5 :=
  (Route.split 3 4 4 5 0 1 8 7 0 1 5 part217 part87)
private theorem part263 : Route 3 7 9 2 31 0 7 :=
  (Route.bc (Route.split 3 9 3 4 1 1 16 15 2 5 0 (Route.bc (Route.ab part261)) (Route.bc part262)))
private theorem part264 : Route 6 7 9 5 28 0 13 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 3 2 0 0 6 7 28 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part263)))))
private theorem part265 : Route 7 9 11 8 0 25 25 :=
  (Route.split 7 9 5 6 3 5 0 0 12 13 25 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part264)))
private theorem part266 : Route 7 11 17 15 0 47 18 :=
  (Route.split 7 11 8 9 7 8 0 0 22 25 18 (Route.bc part251) (Route.bc part265))
private theorem part267 : Route 7 17 21 31 0 31 31 :=
  (Route.split 7 17 10 11 16 15 0 0 13 18 31 (Route.bc part124) (Route.bc part266))
private theorem part268 : Route 7 21 34 62 0 62 0 :=
  (Route.split 7 21 17 17 31 31 0 0 31 31 0 (Route.bc part267) (Route.bc part267))
private theorem part269 : Route 7 34 42 124 0 0 0 :=
  (Route.split 7 34 21 21 62 62 0 0 0 0 0 (Route.bc part268) (Route.bc part268))
theorem route_7_34_42 : Route 7 34 42 124 0 0 0 := part269
private theorem part270 : Route 5 7 17 6 56 0 9 :=
  (Route.split 5 7 8 9 3 3 26 30 0 0 9 part30 part121)
private theorem part271 : Route 7 10 17 12 0 50 18 :=
  (Route.bc (Route.split 7 17 5 5 6 6 0 0 9 9 50 (Route.bc (Route.ab part270)) (Route.bc (Route.ab part270))))
private theorem part272 : Route 5 7 10 4 32 0 11 :=
  (Route.split 5 7 5 5 2 2 16 16 0 0 11 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part120)))
private theorem part273 : Route 6 7 10 7 29 0 10 :=
  (Route.split 6 7 3 7 2 5 9 20 0 0 10 (Route.bc (Route.ab part164)) part182)
private theorem part274 : Route 7 10 11 11 0 21 25 :=
  (Route.split 7 10 5 6 4 7 0 0 11 10 25 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part273)))
private theorem part275 : Route 7 11 17 17 0 45 15 :=
  (Route.split 7 11 7 10 6 11 0 0 20 25 15 (Route.bc part176) (Route.bc part274))
private theorem part276 : Route 7 17 21 29 0 33 33 :=
  (Route.split 7 17 10 11 12 17 0 0 18 15 33 (Route.bc part271) (Route.bc part275))
private theorem part277 : Route 5 7 18 7 58 0 8 :=
  (Route.split 5 7 8 10 3 4 26 32 0 0 8 part30 part272)
private theorem part278 : Route 7 10 18 14 0 51 16 :=
  (Route.bc (Route.split 7 18 5 5 7 7 0 0 8 8 51 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part277))))
private theorem part279 : Route 5 7 11 4 36 0 11 :=
  (Route.split 5 7 5 6 2 2 16 20 0 0 11 (Route.bc (Route.ab part120)) (Route.bc part145))
private theorem part280 : Route 6 7 11 7 33 0 10 :=
  (Route.split 6 7 4 7 2 5 13 20 0 0 10 (Route.bc (Route.ab part174)) part182)
private theorem part281 : Route 7 11 11 11 0 21 29 :=
  (Route.split 7 11 5 6 4 7 0 0 11 10 29 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part280)))
private theorem part282 : Route 7 11 18 19 0 46 13 :=
  (Route.split 7 11 7 11 8 11 0 0 17 29 13 (Route.bc part183) (Route.bc part281))
private theorem part283 : Route 7 18 21 33 0 29 32 :=
  (Route.split 7 18 10 11 14 19 0 0 16 13 32 (Route.bc part278) (Route.bc part282))
private theorem part284 : Route 7 21 35 62 0 65 0 :=
  (Route.split 7 21 17 18 29 33 0 0 33 32 0 (Route.bc part276) (Route.bc part283))
private theorem part285 : Route 3 4 8 2 2 10 3 :=
  (Route.split 3 4 4 4 1 1 1 1 5 5 3 (Route.bc part166) (Route.bc part166))
private theorem part286 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part20) (Route.bc (Route.ab part52)))
private theorem part287 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 1 0 3 5 0 0 2 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part68)))
private theorem part288 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part20) (Route.ab (Route.bc part20)))
private theorem part289 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part288) (Route.bc (Route.ab part68)))
private theorem part290 : Route 2 4 8 1 16 1 2 :=
  (Route.split 2 4 4 4 1 0 8 8 0 1 2 part287 part289)
private theorem part291 : Route 4 4 8 2 2 15 4 :=
  (Route.bc (Route.split 4 8 2 2 1 1 1 1 2 2 15 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part290))))
private theorem part292 : Route 4 7 8 4 25 0 7 :=
  (Route.bc (Route.split 4 8 3 4 2 2 10 15 3 4 0 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part291))))
private theorem part293 : Route 7 7 8 6 0 23 14 :=
  (Route.bc (Route.split 7 8 3 4 2 4 0 0 7 7 23 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part292))))
private theorem part294 : Route 7 8 12 9 0 26 20 :=
  (Route.split 7 8 5 7 3 6 0 0 12 14 20 (Route.bc (Route.ab part30)) (Route.bc part293))
private theorem part295 : Route 3 7 7 2 18 0 9 :=
  (Route.split 3 7 2 5 1 1 4 14 0 0 9 (Route.bc (Route.ab part72)) (Route.bc part25))
private theorem part296 : Route 6 7 7 4 16 0 18 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 2 2 0 0 9 9 16 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part295)))))
private theorem part297 : Route 7 7 9 6 0 27 14 :=
  (Route.split 7 7 3 6 2 4 0 0 9 18 14 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part296)))
private theorem part298 : Route 7 9 12 9 0 26 24 :=
  (Route.split 7 9 5 7 3 6 0 0 12 14 24 (Route.bc (Route.ab part121)) (Route.bc part297))
private theorem part299 : Route 7 12 17 18 0 44 17 :=
  (Route.split 7 12 8 9 9 9 0 0 20 24 17 (Route.bc part294) (Route.bc part298))
private theorem part300 : Route 7 17 22 30 0 35 32 :=
  (Route.split 7 17 10 12 12 18 0 0 18 17 32 (Route.bc part271) (Route.bc part299))
private theorem part301 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc part213) (Route.bc part213))
private theorem part302 : Route 3 3 5 1 1 8 2 :=
  (Route.split 3 3 2 3 1 0 0 1 3 5 2 (Route.bc (Route.ab part243)) (Route.bc part154))
private theorem part303 : Route 3 5 6 1 2 5 8 :=
  (Route.split 3 5 3 3 0 1 1 1 3 2 8 (Route.bc part213) (Route.bc part302))
private theorem part304 : Route 3 6 10 1 4 17 5 :=
  (Route.split 3 6 5 5 0 1 2 2 9 8 5 (Route.bc part301) (Route.bc part303))
private theorem part305 : Route 2 5 6 1 3 5 3 :=
  (Route.split 2 5 2 4 0 1 1 2 2 3 3 (Route.bc part22) (Route.bc part100))
private theorem part306 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part10)) (Route.bc part18))
private theorem part307 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part83) part306)
private theorem part308 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part83) part161)
private theorem part309 : Route 2 5 6 1 0 5 4 :=
  (Route.split 2 5 3 3 1 0 0 0 2 3 4 (Route.bc part307) (Route.bc part308))
private theorem part310 : Route 2 6 10 2 3 7 4 :=
  (Route.split 2 6 5 5 1 1 3 0 3 4 4 (Route.bc part305) (Route.bc part309))
private theorem part311 : Route 4 6 10 4 1 14 8 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 2 2 7 7 4 4 1 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part310)))))
private theorem part312 : Route 6 7 10 5 31 0 13 :=
  (Route.bc (Route.split 6 10 3 4 1 4 17 14 5 8 0 (Route.bc (Route.ab part304)) (Route.bc (Route.ab part311))))
private theorem part313 : Route 7 10 11 9 0 24 27 :=
  (Route.split 7 10 5 6 4 5 0 0 11 13 27 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part312)))
private theorem part314 : Route 7 11 18 16 0 49 17 :=
  (Route.split 7 11 8 10 7 9 0 0 22 27 17 (Route.bc part251) (Route.bc part313))
private theorem part315 : Route 7 18 22 35 0 30 30 :=
  (Route.split 7 18 11 11 16 19 0 0 17 13 30 (Route.bc part314) (Route.bc part282))
private theorem part316 : Route 7 22 35 65 0 62 0 :=
  (Route.split 7 22 17 18 30 35 0 0 32 30 0 (Route.bc part300) (Route.bc part315))
private theorem part317 : Route 7 35 43 127 0 0 0 :=
  (Route.split 7 35 21 22 62 65 0 0 0 0 0 (Route.bc part284) (Route.bc part316))
theorem route_7_35_43 : Route 7 35 43 127 0 0 0 := part317
private theorem part318 : Route 5 7 9 4 29 0 11 :=
  (Route.split 5 7 4 5 2 2 13 16 0 0 11 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part120)))
private theorem part319 : Route 7 9 11 9 0 24 24 :=
  (Route.split 7 9 5 6 4 5 0 0 11 13 24 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part264)))
private theorem part320 : Route 7 11 18 17 0 49 16 :=
  (Route.split 7 11 9 9 9 8 0 0 24 25 16 (Route.bc part319) (Route.bc part265))
private theorem part321 : Route 7 11 36 33 0 98 0 :=
  (Route.split 7 11 18 18 16 17 0 0 49 49 0 part314 part320)
private theorem part322 : Route 7 22 36 66 0 65 0 :=
  (Route.bc (Route.split 7 36 11 11 33 33 0 0 0 0 65 (Route.bc part321) (Route.bc part321)))
private theorem part323 : Route 7 9 22 15 0 50 18 :=
  (Route.split 7 9 10 12 6 9 0 0 24 26 18 part187 part298)
private theorem part324 : Route 2 2 7 0 6 8 0 :=
  (Route.ab (Route.bc (Route.split 2 7 1 1 0 0 4 4 0 0 6 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))))
private theorem part325 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part97)))
private theorem part326 : Route 2 3 7 1 9 5 0 :=
  (Route.split 2 3 3 4 0 1 5 4 2 3 0 (Route.bc part325) part71)
private theorem part327 : Route 2 5 7 1 17 5 0 :=
  (Route.bc (Route.split 2 7 2 3 0 1 8 9 0 0 5 (Route.bc (Route.ab part324)) (Route.bc part326)))
private theorem part328 : Route 5 7 7 3 18 0 15 :=
  (Route.split 5 7 2 5 1 2 5 13 0 0 15 (Route.bc (Route.ab part327)) (Route.bc part120))
private theorem part329 : Route 5 7 12 5 31 0 13 :=
  (Route.split 5 7 5 7 2 3 13 18 0 0 13 (Route.bc part120) part328)
private theorem part330 : Route 5 7 22 10 55 0 8 :=
  (Route.split 5 7 10 12 5 5 24 31 0 0 8 part189 part329)
private theorem part331 : Route 7 10 22 20 0 45 16 :=
  (Route.bc (Route.split 7 22 5 5 10 10 0 0 8 8 45 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part330))))
private theorem part332 : Route 7 19 22 35 0 30 34 :=
  (Route.bc (Route.split 7 22 9 10 15 20 0 0 18 16 30 (Route.bc part323) (Route.bc part331)))
private theorem part333 : Route 7 22 36 65 0 66 0 :=
  (Route.split 7 22 17 19 30 35 0 0 32 34 0 (Route.bc part300) (Route.bc part332))
private theorem part334 : Route 7 36 44 131 0 0 0 :=
  (Route.split 7 36 22 22 66 65 0 0 0 0 0 (Route.bc part322) (Route.bc part333))
theorem route_7_36_44 : Route 7 36 44 131 0 0 0 := part334
private theorem part335 : Route 7 8 10 6 0 24 23 :=
  (Route.split 7 8 5 5 3 3 0 0 12 12 23 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30)))
private theorem part336 : Route 7 8 22 15 0 50 14 :=
  (Route.split 7 8 10 12 6 9 0 0 24 26 14 part335 part294)
private theorem part337 : Route 7 8 8 5 0 19 24 :=
  (Route.split 7 8 3 5 2 3 0 0 7 12 24 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part30)))
private theorem part338 : Route 7 8 13 8 0 31 21 :=
  (Route.split 7 8 5 8 3 5 0 0 12 19 21 (Route.bc (Route.ab part30)) part337)
private theorem part339 : Route 7 8 23 14 0 55 15 :=
  (Route.split 7 8 10 13 6 8 0 0 24 31 15 part335 part338)
private theorem part340 : Route 7 8 45 29 0 105 0 :=
  (Route.split 7 8 22 23 15 14 0 0 50 55 0 part336 part339)
private theorem part341 : Route 7 7 10 6 0 24 19 :=
  (Route.split 7 7 5 5 3 3 0 0 12 12 19 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part147)))
private theorem part342 : Route 7 7 21 14 0 48 11 :=
  (Route.split 7 7 10 11 6 8 0 0 24 24 11 part341 part183)
private theorem part343 : Route 7 14 21 28 0 34 22 :=
  (Route.bc (Route.split 7 21 7 7 14 14 0 0 11 11 34 (Route.bc part342) (Route.bc part342)))
private theorem part344 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part178)))
private theorem part345 : Route 3 3 7 0 9 12 0 :=
  (Route.split 3 3 3 4 0 0 3 6 6 6 0 (Route.bc (Route.ab part344)) part162)
private theorem part346 : Route 3 4 7 0 16 9 0 :=
  (Route.bc (Route.split 3 7 2 2 0 0 8 8 0 0 9 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part256))))
private theorem part347 : Route 3 7 7 0 28 0 9 :=
  (Route.split 3 7 3 4 0 0 12 16 0 0 9 (Route.bc (Route.ab part345)) (Route.bc part346))
private theorem part348 : Route 3 7 8 3 24 0 6 :=
  (Route.split 3 7 4 4 0 3 16 8 0 0 6 (Route.bc part346) (Route.bc part231))
private theorem part349 : Route 3 7 15 3 52 0 6 :=
  (Route.split 3 7 7 8 0 3 28 24 0 0 6 part347 part348)
private theorem part350 : Route 6 7 15 6 49 0 12 :=
  (Route.ab (Route.bc (Route.split 7 15 3 3 3 3 0 0 6 6 49 (Route.bc (Route.ab part349)) (Route.bc (Route.ab part349)))))
private theorem part351 : Route 7 11 15 11 0 44 22 :=
  (Route.bc (Route.split 7 15 5 6 5 6 0 0 10 12 44 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part350))))
private theorem part352 : Route 7 15 21 24 0 38 31 :=
  (Route.split 7 15 10 11 13 11 0 0 16 22 31 (Route.bc part92) (Route.bc part351))
private theorem part353 : Route 7 21 29 52 0 53 10 :=
  (Route.split 7 21 14 15 28 24 0 0 22 31 10 (Route.bc part343) (Route.bc part352))
private theorem part354 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part154 part39)
private theorem part355 : Route 3 4 7 2 14 1 2 :=
  (Route.split 3 4 3 4 1 1 5 9 1 0 2 (Route.bc (Route.ab part86)) part115)
private theorem part356 : Route 3 7 7 3 20 0 6 :=
  (Route.bc (Route.split 3 7 3 4 1 2 6 14 4 2 0 (Route.bc (Route.ab part354)) (Route.bc part355)))
private theorem part357 : Route 3 7 14 3 48 0 6 :=
  (Route.split 3 7 7 7 3 0 20 28 0 0 6 part356 part347)
private theorem part358 : Route 6 7 14 6 45 0 12 :=
  (Route.ab (Route.bc (Route.split 7 14 3 3 3 3 0 0 6 6 45 (Route.bc (Route.ab part357)) (Route.bc (Route.ab part357)))))
private theorem part359 : Route 7 12 14 12 0 39 24 :=
  (Route.bc (Route.split 7 14 6 6 6 6 0 0 12 12 39 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part358))))
private theorem part360 : Route 7 14 24 24 0 48 27 :=
  (Route.split 7 14 12 12 12 12 0 0 24 24 27 (Route.bc part359) (Route.bc part359))
private theorem part361 : Route 5 7 15 6 48 0 9 :=
  (Route.split 5 7 7 8 3 3 22 26 0 0 9 part147 part30)
private theorem part362 : Route 7 10 15 12 0 42 18 :=
  (Route.bc (Route.split 7 15 5 5 6 6 0 0 9 9 42 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part361))))
private theorem part363 : Route 2 3 7 0 12 6 0 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 3 3 0 0 12 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63)))))
private theorem part364 : Route 3 4 7 0 12 12 0 :=
  (Route.bc (Route.split 3 7 2 2 0 0 6 6 0 0 12 (Route.bc (Route.ab part363)) (Route.bc (Route.ab part363))))
private theorem part365 : Route 2 4 7 0 12 8 0 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 0 0 8 (Route.bc part324) (Route.bc part324)))
private theorem part366 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part97) (Route.bc part8))
private theorem part367 : Route 2 4 4 1 6 0 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 3 3 1 2 0 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part195))))
private theorem part368 : Route 2 4 7 1 11 6 0 :=
  (Route.split 2 4 3 4 0 1 5 6 3 3 0 (Route.bc part366) (Route.bc part367))
private theorem part369 : Route 4 4 7 1 11 14 0 :=
  (Route.ab (Route.bc (Route.split 4 7 2 2 0 1 8 6 0 0 11 (Route.bc (Route.ab part365)) (Route.bc (Route.ab part368)))))
private theorem part370 : Route 4 7 7 1 26 0 11 :=
  (Route.split 4 7 3 4 0 1 12 14 0 0 11 (Route.bc (Route.ab part364)) (Route.bc (Route.ab part369)))
private theorem part371 : Route 2 7 8 2 25 0 4 :=
  (Route.bc (Route.split 2 8 3 4 1 1 9 16 2 2 0 (Route.bc part194) (Route.bc part290)))
private theorem part372 : Route 4 7 8 4 23 0 8 :=
  (Route.ab (Route.bc (Route.split 7 8 2 2 2 2 0 0 4 4 23 (Route.bc (Route.ab part371)) (Route.bc (Route.ab part371)))))
private theorem part373 : Route 4 7 15 5 49 0 7 :=
  (Route.split 4 7 7 8 1 4 26 23 0 0 7 part370 part372)
private theorem part374 : Route 7 9 15 11 0 43 16 :=
  (Route.bc (Route.split 7 15 4 5 5 6 0 0 7 9 43 (Route.bc (Route.ab part373)) (Route.bc (Route.ab part361))))
private theorem part375 : Route 7 14 15 17 0 37 25 :=
  (Route.bc (Route.split 7 15 5 9 6 11 0 0 9 16 37 (Route.bc (Route.ab part361)) (Route.bc part374)))
private theorem part376 : Route 7 15 24 29 0 43 25 :=
  (Route.split 7 15 10 14 12 17 0 0 18 25 25 (Route.bc part362) (Route.bc part375))
private theorem part377 : Route 7 24 29 53 0 52 19 :=
  (Route.split 7 24 14 15 24 29 0 0 27 25 19 (Route.bc part360) (Route.bc part376))
private theorem part378 : Route 7 29 45 105 0 29 0 :=
  (Route.split 7 29 21 24 52 53 0 0 10 19 0 (Route.bc part353) (Route.bc part377))
private theorem part379 : Route 7 37 45 134 0 0 0 :=
  (Route.bc (Route.split 7 45 8 29 29 105 0 0 0 0 0 (Route.bc part340) (Route.bc part378)))
theorem route_7_37_45 : Route 7 37 45 134 0 0 0 := part379

end RectangularH3.SplitRoute26
