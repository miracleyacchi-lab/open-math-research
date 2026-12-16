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
private theorem part5 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part3 part4)
private theorem part6 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part7 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part8 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part7)
private theorem part9 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part8) (Route.bc part1))
private theorem part10 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part9)
private theorem part11 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part10))))
private theorem part12 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part3 part11)
private theorem part13 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 0 1 1 0 3 4 1 part5 part12)
private theorem part14 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part15 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14))))
private theorem part16 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part15))))
private theorem part17 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))
private theorem part18 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part14) (Route.bc part14)))
private theorem part19 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part14) (Route.bc part18))
private theorem part20 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part19)) (Route.bc (Route.ab (Route.bc part19))))))
private theorem part21 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part16)) part20)
private theorem part22 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part17 part21)
private theorem part23 : Route 2 5 9 1 22 1 3 :=
  (Route.bc (Route.split 2 9 2 3 1 0 7 15 1 2 1 (Route.bc (Route.ab part13)) (Route.bc part22)))
private theorem part24 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part4)
private theorem part25 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part3 part24)
private theorem part26 : Route 2 2 9 0 2 7 2 :=
  (Route.split 2 2 4 5 0 0 1 1 3 4 2 part5 part25)
private theorem part27 : Route 2 4 9 1 14 1 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 7 7 1 2 1 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part26))))
private theorem part28 : Route 2 6 9 1 21 1 5 :=
  (Route.bc (Route.split 2 9 2 4 0 1 7 14 2 3 1 (Route.bc (Route.ab part26)) (Route.bc part27)))
private theorem part29 : Route 2 9 11 2 43 8 0 :=
  (Route.split 2 9 5 6 1 1 22 21 3 5 0 (Route.bc part23) (Route.bc part28))
private theorem part30 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part3 part3)
private theorem part31 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part30 part25)
private theorem part32 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part33 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part32) (Route.bc part32))
private theorem part34 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part6)) (Route.bc part32))
private theorem part35 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part32) part34)
private theorem part36 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part33 part35)
private theorem part37 : Route 2 5 9 0 20 1 5 :=
  (Route.bc (Route.split 2 9 2 3 0 0 8 12 2 3 1 (Route.bc (Route.ab part31)) (Route.bc part36)))
private theorem part38 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part10)) (Route.bc part32))
private theorem part39 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part32) part38)
private theorem part40 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 part33 part39)
private theorem part41 : Route 2 6 9 1 24 0 5 :=
  (Route.bc (Route.split 2 9 3 3 1 0 12 12 2 3 0 (Route.bc part40) (Route.bc part36)))
private theorem part42 : Route 2 9 11 1 44 10 0 :=
  (Route.split 2 9 5 6 0 1 20 24 5 5 0 (Route.bc part37) (Route.bc part41))
private theorem part43 : Route 4 9 11 3 42 18 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 2 1 8 10 0 0 42 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part42)))))
private theorem part44 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part6)
private theorem part45 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part44))))
private theorem part46 : Route 2 2 10 0 1 9 2 :=
  (Route.split 2 2 5 5 0 0 1 0 4 5 2 part25 part45)
private theorem part47 : Route 2 4 10 0 2 9 4 :=
  (Route.bc (Route.split 2 10 2 2 0 0 1 1 2 2 9 (Route.bc part46) (Route.bc part46)))
private theorem part48 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))
private theorem part49 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 1 0 0 1 0 1 1 (Route.bc (Route.ab part9)) part4)
private theorem part50 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part16)) (Route.bc part49))
private theorem part51 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part50)))
private theorem part52 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part33)) part51)
private theorem part53 : Route 3 4 10 1 1 13 5 :=
  (Route.split 3 4 4 6 0 1 0 1 6 7 5 part48 part52)
private theorem part54 : Route 4 5 10 1 22 1 9 :=
  (Route.bc (Route.split 4 10 2 3 0 1 9 13 4 5 1 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part53))))
private theorem part55 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part14)) (Route.bc part15))
private theorem part56 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part15) part55)
private theorem part57 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part18) part19)
private theorem part58 : Route 1 5 6 0 15 3 0 :=
  (Route.split 1 5 3 3 0 0 10 5 1 2 0 (Route.bc part56) (Route.bc part57))
private theorem part59 : Route 1 6 10 0 30 0 3 :=
  (Route.split 1 6 5 5 0 0 15 15 0 0 3 (Route.bc part58) (Route.bc part58))
private theorem part60 : Route 2 6 10 0 30 0 6 :=
  (Route.ab (Route.bc (Route.split 6 10 1 1 0 0 0 0 3 3 30 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part59)))))
private theorem part61 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 5 5 1 0 6 6 0 1 2 part39 part35)
private theorem part62 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part56)))))
private theorem part63 : Route 2 3 10 0 17 2 2 :=
  (Route.split 2 3 5 5 0 0 7 10 2 0 2 part21 part62)
private theorem part64 : Route 2 6 10 1 29 1 4 :=
  (Route.bc (Route.split 2 10 3 3 1 0 12 17 2 2 1 (Route.bc part61) (Route.bc part63)))
private theorem part65 : Route 4 6 10 1 29 1 10 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 0 1 0 1 6 4 29 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part64)))))
private theorem part66 : Route 4 10 11 2 51 19 0 :=
  (Route.split 4 10 5 6 1 1 22 29 9 10 0 (Route.bc part54) (Route.bc part65))
private theorem part67 : Route 4 11 19 5 93 0 16 :=
  (Route.split 4 11 9 10 3 2 42 51 0 0 16 (Route.bc part43) (Route.bc part66))
private theorem part68 : Route 8 11 19 10 88 0 32 :=
  (Route.ab (Route.bc (Route.split 11 19 4 4 5 5 0 0 16 16 88 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part67)))))
private theorem part69 : Route 2 5 9 1 20 0 4 :=
  (Route.bc (Route.split 2 9 2 3 0 1 8 12 2 2 0 (Route.bc (Route.ab part31)) (Route.bc part40)))
private theorem part70 : Route 4 5 9 2 19 0 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 0 0 4 4 19 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part69)))))
private theorem part71 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6))))
private theorem part72 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part71) (Route.bc part71))
private theorem part73 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part71) (Route.bc part32))
private theorem part74 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part72 part73)
private theorem part75 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19)))))
private theorem part76 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part34)))
private theorem part77 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34)))
private theorem part78 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 1 2 7 6 3 part76 part77)
private theorem part79 : Route 3 5 8 0 19 3 6 :=
  (Route.bc (Route.split 3 8 2 3 0 0 6 13 3 3 3 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part78))))
private theorem part80 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part3)) part32)
private theorem part81 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part80) (Route.bc part80)))
private theorem part82 : Route 2 5 6 0 15 0 5 :=
  (Route.split 2 5 2 4 0 0 5 10 0 0 5 (Route.bc part80) (Route.bc part81))
private theorem part83 : Route 4 5 6 0 15 0 10 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 0 0 5 5 15 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part82)))))
private theorem part84 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part24 part11)
private theorem part85 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 2 4 0 1 4 5 0 1 1 (Route.bc (Route.ab part16)) part50)
private theorem part86 : Route 2 5 6 2 13 0 2 :=
  (Route.bc (Route.split 2 6 2 3 1 1 4 9 1 1 0 (Route.bc (Route.ab part84)) (Route.bc part85)))
private theorem part87 : Route 4 5 6 2 13 0 7 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 2 0 0 5 2 13 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part86)))))
private theorem part88 : Route 5 6 8 2 0 17 13 :=
  (Route.split 5 6 4 4 0 2 0 0 10 7 13 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part87)))
private theorem part89 : Route 5 8 9 2 3 19 17 :=
  (Route.split 5 8 3 6 0 2 3 0 6 13 17 (Route.bc (Route.ab part79)) (Route.bc part88))
private theorem part90 : Route 5 9 12 4 3 25 17 :=
  (Route.split 5 9 4 8 2 2 0 3 8 17 17 (Route.bc (Route.ab part70)) (Route.bc part89))
private theorem part91 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part5) (Route.bc part5)))
private theorem part92 : Route 4 4 5 1 8 8 1 :=
  (Route.split 4 4 2 3 0 1 3 5 4 4 1 (Route.bc (Route.ab part91)) (Route.bc (Route.ab (Route.bc part51))))
private theorem part93 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part81) (Route.bc part81))
private theorem part94 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part4) (Route.bc part4))
private theorem part95 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part11) (Route.bc part32))
private theorem part96 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 4 3 1 2 1 (Route.bc (Route.ab part94)) (Route.bc part95))
private theorem part97 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part14)
private theorem part98 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part97))))
private theorem part99 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part98))))
private theorem part100 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part99))))
private theorem part101 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 1 0 7 12 1 0 3 (Route.bc part96) (Route.bc part100))
private theorem part102 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part101)))))
private theorem part103 : Route 4 5 12 2 27 2 7 :=
  (Route.split 4 5 4 8 1 1 8 19 1 1 7 (Route.bc part92) part102)
private theorem part104 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part71 part5)
private theorem part105 : Route 2 2 12 0 1 11 2 :=
  (Route.split 2 2 5 7 0 0 0 1 5 6 2 part45 part104)
private theorem part106 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part2)))
private theorem part107 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part3 part106)
private theorem part108 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 0 1 1 0 2 3 1 part24 part107)
private theorem part109 : Route 2 2 12 1 1 10 1 :=
  (Route.split 2 2 5 7 0 1 0 1 5 5 1 part45 part108)
private theorem part110 : Route 2 4 12 1 2 10 3 :=
  (Route.bc (Route.split 2 12 2 2 1 0 1 1 1 2 10 (Route.bc part109) (Route.bc part105)))
private theorem part111 : Route 2 6 12 1 3 10 5 :=
  (Route.bc (Route.split 2 12 2 4 0 1 1 2 2 3 10 (Route.bc part105) (Route.bc part110)))
private theorem part112 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part32) part33)
private theorem part113 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part55)))))
private theorem part114 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 6 3 0 2 2 part113 part20)
private theorem part115 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part114))))
private theorem part116 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part112)) (Route.bc part115))
private theorem part117 : Route 3 6 12 0 4 18 8 :=
  (Route.split 3 6 6 6 0 0 2 2 9 9 8 (Route.bc part116) (Route.bc part116))
private theorem part118 : Route 5 6 12 1 3 28 13 :=
  (Route.ab (Route.bc (Route.split 6 12 2 3 1 0 10 18 5 8 3 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part117)))))
private theorem part119 : Route 5 10 12 3 5 26 20 :=
  (Route.bc (Route.split 5 12 4 6 2 1 2 3 7 13 26 (Route.bc (Route.ab part103)) (Route.bc part118)))
private theorem part120 : Route 5 12 19 7 8 37 22 :=
  (Route.split 5 12 9 10 4 3 3 5 17 20 22 (Route.bc part90) (Route.bc part119))
private theorem part121 : Route 3 4 6 0 0 9 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 0 3 3 9 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part112))))
private theorem part122 : Route 3 4 12 1 1 16 5 :=
  (Route.split 3 4 6 6 0 1 0 1 9 7 5 part121 part52)
private theorem part123 : Route 3 8 12 2 2 15 10 :=
  (Route.bc (Route.split 3 12 4 4 1 1 1 1 5 5 15 (Route.bc part122) (Route.bc part122)))
private theorem part124 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part20))))
private theorem part125 : Route 3 3 6 0 4 8 3 :=
  (Route.split 3 3 3 3 0 0 2 2 4 4 3 (Route.bc part124) (Route.bc part124))
private theorem part126 : Route 3 6 7 1 5 8 7 :=
  (Route.split 3 6 3 4 0 1 4 1 3 5 7 (Route.bc part125) (Route.bc part52))
private theorem part127 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part34 part33)
private theorem part128 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part127))))
private theorem part129 : Route 3 6 7 0 3 9 9 :=
  (Route.bc (Route.split 3 7 2 4 0 0 1 2 3 6 9 (Route.bc (Route.ab part127)) (Route.bc part128)))
private theorem part130 : Route 3 7 12 1 8 16 8 :=
  (Route.split 3 7 6 6 1 0 5 3 7 9 8 (Route.bc part126) (Route.bc part129))
private theorem part131 : Route 3 11 12 2 9 15 13 :=
  (Route.bc (Route.split 3 12 4 7 1 1 1 8 5 8 15 (Route.bc part122) (Route.bc part130)))
private theorem part132 : Route 3 12 19 4 11 23 13 :=
  (Route.split 3 12 8 11 2 2 2 9 10 13 13 (Route.bc part123) (Route.bc part131))
private theorem part133 : Route 6 12 19 8 7 46 26 :=
  (Route.ab (Route.bc (Route.split 12 19 3 3 4 4 23 23 13 13 7 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part132)))))
private theorem part134 : Route 11 12 19 15 0 83 48 :=
  (Route.ab (Route.bc (Route.split 12 19 5 6 7 8 37 46 22 26 0 (Route.bc (Route.ab part120)) (Route.bc (Route.ab part133)))))
private theorem part135 : Route 11 19 20 25 0 80 73 :=
  (Route.split 11 19 8 12 10 15 0 0 32 48 73 (Route.bc (Route.ab part68)) (Route.bc part134))
private theorem part136 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part24 part71)
private theorem part137 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part136) (Route.bc part136)))
private theorem part138 : Route 4 5 6 0 14 2 9 :=
  (Route.bc (Route.split 4 6 2 3 0 0 5 9 4 5 2 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part115))))
private theorem part139 : Route 4 5 10 1 22 3 8 :=
  (Route.split 4 5 4 6 1 0 8 14 1 2 8 (Route.bc part92) part138)
private theorem part140 : Route 5 8 10 2 4 21 17 :=
  (Route.bc (Route.split 5 10 4 4 1 1 1 3 9 8 21 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part139))))
private theorem part141 : Route 5 10 20 5 9 43 18 :=
  (Route.split 5 10 8 12 2 3 4 5 17 26 18 (Route.bc part140) part119)
private theorem part142 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 5 5 1 0 0 1 4 4 1 part12 part25)
private theorem part143 : Route 2 4 10 1 2 8 3 :=
  (Route.bc (Route.split 2 10 2 2 0 1 1 1 2 1 8 (Route.bc part46) (Route.bc part142)))
private theorem part144 : Route 2 6 10 1 3 8 5 :=
  (Route.bc (Route.split 2 10 2 4 0 1 1 2 2 3 8 (Route.bc part46) (Route.bc part143)))
private theorem part145 : Route 3 6 10 1 3 14 7 :=
  (Route.split 3 6 4 6 1 0 1 2 5 9 7 (Route.bc part52) (Route.bc part116))
private theorem part146 : Route 5 6 10 2 2 22 12 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 1 1 8 14 5 7 2 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part145)))))
private theorem part147 : Route 5 10 12 4 4 24 20 :=
  (Route.split 5 10 6 6 2 2 2 2 12 12 20 (Route.bc part146) (Route.bc part146))
private theorem part148 : Route 5 12 20 8 8 40 20 :=
  (Route.split 5 12 10 10 4 4 4 4 20 20 20 (Route.bc part147) (Route.bc part147))
private theorem part149 : Route 5 20 22 13 17 38 35 :=
  (Route.split 5 20 10 12 5 8 9 8 18 20 35 (Route.bc part141) (Route.bc part148))
private theorem part150 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part24) (Route.bc (Route.ab part16)))
private theorem part151 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part150)) (Route.bc part51))
private theorem part152 : Route 3 6 10 1 5 13 7 :=
  (Route.split 3 6 4 6 1 0 3 2 4 9 7 (Route.bc part151) (Route.bc part116))
private theorem part153 : Route 3 10 10 2 6 12 12 :=
  (Route.split 3 10 4 6 1 1 1 5 5 7 12 (Route.bc part53) (Route.bc part152))
private theorem part154 : Route 6 10 10 4 4 24 24 :=
  (Route.ab (Route.bc (Route.split 10 10 3 3 2 2 12 12 12 12 4 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part153)))))
private theorem part155 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part18)) (Route.bc part49))
private theorem part156 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part16)) part155)
private theorem part157 : Route 2 3 10 1 17 1 1 :=
  (Route.split 2 3 5 5 1 0 7 10 1 0 1 part156 part62)
private theorem part158 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part34))))
private theorem part159 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part75)) (Route.bc part158))
private theorem part160 : Route 3 3 10 0 2 18 3 :=
  (Route.split 3 3 5 5 0 0 1 1 9 9 3 part159 part159)
private theorem part161 : Route 3 5 10 1 3 17 4 :=
  (Route.bc (Route.split 3 10 2 3 1 0 1 2 1 3 17 (Route.bc (Route.ab part157)) (Route.bc part160)))
private theorem part162 : Route 2 3 4 0 4 0 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 0 4 (Route.bc part16) (Route.bc part16))
private theorem part163 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part18) (Route.bc part18))
private theorem part164 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part95))))
private theorem part165 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part162)) (Route.bc part164))
private theorem part166 : Route 3 5 7 1 2 6 8 :=
  (Route.split 3 5 3 4 0 1 1 1 3 3 8 (Route.bc part159) (Route.bc part165))
private theorem part167 : Route 3 5 10 1 3 9 8 :=
  (Route.split 3 5 3 7 0 1 1 2 3 6 8 (Route.bc part159) part166)
private theorem part168 : Route 5 6 10 2 26 2 12 :=
  (Route.bc (Route.split 5 10 3 3 1 1 17 9 4 8 2 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part167))))
private theorem part169 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 3 6 2 1 0 (Route.bc part19) (Route.bc part55))
private theorem part170 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169)))))
private theorem part171 : Route 3 4 6 0 12 9 0 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 0 0 9 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part170))))
private theorem part172 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part32 part16)
private theorem part173 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part4) (Route.bc (Route.ab part106)))
private theorem part174 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part4) (Route.ab part173))
private theorem part175 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 0 1 7 4 0 0 4 (Route.bc (Route.ab part172)) (Route.bc part174)))
private theorem part176 : Route 2 4 6 0 12 6 0 :=
  (Route.split 2 4 3 3 0 0 6 6 3 3 0 (Route.bc part33) (Route.bc part33))
private theorem part177 : Route 4 4 6 1 10 11 0 :=
  (Route.bc (Route.split 4 6 2 2 1 0 4 6 0 0 11 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part176))))
private theorem part178 : Route 4 6 7 1 19 0 11 :=
  (Route.split 4 6 3 4 0 1 9 10 0 0 11 (Route.bc (Route.ab part171)) (Route.bc part177))
private theorem part179 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 3 5 5 3 1 (Route.bc (Route.ab part158)) (Route.bc (Route.ab (Route.bc part158))))
private theorem part180 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part14 (Route.ab part14))
private theorem part181 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part180) (Route.bc part180)))
private theorem part182 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc part181) (Route.bc part181)))
private theorem part183 : Route 3 4 6 1 11 7 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 3 4 0 0 11 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part175)))))
private theorem part184 : Route 3 6 7 1 19 1 7 :=
  (Route.split 3 6 3 4 0 1 8 11 1 0 7 (Route.bc part179) (Route.bc part183))
private theorem part185 : Route 6 6 7 2 2 18 14 :=
  (Route.bc (Route.split 6 7 3 3 1 1 1 1 7 7 18 (Route.bc (Route.ab part184)) (Route.bc (Route.ab part184))))
private theorem part186 : Route 6 7 10 3 2 25 17 :=
  (Route.split 6 7 4 6 1 2 0 2 11 14 17 (Route.bc (Route.ab part178)) (Route.bc part185))
private theorem part187 : Route 6 10 12 5 4 29 23 :=
  (Route.split 6 10 5 7 2 3 2 2 12 17 23 (Route.bc (Route.ab part168)) (Route.bc part186))
private theorem part188 : Route 6 10 22 9 8 53 19 :=
  (Route.split 6 10 10 12 4 5 4 4 24 29 19 part154 part187)
private theorem part189 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part113)))
private theorem part190 : Route 3 3 5 0 0 10 3 :=
  (Route.split 3 3 2 3 0 0 0 0 4 6 3 (Route.bc (Route.ab part75)) (Route.bc part189))
private theorem part191 : Route 3 5 5 0 0 5 10 :=
  (Route.split 3 5 2 3 0 0 0 0 2 3 10 (Route.bc (Route.ab part62)) (Route.bc part190))
private theorem part192 : Route 5 5 6 0 15 15 0 :=
  (Route.split 5 5 3 3 0 0 5 10 10 5 0 (Route.bc (Route.ab part191)) (Route.bc (Route.ab (Route.bc part191))))
private theorem part193 : Route 2 5 6 0 15 6 0 :=
  (Route.ab (Route.bc (Route.split 5 6 1 1 0 0 3 3 0 0 15 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58)))))
private theorem part194 : Route 2 5 6 1 14 3 1 :=
  (Route.split 2 5 3 3 0 1 7 7 2 1 1 (Route.bc part21) (Route.bc part156))
private theorem part195 : Route 3 5 6 1 14 6 1 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 0 1 3 3 0 1 14 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part194)))))
private theorem part196 : Route 5 5 6 1 12 14 1 :=
  (Route.bc (Route.split 5 6 2 3 0 1 6 6 0 1 14 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part195))))
private theorem part197 : Route 5 6 10 1 27 1 14 :=
  (Route.split 5 6 5 5 0 1 15 12 0 1 14 (Route.bc part192) (Route.bc part196))
private theorem part198 : Route 6 10 10 3 3 25 26 :=
  (Route.bc (Route.split 6 10 5 5 2 1 2 1 12 14 25 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part197))))
private theorem part199 : Route 4 5 6 1 13 11 0 :=
  (Route.bc (Route.split 4 6 2 3 0 1 6 7 0 0 11 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part183))))
private theorem part200 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 1 0 0 2 2 2 6 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part21))))
private theorem part201 : Route 4 5 6 2 12 8 1 :=
  (Route.split 4 5 3 3 1 1 6 6 4 4 1 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part200)))
private theorem part202 : Route 5 6 8 3 19 1 11 :=
  (Route.split 5 6 4 4 1 2 11 8 0 1 11 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part201)))
private theorem part203 : Route 5 6 12 4 30 1 10 :=
  (Route.split 5 6 4 8 1 3 11 19 0 1 10 (Route.bc (Route.ab part199)) part202)
private theorem part204 : Route 5 6 7 1 18 1 14 :=
  (Route.split 5 6 2 5 0 1 6 12 0 1 14 (Route.bc (Route.ab part193)) (Route.bc part196))
private theorem part205 : Route 5 6 12 1 33 1 14 :=
  (Route.split 5 6 5 7 0 1 15 18 0 1 14 (Route.bc part192) part204)
private theorem part206 : Route 6 10 12 5 2 29 24 :=
  (Route.bc (Route.split 6 12 5 5 4 1 1 1 10 14 29 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part205))))
private theorem part207 : Route 6 10 22 8 5 54 21 :=
  (Route.split 6 10 10 12 3 5 3 2 25 29 21 part198 part206)
private theorem part208 : Route 6 20 22 17 13 45 40 :=
  (Route.bc (Route.split 6 22 10 10 9 8 8 5 19 21 45 (Route.bc part188) (Route.bc part207)))
private theorem part209 : Route 11 20 22 30 0 83 75 :=
  (Route.ab (Route.bc (Route.split 20 22 5 6 13 17 38 45 35 40 0 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part208)))))
private theorem part210 : Route 11 20 41 55 0 156 50 :=
  (Route.split 11 20 19 22 25 30 0 0 73 83 50 (Route.bc part135) part209)
private theorem part211 : Route 11 40 41 110 0 101 100 :=
  (Route.bc (Route.split 11 41 20 20 55 55 0 0 50 50 101 (Route.bc part210) (Route.bc part210)))
private theorem part212 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part30 part5)
private theorem part213 : Route 2 4 8 0 14 1 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 7 7 2 2 1 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part212))))
private theorem part214 : Route 3 4 4 0 8 0 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 4 4 3 3 0 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part72))))
private theorem part215 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part71)) (Route.bc (Route.ab part71)))
private theorem part216 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part50)))
private theorem part217 : Route 3 4 8 1 13 1 5 :=
  (Route.split 3 4 4 4 0 1 8 5 0 1 5 part214 part216)
private theorem part218 : Route 4 5 8 1 2 13 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 1 1 4 5 13 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part217))))
private theorem part219 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part57)))))
private theorem part220 : Route 3 4 5 0 0 5 8 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 4 4 5 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part219))))
private theorem part221 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part11) part38)
private theorem part222 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 2 0 1 4 1 3 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part221))))
private theorem part223 : Route 3 5 8 2 1 13 3 :=
  (Route.split 3 5 4 4 0 2 0 1 8 5 3 (Route.bc part220) (Route.bc part222))
private theorem part224 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part225 : Route 1 2 2 0 0 0 2 :=
  (Route.bc (Route.split 1 2 1 1 0 0 0 0 1 1 0 (Route.bc part224) (Route.bc part224)))
private theorem part226 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part225)) part32)
private theorem part227 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part226) (Route.bc part226))
private theorem part228 : Route 2 4 8 0 12 0 5 :=
  (Route.split 2 4 4 4 0 0 6 6 0 0 5 part227 part227)
private theorem part229 : Route 3 4 8 0 12 3 6 :=
  (Route.bc (Route.split 3 8 2 2 0 0 6 6 3 3 3 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part74))))
private theorem part230 : Route 4 5 8 0 3 12 11 :=
  (Route.bc (Route.split 4 8 2 3 0 0 0 3 5 6 12 (Route.bc (Route.ab part228)) (Route.bc (Route.ab part229))))
private theorem part231 : Route 5 7 8 2 25 1 14 :=
  (Route.bc (Route.split 5 8 3 4 2 0 13 12 3 11 1 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part230))))
private theorem part232 : Route 5 8 11 3 38 23 0 :=
  (Route.split 5 8 4 7 1 2 13 25 9 14 0 (Route.bc (Route.ab part218)) (Route.bc part231))
private theorem part233 : Route 2 6 6 0 18 0 6 :=
  (Route.bc (Route.split 2 6 3 3 0 0 9 9 3 3 0 (Route.bc part112) (Route.bc part112)))
private theorem part234 : Route 2 6 11 0 33 11 0 :=
  (Route.split 2 6 5 6 0 0 15 18 5 6 0 (Route.bc part82) (Route.bc part233))
private theorem part235 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part236 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part235)
private theorem part237 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part236) (Route.bc part236)))
private theorem part238 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part236) (Route.bc part237))
private theorem part239 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part238)) (Route.bc (Route.ab (Route.bc part238))))))
private theorem part240 : Route 3 3 5 0 6 9 0 :=
  (Route.split 3 3 2 3 0 0 3 3 3 6 0 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part189)))
private theorem part241 : Route 3 3 6 0 9 9 0 :=
  (Route.split 3 3 3 3 0 0 3 6 6 3 0 (Route.bc (Route.ab part189)) (Route.bc (Route.ab (Route.bc part189))))
private theorem part242 : Route 3 3 11 0 15 18 0 :=
  (Route.split 3 3 5 6 0 0 6 9 9 9 0 part240 part241)
private theorem part243 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part6) (Route.bc part19))
private theorem part244 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part24)) (Route.bc part38))
private theorem part245 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part244)))))
private theorem part246 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part55)) (Route.bc (Route.ab (Route.bc part55))))))
private theorem part247 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part246)))
private theorem part248 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 5 2 3 6 1 (Route.bc (Route.ab (Route.bc part158))) (Route.bc (Route.ab part247)))
private theorem part249 : Route 3 3 11 1 14 14 0 :=
  (Route.split 3 3 5 6 1 0 7 7 5 9 0 (Route.ab part245) part248)
private theorem part250 : Route 3 6 11 1 32 14 0 :=
  (Route.bc (Route.split 3 11 3 3 0 1 18 14 0 0 14 (Route.bc (Route.ab part242)) (Route.bc part249)))
private theorem part251 : Route 5 6 11 1 32 25 0 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 0 1 11 14 0 0 32 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part250)))))
private theorem part252 : Route 5 11 12 2 64 0 24 :=
  (Route.split 5 11 6 6 1 1 32 32 0 0 24 (Route.bc part251) (Route.bc part251))
private theorem part253 : Route 5 11 20 5 102 0 21 :=
  (Route.split 5 11 8 12 3 2 38 64 0 0 21 (Route.bc part232) part252)
private theorem part254 : Route 10 11 20 10 97 0 42 :=
  (Route.ab (Route.bc (Route.split 11 20 5 5 5 5 0 0 21 21 97 (Route.bc (Route.ab part253)) (Route.bc (Route.ab part253)))))
private theorem part255 : Route 11 20 20 20 0 84 87 :=
  (Route.split 11 20 10 10 10 10 0 0 42 42 87 (Route.bc (Route.ab part254)) (Route.bc (Route.ab part254)))
private theorem part256 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part38 part33)
private theorem part257 : Route 2 5 7 1 15 0 4 :=
  (Route.bc (Route.split 2 7 2 3 0 1 6 9 2 2 0 (Route.bc (Route.ab part104)) (Route.bc part256)))
private theorem part258 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part24 part5)
private theorem part259 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part113 part150)
private theorem part260 : Route 2 5 7 0 16 2 4 :=
  (Route.bc (Route.split 2 7 2 3 0 0 5 11 2 2 2 (Route.bc (Route.ab part258)) (Route.bc part259)))
private theorem part261 : Route 4 5 7 1 15 2 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 0 0 2 4 4 15 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part260)))))
private theorem part262 : Route 5 6 7 2 2 14 12 :=
  (Route.bc (Route.split 5 7 2 4 1 1 0 2 4 8 14 (Route.bc (Route.ab part257)) (Route.bc (Route.ab part261))))
private theorem part263 : Route 5 7 10 3 4 20 13 :=
  (Route.split 5 7 4 6 1 2 2 2 8 12 13 (Route.bc (Route.ab part261)) (Route.bc part262))
private theorem part264 : Route 5 10 11 4 5 22 19 :=
  (Route.split 5 10 4 7 1 3 1 4 9 13 19 (Route.bc (Route.ab part54)) (Route.bc part263))
private theorem part265 : Route 2 2 11 0 1 10 2 :=
  (Route.split 2 2 5 6 0 0 0 1 5 5 2 part45 part136)
private theorem part266 : Route 2 2 11 1 1 9 1 :=
  (Route.split 2 2 5 6 1 0 0 1 4 5 1 part12 part136)
private theorem part267 : Route 2 4 11 1 2 9 3 :=
  (Route.bc (Route.split 2 11 2 2 0 1 1 1 2 1 9 (Route.bc part265) (Route.bc part266)))
private theorem part268 : Route 2 6 11 1 3 9 5 :=
  (Route.bc (Route.split 2 11 2 4 0 1 1 2 2 3 9 (Route.bc part265) (Route.bc part267)))
private theorem part269 : Route 2 10 11 2 5 8 8 :=
  (Route.bc (Route.split 2 11 4 6 1 1 2 3 3 5 8 (Route.bc part267) (Route.bc part268)))
private theorem part270 : Route 3 4 11 1 4 15 4 :=
  (Route.split 3 4 5 6 1 0 2 2 6 9 4 part200 part115)
private theorem part271 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part272 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part271)
private theorem part273 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part272)
private theorem part274 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part273) (Route.bc (Route.ab part14))))
private theorem part275 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part15) (Route.bc part274))
private theorem part276 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part275)) (Route.bc (Route.ab part33))))
private theorem part277 : Route 3 3 6 1 1 8 3 :=
  (Route.split 3 3 2 4 1 0 0 1 2 6 3 (Route.bc (Route.ab part38)) part276)
private theorem part278 : Route 3 5 6 1 1 8 6 :=
  (Route.bc (Route.split 3 6 2 3 0 1 0 1 3 3 8 (Route.bc (Route.ab part112)) (Route.bc part277)))
private theorem part279 : Route 3 6 7 1 1 9 8 :=
  (Route.split 3 6 2 5 0 1 0 1 3 6 8 (Route.bc (Route.ab part112)) (Route.bc part278))
private theorem part280 : Route 3 6 11 1 1 15 8 :=
  (Route.split 3 6 4 7 0 1 0 1 6 9 8 (Route.bc part121) part279)
private theorem part281 : Route 3 10 11 2 5 14 12 :=
  (Route.bc (Route.split 3 11 4 6 1 1 4 1 4 8 14 (Route.bc part270) (Route.bc part280)))
private theorem part282 : Route 5 10 11 4 3 22 20 :=
  (Route.ab (Route.bc (Route.split 10 11 2 3 2 2 8 14 8 12 3 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part281)))))
private theorem part283 : Route 5 11 20 8 8 39 18 :=
  (Route.split 5 11 10 10 4 4 5 3 19 20 18 (Route.bc part264) (Route.bc part282))
private theorem part284 : Route 3 5 6 0 15 9 0 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 9 0 0 9 (Route.bc (Route.ab part170)) (Route.bc part241)))
private theorem part285 : Route 5 6 6 1 15 1 14 :=
  (Route.split 5 6 3 3 1 0 6 9 1 0 14 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part284)))
private theorem part286 : Route 5 6 11 2 27 2 13 :=
  (Route.split 5 6 5 6 1 1 12 15 1 1 13 (Route.bc part196) part285)
private theorem part287 : Route 6 10 11 4 4 25 26 :=
  (Route.bc (Route.split 6 11 5 5 2 2 2 2 13 13 25 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part286))))
private theorem part288 : Route 6 11 20 8 8 52 21 :=
  (Route.split 6 11 10 10 4 4 4 4 26 26 21 (Route.bc part287) (Route.bc part287))
private theorem part289 : Route 11 11 20 16 0 91 39 :=
  (Route.ab (Route.bc (Route.split 11 20 5 6 8 8 39 52 18 21 0 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part288)))))
private theorem part290 : Route 11 20 21 26 0 81 81 :=
  (Route.split 11 20 10 11 10 16 0 0 42 39 81 (Route.bc (Route.ab part254)) (Route.bc part289))
private theorem part291 : Route 11 20 41 46 0 165 61 :=
  (Route.split 11 20 20 21 20 26 0 0 84 81 61 part255 part290)
private theorem part292 : Route 11 40 41 101 0 110 111 :=
  (Route.bc (Route.split 11 41 20 20 46 55 0 0 61 50 110 (Route.bc part291) (Route.bc part210)))
private theorem part293 : Route 11 41 80 211 0 211 0 :=
  (Route.split 11 41 40 40 110 101 0 0 100 111 0 (Route.bc part211) (Route.bc part292))
private theorem part294 : Route 11 80 82 422 0 0 0 :=
  (Route.split 11 80 41 41 211 211 0 0 0 0 0 (Route.bc part293) (Route.bc part293))
theorem route_11_80_82 : Route 11 80 82 422 0 0 0 := part294
private theorem part295 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30))))
private theorem part296 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part4) (Route.ab (Route.bc part4)))
private theorem part297 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part296) (Route.bc (Route.ab part226)))
private theorem part298 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part297)))
private theorem part299 : Route 4 4 7 0 1 13 8 :=
  (Route.split 4 4 3 4 0 0 0 1 6 7 8 (Route.bc (Route.ab part214)) part298)
private theorem part300 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part235 part1)
private theorem part301 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part236 part300)
private theorem part302 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part301) (Route.bc part301)))
private theorem part303 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part301) (Route.bc part302)))
private theorem part304 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part158 part164)
private theorem part305 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part304))))
private theorem part306 : Route 4 7 7 1 3 12 12 :=
  (Route.split 4 7 3 4 1 0 2 1 4 8 12 (Route.bc (Route.ab part305)) (Route.bc part299))
private theorem part307 : Route 4 7 11 1 4 20 12 :=
  (Route.split 4 7 4 7 0 1 1 3 8 12 12 (Route.bc part299) part306)
private theorem part308 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part113)))
private theorem part309 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part162))))
private theorem part310 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 0 1 0 1 6 6 3 (Route.bc part308) (Route.bc part309))
private theorem part311 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 0 1 6 7 3 (Route.bc part189) part76)
private theorem part312 : Route 3 7 7 1 2 6 12 :=
  (Route.split 3 7 3 4 0 1 1 1 3 3 12 (Route.bc part311) (Route.bc part310))
private theorem part313 : Route 3 7 11 2 3 9 11 :=
  (Route.split 3 7 4 7 1 1 1 2 3 6 11 (Route.bc part310) part312)
private theorem part314 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part9)
private theorem part315 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part300))))
private theorem part316 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part314) (Route.bc part315))
private theorem part317 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part226)))
private theorem part318 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part317)))))
private theorem part319 : Route 4 4 4 0 0 6 10 :=
  (Route.split 4 4 2 2 0 0 0 0 3 3 10 (Route.bc (Route.ab part317)) (Route.bc (Route.ab part317)))
private theorem part320 : Route 4 4 7 1 0 9 9 :=
  (Route.split 4 4 3 4 1 0 0 0 3 6 9 (Route.bc (Route.ab part318)) part319)
private theorem part321 : Route 2 3 7 0 3 5 3 :=
  (Route.split 2 3 3 4 0 0 0 3 3 2 3 part239 part73)
private theorem part322 : Route 3 4 7 0 10 3 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 5 5 3 3 3 (Route.bc (Route.ab part321)) (Route.bc (Route.ab part321))))
private theorem part323 : Route 4 7 7 1 3 9 15 :=
  (Route.bc (Route.split 4 7 3 4 0 1 3 0 6 9 9 (Route.bc (Route.ab part322)) (Route.bc part320)))
private theorem part324 : Route 4 7 11 2 3 24 8 :=
  (Route.split 4 7 4 7 1 1 0 3 9 15 8 (Route.bc part320) (Route.bc part323))
private theorem part325 : Route 7 7 11 4 1 33 19 :=
  (Route.ab (Route.bc (Route.split 7 11 3 4 2 2 9 24 11 8 1 (Route.bc (Route.ab part313)) (Route.bc (Route.ab part324)))))
private theorem part326 : Route 7 11 11 5 53 0 31 :=
  (Route.bc (Route.split 7 11 4 7 1 4 20 33 12 19 0 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part325))))
private theorem part327 : Route 2 4 4 1 6 0 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 3 3 1 2 0 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part5))))
private theorem part328 : Route 2 4 7 1 12 0 3 :=
  (Route.split 2 4 3 4 0 1 6 6 0 0 3 (Route.bc part215) part327)
private theorem part329 : Route 4 4 7 2 0 11 6 :=
  (Route.bc (Route.split 4 7 2 2 1 1 0 0 3 3 11 (Route.bc (Route.ab part328)) (Route.bc (Route.ab part328))))
private theorem part330 : Route 4 7 8 2 1 14 11 :=
  (Route.split 4 7 4 4 0 2 1 0 8 6 11 (Route.bc part299) (Route.bc part329))
private theorem part331 : Route 3 3 4 0 0 8 3 :=
  (Route.split 3 3 2 2 0 0 0 0 4 4 3 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part75)))
private theorem part332 : Route 3 3 8 0 1 15 3 :=
  (Route.split 3 3 4 4 0 0 1 0 7 8 3 part76 part331)
private theorem part333 : Route 3 4 4 0 0 4 8 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 0 4 4 4 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part162))))
private theorem part334 : Route 3 4 8 1 1 14 3 :=
  (Route.split 3 4 4 4 0 1 0 1 8 6 3 (Route.bc part333) (Route.bc part309))
private theorem part335 : Route 3 7 8 1 2 14 6 :=
  (Route.bc (Route.split 3 8 3 4 0 1 1 1 3 3 14 (Route.bc part332) (Route.bc part334)))
private theorem part336 : Route 4 7 8 0 3 12 16 :=
  (Route.bc (Route.split 4 8 2 5 0 0 0 3 5 11 12 (Route.bc (Route.ab part228)) (Route.bc part230)))
private theorem part337 : Route 7 7 8 1 2 26 22 :=
  (Route.ab (Route.bc (Route.split 7 8 3 4 1 0 14 12 6 16 2 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part336)))))
private theorem part338 : Route 7 8 11 3 40 33 0 :=
  (Route.split 7 8 4 7 2 1 14 26 11 22 0 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part337)))
private theorem part339 : Route 7 11 16 6 80 0 30 :=
  (Route.split 7 11 8 8 3 3 40 40 0 0 30 (Route.bc part338) (Route.bc part338))
private theorem part340 : Route 7 11 27 11 133 0 25 :=
  (Route.split 7 11 11 16 5 6 53 80 0 0 25 part326 part339)
private theorem part341 : Route 4 6 11 0 33 22 0 :=
  (Route.ab (Route.bc (Route.split 6 11 2 2 0 0 11 11 0 0 33 (Route.bc (Route.ab part234)) (Route.bc (Route.ab part234)))))
private theorem part342 : Route 6 7 11 1 36 32 0 :=
  (Route.bc (Route.split 6 11 3 4 1 0 14 22 0 0 32 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part341))))
private theorem part343 : Route 7 11 12 2 64 0 35 :=
  (Route.split 7 11 6 6 1 1 32 32 0 0 35 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part342)))
private theorem part344 : Route 3 3 11 1 13 15 0 :=
  (Route.split 3 3 5 6 1 0 5 8 7 8 0 part245 part179)
private theorem part345 : Route 3 3 6 0 1 5 6 :=
  (Route.split 3 3 3 3 0 0 1 0 2 3 6 part247 part189)
private theorem part346 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part235 part14)
private theorem part347 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part346))))
private theorem part348 : Route 1 3 5 0 12 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 4 8 0 0 1 (Route.bc (Route.ab part346)) (Route.bc part347)))
private theorem part349 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part14)) (Route.bc part10))
private theorem part350 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part15) part349)
private theorem part351 : Route 1 5 6 1 20 0 0 :=
  (Route.split 1 5 3 3 0 1 12 8 0 0 0 (Route.bc part348) (Route.bc part350))
private theorem part352 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part225)) (Route.bc (Route.ab part225))))
private theorem part353 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part352) part32)
private theorem part354 : Route 2 4 5 0 14 3 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 7 7 0 0 3 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part353))))
private theorem part355 : Route 2 5 6 0 21 0 3 :=
  (Route.split 2 5 2 4 0 0 7 14 0 0 3 (Route.bc (Route.ab part353)) (Route.bc part354))
private theorem part356 : Route 3 5 6 1 20 0 3 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 1 0 0 0 0 3 20 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part355)))))
private theorem part357 : Route 3 6 8 1 25 9 0 :=
  (Route.split 3 6 3 5 0 1 5 20 6 3 0 (Route.bc (Route.ab part345)) (Route.bc part356))
private theorem part358 : Route 3 6 11 1 30 15 0 :=
  (Route.split 3 6 3 8 0 1 5 25 6 9 0 (Route.bc (Route.ab part345)) part357)
private theorem part359 : Route 3 9 11 2 43 14 0 :=
  (Route.bc (Route.split 3 11 3 6 1 1 13 30 0 0 14 (Route.bc part344) (Route.bc part358)))
private theorem part360 : Route 7 9 11 5 40 32 0 :=
  (Route.ab (Route.bc (Route.split 9 11 3 4 2 3 14 18 0 0 40 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part43)))))
private theorem part361 : Route 7 11 15 6 72 0 31 :=
  (Route.split 7 11 6 9 1 5 32 40 0 0 31 (Route.bc (Route.ab part342)) (Route.bc part360))
private theorem part362 : Route 7 11 27 8 136 0 29 :=
  (Route.split 7 11 12 15 2 6 64 72 0 0 29 part343 part361)
private theorem part363 : Route 11 14 27 19 0 125 54 :=
  (Route.bc (Route.split 11 27 7 7 11 8 0 0 25 29 125 (Route.bc (Route.ab part340)) (Route.bc (Route.ab part362))))
private theorem part364 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part239)))
private theorem part365 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 3 4 0 1 6 5 0 1 5 (Route.bc part364) part216)
private theorem part366 : Route 2 3 7 0 0 7 3 :=
  (Route.split 2 3 3 4 0 0 0 0 3 4 3 part239 part72)
private theorem part367 : Route 3 4 7 0 14 0 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 7 7 3 3 0 (Route.bc (Route.ab part366)) (Route.bc (Route.ab part366))))
private theorem part368 : Route 3 4 14 1 25 1 5 :=
  (Route.split 3 4 7 7 1 0 11 14 1 0 5 part365 part367)
private theorem part369 : Route 4 4 14 0 2 26 8 :=
  (Route.split 4 4 7 7 0 0 1 1 13 13 8 part299 part299)
private theorem part370 : Route 4 7 14 1 3 25 13 :=
  (Route.bc (Route.split 4 14 3 4 1 0 1 2 5 8 25 (Route.bc (Route.ab part368)) (Route.bc part369)))
private theorem part371 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 part71 part107)
private theorem part372 : Route 2 2 14 1 1 12 1 :=
  (Route.split 2 2 7 7 0 1 1 0 6 6 1 part104 part371)
private theorem part373 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part374 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 part6 part373)
private theorem part375 : Route 2 2 7 0 0 7 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 0 0 1 1 7 (Route.bc (Route.ab part374)) (Route.bc (Route.ab part374))))
private theorem part376 : Route 2 2 14 0 1 13 2 :=
  (Route.split 2 2 7 7 0 0 0 1 7 6 2 part375 part104)
private theorem part377 : Route 2 4 14 1 2 12 3 :=
  (Route.bc (Route.split 2 14 2 2 1 0 1 1 1 2 12 (Route.bc part372) (Route.bc part376)))
private theorem part378 : Route 2 4 14 0 2 13 4 :=
  (Route.bc (Route.split 2 14 2 2 0 0 1 1 2 2 13 (Route.bc part376) (Route.bc part376)))
private theorem part379 : Route 2 8 14 1 4 12 7 :=
  (Route.bc (Route.split 2 14 4 4 1 0 2 2 3 4 12 (Route.bc part377) (Route.bc part378)))
private theorem part380 : Route 4 8 14 2 3 24 14 :=
  (Route.ab (Route.bc (Route.split 8 14 2 2 1 1 12 12 7 7 3 (Route.bc (Route.ab part379)) (Route.bc (Route.ab part379)))))
private theorem part381 : Route 4 14 15 3 6 27 23 :=
  (Route.split 4 14 7 8 1 2 3 3 13 14 23 (Route.bc part370) (Route.bc part380))
private theorem part382 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part33 part33)
private theorem part383 : Route 2 3 15 0 21 1 3 :=
  (Route.split 2 3 7 8 0 0 9 12 1 0 3 part127 part382)
private theorem part384 : Route 3 4 15 0 2 21 6 :=
  (Route.bc (Route.split 3 15 2 2 0 0 1 1 3 3 21 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part383))))
private theorem part385 : Route 3 6 15 0 3 21 9 :=
  (Route.bc (Route.split 3 15 2 4 0 0 1 2 3 6 21 (Route.bc (Route.ab part383)) (Route.bc part384)))
private theorem part386 : Route 3 4 7 2 0 8 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 0 0 2 2 8 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part256))))
private theorem part387 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part48 part51)
private theorem part388 : Route 3 4 15 3 1 18 3 :=
  (Route.split 3 4 7 8 2 1 0 1 8 10 3 part386 part387)
private theorem part389 : Route 3 8 15 3 3 18 9 :=
  (Route.bc (Route.split 3 15 4 4 3 0 1 2 3 6 18 (Route.bc part388) (Route.bc part384)))
private theorem part390 : Route 3 14 15 3 6 18 18 :=
  (Route.bc (Route.split 3 15 6 8 0 3 3 3 9 9 18 (Route.bc part385) (Route.bc part389)))
private theorem part391 : Route 7 14 15 6 3 45 41 :=
  (Route.ab (Route.bc (Route.split 14 15 3 4 3 3 18 27 18 23 3 (Route.bc (Route.ab part390)) (Route.bc (Route.ab part381)))))
private theorem part392 : Route 11 14 15 9 0 72 64 :=
  (Route.ab (Route.bc (Route.split 14 15 4 7 3 6 27 45 23 41 0 (Route.bc (Route.ab part381)) (Route.bc (Route.ab part391)))))
private theorem part393 : Route 11 14 30 18 0 144 55 :=
  (Route.split 11 14 15 15 9 9 0 0 72 72 55 part392 part392)
private theorem part394 : Route 11 14 57 37 0 269 36 :=
  (Route.split 11 14 27 30 19 18 0 0 125 144 36 part363 part393)
private theorem part395 : Route 6 8 11 2 39 31 0 :=
  (Route.bc (Route.split 6 11 3 5 1 1 14 25 0 0 31 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part251))))
private theorem part396 : Route 6 11 15 3 75 0 30 :=
  (Route.split 6 11 7 8 1 2 36 39 0 0 30 (Route.bc part342) (Route.bc part395))
private theorem part397 : Route 11 13 15 9 0 69 61 :=
  (Route.bc (Route.split 11 15 6 7 3 6 0 0 30 31 69 (Route.bc (Route.ab part396)) (Route.bc (Route.ab part361))))
private theorem part398 : Route 2 11 15 1 77 0 10 :=
  (Route.split 2 11 6 9 0 1 33 44 0 0 10 (Route.bc part234) (Route.bc part42))
private theorem part399 : Route 4 11 15 2 76 0 20 :=
  (Route.ab (Route.bc (Route.split 11 15 2 2 1 1 0 0 10 10 76 (Route.bc (Route.ab part398)) (Route.bc (Route.ab part398)))))
private theorem part400 : Route 8 11 15 4 74 0 40 :=
  (Route.ab (Route.bc (Route.split 11 15 4 4 2 2 0 0 20 20 74 (Route.bc (Route.ab part399)) (Route.bc (Route.ab part399)))))
private theorem part401 : Route 11 15 15 10 0 68 71 :=
  (Route.bc (Route.split 11 15 7 8 6 4 0 0 31 40 68 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part400))))
private theorem part402 : Route 11 15 28 19 0 132 59 :=
  (Route.split 11 15 13 15 9 10 0 0 61 71 59 (Route.bc part397) (Route.bc part401))
private theorem part403 : Route 11 14 15 12 0 66 62 :=
  (Route.bc (Route.split 11 15 7 7 6 6 0 0 31 31 66 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part361))))
private theorem part404 : Route 11 15 29 22 0 133 56 :=
  (Route.split 11 15 14 15 12 10 0 0 62 71 56 (Route.bc part403) (Route.bc part401))
private theorem part405 : Route 11 15 57 41 0 265 37 :=
  (Route.split 11 15 28 29 19 22 0 0 132 133 37 part402 part404)
private theorem part406 : Route 11 29 57 78 0 228 73 :=
  (Route.bc (Route.split 11 57 14 15 37 41 0 0 36 37 228 (Route.bc part394) (Route.bc part405)))
private theorem part407 : Route 11 30 57 82 0 224 74 :=
  (Route.bc (Route.split 11 57 15 15 41 41 0 0 37 37 224 (Route.bc part405) (Route.bc part405)))
private theorem part408 : Route 11 57 59 160 0 147 146 :=
  (Route.split 11 57 29 30 78 82 0 0 73 74 146 (Route.bc part406) (Route.bc part407))
private theorem part409 : Route 2 5 13 1 30 0 4 :=
  (Route.split 2 5 6 7 0 1 15 15 0 0 4 part82 part257)
private theorem part410 : Route 4 5 13 2 29 0 8 :=
  (Route.ab (Route.bc (Route.split 5 13 2 2 1 1 0 0 4 4 29 (Route.bc (Route.ab part409)) (Route.bc (Route.ab part409)))))
private theorem part411 : Route 3 3 7 0 3 11 3 :=
  (Route.split 3 3 3 4 0 0 1 2 5 6 3 (Route.bc part158) part77)
private theorem part412 : Route 3 5 7 0 16 3 6 :=
  (Route.bc (Route.split 3 7 2 3 0 0 5 11 3 3 3 (Route.bc (Route.ab part321)) (Route.bc (Route.ab part411))))
private theorem part413 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part71) part34)
private theorem part414 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part71) part239)
private theorem part415 : Route 2 3 10 0 3 8 3 :=
  (Route.split 2 3 5 5 0 0 3 0 3 5 3 part413 part414)
private theorem part416 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part34)) (Route.bc part158))
private theorem part417 : Route 3 3 10 0 3 17 3 :=
  (Route.split 3 3 5 5 0 0 2 1 8 9 3 part416 part159)
private theorem part418 : Route 3 5 10 0 25 3 6 :=
  (Route.bc (Route.split 3 10 2 3 0 0 8 17 3 3 3 (Route.bc (Route.ab part415)) (Route.bc (Route.ab part417))))
private theorem part419 : Route 2 5 10 0 25 0 5 :=
  (Route.split 2 5 4 6 0 0 10 15 0 0 5 (Route.bc part81) part82)
private theorem part420 : Route 4 5 10 0 25 0 10 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 0 0 0 0 5 5 25 (Route.bc (Route.ab part419)) (Route.bc (Route.ab part419)))))
private theorem part421 : Route 5 7 10 0 3 25 16 :=
  (Route.bc (Route.split 5 10 3 4 0 0 3 0 6 10 25 (Route.bc (Route.ab part418)) (Route.bc (Route.ab part420))))
private theorem part422 : Route 5 7 13 0 6 31 16 :=
  (Route.split 5 7 3 10 0 0 3 3 6 25 16 (Route.bc (Route.ab part412)) part421)
private theorem part423 : Route 5 9 13 1 6 30 20 :=
  (Route.bc (Route.split 5 13 2 7 1 0 0 6 4 16 30 (Route.bc (Route.ab part409)) (Route.bc part422)))
private theorem part424 : Route 5 13 13 3 6 28 28 :=
  (Route.split 5 13 4 9 2 1 0 6 8 20 28 (Route.bc (Route.ab part410)) (Route.bc part423))
private theorem part425 : Route 2 3 6 0 0 6 3 :=
  (Route.split 2 3 3 3 0 0 0 0 3 3 3 part239 part239)
private theorem part426 : Route 2 6 6 0 0 6 6 :=
  (Route.split 2 6 3 3 0 0 0 0 3 3 6 (Route.bc part425) (Route.bc part425))
private theorem part427 : Route 3 6 6 0 0 9 9 :=
  (Route.split 3 6 2 4 0 0 0 0 3 6 9 (Route.bc (Route.ab part112)) (Route.bc part121))
private theorem part428 : Route 5 6 6 0 0 15 15 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 0 0 6 9 6 9 0 (Route.bc (Route.ab part426)) (Route.bc (Route.ab part427)))))
private theorem part429 : Route 5 6 8 0 0 20 15 :=
  (Route.split 5 6 4 4 0 0 0 0 10 10 15 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part83)))
private theorem part430 : Route 5 6 14 0 0 35 15 :=
  (Route.split 5 6 6 8 0 0 0 0 15 20 15 part428 part429)
private theorem part431 : Route 2 5 14 0 35 0 5 :=
  (Route.split 2 5 6 8 0 0 15 20 0 0 5 part82 part93)
private theorem part432 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part6)) (Route.bc part11))
private theorem part433 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 3 4 1 0 0 3 2 2 2 part432 part73)
private theorem part434 : Route 3 3 7 0 4 10 3 :=
  (Route.split 3 3 3 4 0 0 2 2 4 6 3 (Route.bc part124) part77)
private theorem part435 : Route 3 5 7 1 14 3 5 :=
  (Route.bc (Route.split 3 7 2 3 1 0 4 10 2 3 3 (Route.bc (Route.ab part433)) (Route.bc (Route.ab part434))))
private theorem part436 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part243)))))
private theorem part437 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part436))))
private theorem part438 : Route 3 5 7 1 19 0 5 :=
  (Route.split 3 5 3 4 0 1 9 10 0 0 5 (Route.bc (Route.ab part240)) (Route.bc part437))
private theorem part439 : Route 3 5 14 2 33 3 4 :=
  (Route.split 3 5 7 7 1 1 14 19 3 0 4 part435 part438)
private theorem part440 : Route 5 5 14 2 3 33 9 :=
  (Route.bc (Route.split 5 14 2 3 0 2 0 3 5 4 33 (Route.bc (Route.ab part431)) (Route.bc (Route.ab part439))))
private theorem part441 : Route 5 7 14 2 3 33 14 :=
  (Route.bc (Route.split 5 14 2 5 0 2 0 3 5 9 33 (Route.bc (Route.ab part431)) (Route.bc part440)))
private theorem part442 : Route 5 13 14 2 3 33 29 :=
  (Route.bc (Route.split 5 14 6 7 0 2 0 3 15 14 33 (Route.bc part430) (Route.bc part441)))
private theorem part443 : Route 5 13 27 5 9 61 26 :=
  (Route.split 5 13 13 14 3 2 6 3 28 33 26 part424 part442)
private theorem part444 : Route 3 4 14 1 1 19 5 :=
  (Route.split 3 4 6 8 0 1 0 1 9 10 5 part121 part387)
private theorem part445 : Route 4 5 14 1 32 1 9 :=
  (Route.bc (Route.split 4 14 2 3 0 1 13 19 4 5 1 (Route.bc (Route.ab part378)) (Route.bc (Route.ab part444))))
private theorem part446 : Route 2 2 14 1 2 11 1 :=
  (Route.split 2 2 7 7 0 1 1 1 6 5 1 part104 part108)
private theorem part447 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part71) (Route.bc part11))
private theorem part448 : Route 2 3 7 1 0 6 2 :=
  (Route.split 2 3 3 4 0 1 0 0 3 3 2 part239 part447)
private theorem part449 : Route 2 3 14 1 3 11 2 :=
  (Route.split 2 3 7 7 1 0 0 3 6 5 2 part448 part321)
private theorem part450 : Route 2 5 14 2 5 10 3 :=
  (Route.bc (Route.split 2 14 2 3 1 1 2 3 1 2 10 (Route.bc part446) (Route.bc part449)))
private theorem part451 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35))))
private theorem part452 : Route 3 5 6 0 3 9 6 :=
  (Route.split 3 5 2 4 0 0 1 2 3 6 6 (Route.bc (Route.ab part35)) (Route.bc part451))
private theorem part453 : Route 3 5 8 0 4 12 6 :=
  (Route.split 3 5 4 4 0 0 2 2 6 6 6 (Route.bc part451) (Route.bc part451))
private theorem part454 : Route 3 5 14 0 7 21 6 :=
  (Route.split 3 5 6 8 0 0 3 4 9 12 6 part452 part453)
private theorem part455 : Route 5 5 14 2 5 31 9 :=
  (Route.ab (Route.bc (Route.split 5 14 2 3 2 0 10 21 3 6 5 (Route.bc (Route.ab part450)) (Route.bc (Route.ab part454)))))
private theorem part456 : Route 5 9 14 3 6 30 18 :=
  (Route.bc (Route.split 5 14 4 5 1 2 1 5 9 9 30 (Route.bc (Route.ab part445)) (Route.bc part455)))
private theorem part457 : Route 5 13 14 4 7 29 27 :=
  (Route.bc (Route.split 5 14 4 9 1 3 1 6 9 18 29 (Route.bc (Route.ab part445)) (Route.bc part456)))
private theorem part458 : Route 5 6 6 2 0 12 13 :=
  (Route.split 5 6 2 4 0 2 0 0 5 7 13 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part87)))
private theorem part459 : Route 5 6 8 1 1 19 13 :=
  (Route.bc (Route.split 5 8 2 4 0 1 0 1 5 8 19 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part102))))
private theorem part460 : Route 5 6 14 3 1 32 11 :=
  (Route.split 5 6 6 8 2 1 0 1 13 19 11 (Route.bc part458) part459)
private theorem part461 : Route 4 5 8 0 20 0 10 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 0 0 0 5 5 20 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part93)))))
private theorem part462 : Route 5 8 8 1 1 18 19 :=
  (Route.split 5 8 4 4 0 1 0 1 10 8 19 (Route.bc (Route.ab part461)) (Route.bc (Route.ab part102)))
private theorem part463 : Route 5 8 14 3 1 32 16 :=
  (Route.split 5 8 6 8 2 1 0 1 13 19 16 (Route.bc part88) (Route.bc part462))
private theorem part464 : Route 5 14 14 6 2 27 29 :=
  (Route.split 5 14 6 8 3 3 1 1 11 16 29 (Route.bc part460) (Route.bc part463))
private theorem part465 : Route 5 14 27 10 9 56 23 :=
  (Route.split 5 14 13 14 4 6 7 2 27 29 23 (Route.bc part457) (Route.bc part464))
private theorem part466 : Route 5 27 27 15 18 49 51 :=
  (Route.split 5 27 13 14 5 10 9 9 26 23 51 (Route.bc part443) (Route.bc part465))
private theorem part467 : Route 2 3 13 1 0 12 2 :=
  (Route.split 2 3 6 7 0 1 0 0 6 6 2 part425 part448)
private theorem part468 : Route 2 3 14 0 3 12 3 :=
  (Route.split 2 3 7 7 0 0 0 3 7 5 3 part366 part321)
private theorem part469 : Route 2 3 27 1 3 24 2 :=
  (Route.split 2 3 13 14 1 0 0 3 12 12 2 part467 part468)
private theorem part470 : Route 2 3 13 0 3 11 3 :=
  (Route.split 2 3 6 7 0 0 0 3 6 5 3 part425 part321)
private theorem part471 : Route 2 3 14 0 0 14 3 :=
  (Route.split 2 3 7 7 0 0 0 0 7 7 3 part366 part366)
private theorem part472 : Route 2 3 27 0 3 25 3 :=
  (Route.split 2 3 13 14 0 0 3 0 11 14 3 part470 part471)
private theorem part473 : Route 2 6 27 1 6 24 5 :=
  (Route.bc (Route.split 2 27 3 3 1 0 3 3 2 3 24 (Route.bc part469) (Route.bc part472)))
private theorem part474 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part71 part71)
private theorem part475 : Route 2 2 13 0 1 12 2 :=
  (Route.split 2 2 6 7 0 0 0 1 6 6 2 part474 part104)
private theorem part476 : Route 2 4 13 0 2 12 4 :=
  (Route.bc (Route.split 2 13 2 2 0 0 1 1 2 2 12 (Route.bc part475) (Route.bc part475)))
private theorem part477 : Route 2 4 27 1 4 24 3 :=
  (Route.split 2 4 13 14 0 1 2 2 12 12 3 part476 part377)
private theorem part478 : Route 2 7 27 2 7 23 5 :=
  (Route.bc (Route.split 2 27 3 4 1 1 3 4 2 3 23 (Route.bc part469) (Route.bc part477)))
private theorem part479 : Route 2 13 27 3 13 22 10 :=
  (Route.bc (Route.split 2 27 6 7 1 2 6 7 5 5 22 (Route.bc part473) (Route.bc part478)))
private theorem part480 : Route 2 7 27 1 7 24 6 :=
  (Route.bc (Route.split 2 27 3 4 0 1 3 4 3 3 24 (Route.bc part472) (Route.bc part477)))
private theorem part481 : Route 2 14 27 3 14 22 11 :=
  (Route.bc (Route.split 2 27 7 7 2 1 7 7 5 6 22 (Route.bc part478) (Route.bc part480)))
private theorem part482 : Route 2 27 27 6 27 19 21 :=
  (Route.bc (Route.split 2 27 13 14 3 3 13 14 10 11 19 (Route.bc part479) (Route.bc part481)))
private theorem part483 : Route 2 2 13 1 1 11 1 :=
  (Route.split 2 2 6 7 0 1 0 1 6 5 1 part474 part108)
private theorem part484 : Route 2 4 13 1 2 11 3 :=
  (Route.bc (Route.split 2 13 2 2 0 1 1 1 2 1 11 (Route.bc part475) (Route.bc part483)))
private theorem part485 : Route 2 6 13 1 3 11 5 :=
  (Route.bc (Route.split 2 13 2 4 0 1 1 2 2 3 11 (Route.bc part475) (Route.bc part484)))
private theorem part486 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part104) (Route.bc part104)))
private theorem part487 : Route 2 6 7 0 3 6 6 :=
  (Route.bc (Route.split 2 7 2 4 0 0 1 2 2 4 6 (Route.bc part104) (Route.bc part486)))
private theorem part488 : Route 1 4 7 0 4 6 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 2 2 0 0 6 (Route.bc part302) (Route.bc part302)))
private theorem part489 : Route 1 7 7 0 7 0 6 :=
  (Route.split 1 7 3 4 0 0 3 4 0 0 6 (Route.bc part303) (Route.bc part488))
private theorem part490 : Route 2 7 7 0 7 6 6 :=
  (Route.ab (Route.bc (Route.split 7 7 1 1 0 0 0 6 6 0 7 (Route.bc (Route.ab part489)) (Route.bc (Route.ab (Route.bc part489))))))
private theorem part491 : Route 2 7 13 0 10 12 6 :=
  (Route.split 2 7 6 7 0 0 3 7 6 6 6 (Route.bc part487) part490)
private theorem part492 : Route 2 13 13 1 13 11 11 :=
  (Route.split 2 13 6 7 1 0 3 10 5 6 11 (Route.bc part485) (Route.bc part491))
private theorem part493 : Route 2 8 13 1 4 11 7 :=
  (Route.bc (Route.split 2 13 4 4 1 0 2 2 3 4 11 (Route.bc part484) (Route.bc part476)))
private theorem part494 : Route 2 13 14 2 7 12 10 :=
  (Route.split 2 13 6 8 1 1 3 4 5 7 10 (Route.bc part485) (Route.bc part493))
private theorem part495 : Route 2 13 27 3 20 23 9 :=
  (Route.split 2 13 13 14 1 2 13 7 11 12 9 part492 part494)
private theorem part496 : Route 2 6 13 0 3 12 6 :=
  (Route.bc (Route.split 2 13 2 4 0 0 1 2 2 4 12 (Route.bc part475) (Route.bc part476)))
private theorem part497 : Route 2 3 14 1 0 13 2 :=
  (Route.split 2 3 7 7 0 1 0 0 7 6 2 part366 part448)
private theorem part498 : Route 2 6 14 1 0 13 5 :=
  (Route.bc (Route.split 2 14 3 3 0 1 0 0 3 2 13 (Route.bc part471) (Route.bc part497)))
private theorem part499 : Route 2 6 27 1 3 25 5 :=
  (Route.split 2 6 13 14 0 1 3 0 12 13 5 part496 part498)
private theorem part500 : Route 2 2 14 1 0 13 1 :=
  (Route.split 2 2 7 7 1 0 0 0 6 7 1 part371 part375)
private theorem part501 : Route 2 2 27 1 1 25 1 :=
  (Route.split 2 2 13 14 0 1 1 0 12 13 1 part475 part500)
private theorem part502 : Route 1 2 6 0 6 0 1 :=
  (Route.split 1 2 3 3 0 0 3 3 0 0 1 part6 part6)
private theorem part503 : Route 1 2 13 0 13 0 1 :=
  (Route.split 1 2 6 7 0 0 6 7 0 0 1 part502 part374)
private theorem part504 : Route 2 2 13 0 0 13 2 :=
  (Route.bc (Route.split 2 13 1 1 0 0 0 0 1 1 13 (Route.bc (Route.ab part503)) (Route.bc (Route.ab part503))))
private theorem part505 : Route 2 2 27 0 1 26 2 :=
  (Route.split 2 2 13 14 0 0 0 1 13 13 2 part504 part376)
private theorem part506 : Route 2 4 27 1 2 25 3 :=
  (Route.bc (Route.split 2 27 2 2 1 0 1 1 1 2 25 (Route.bc part501) (Route.bc part505)))
private theorem part507 : Route 2 8 27 2 4 24 6 :=
  (Route.bc (Route.split 2 27 4 4 1 1 2 2 3 3 24 (Route.bc part506) (Route.bc part506)))
private theorem part508 : Route 2 14 27 3 7 23 11 :=
  (Route.bc (Route.split 2 27 6 8 1 2 3 4 5 6 23 (Route.bc part499) (Route.bc part507)))
private theorem part509 : Route 2 27 27 6 27 20 20 :=
  (Route.split 2 27 13 14 3 3 20 7 9 11 20 (Route.bc part495) (Route.bc part508))
private theorem part510 : Route 4 27 27 12 21 39 41 :=
  (Route.ab (Route.bc (Route.split 27 27 2 2 6 6 19 20 21 20 21 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part509)))))
private theorem part511 : Route 6 27 27 18 15 58 62 :=
  (Route.ab (Route.bc (Route.split 27 27 2 4 6 12 19 39 21 41 15 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part510)))))
private theorem part512 : Route 11 27 27 33 0 107 113 :=
  (Route.ab (Route.bc (Route.split 27 27 5 6 15 18 49 58 51 62 0 (Route.bc (Route.ab part466)) (Route.bc (Route.ab part511)))))
private theorem part513 : Route 1 3 11 0 15 6 0 :=
  (Route.split 1 3 5 6 0 0 6 9 3 3 0 part243 part169)
private theorem part514 : Route 2 3 11 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 3 11 1 1 0 0 6 6 0 0 15 (Route.bc (Route.ab part513)) (Route.bc (Route.ab part513)))))
private theorem part515 : Route 3 5 11 1 26 14 0 :=
  (Route.bc (Route.split 3 11 2 3 0 1 12 14 0 0 14 (Route.bc (Route.ab part514)) (Route.bc part249)))
private theorem part516 : Route 5 6 11 2 28 25 0 :=
  (Route.bc (Route.split 5 11 3 3 1 1 14 14 0 0 25 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part515))))
private theorem part517 : Route 1 5 5 0 20 0 1 :=
  (Route.split 1 5 2 3 0 0 8 12 0 0 1 (Route.bc part347) (Route.bc part348))
private theorem part518 : Route 2 5 5 0 20 0 2 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 1 1 20 (Route.bc (Route.ab part517)) (Route.bc (Route.ab part517)))))
private theorem part519 : Route 4 5 5 0 20 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 0 2 2 20 (Route.bc (Route.ab part518)) (Route.bc (Route.ab part518)))))
private theorem part520 : Route 2 5 5 0 20 1 1 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 1 1 0 20 (Route.bc (Route.ab part517)) (Route.bc (Route.ab (Route.bc part517))))))
private theorem part521 : Route 4 5 5 0 20 1 3 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 2 1 20 (Route.bc (Route.ab part518)) (Route.bc (Route.ab part520)))))
private theorem part522 : Route 5 5 8 0 1 7 20 :=
  (Route.split 5 5 4 4 0 0 0 1 4 3 20 (Route.bc (Route.ab part519)) (Route.bc (Route.ab part521)))
private theorem part523 : Route 2 2 3 0 0 6 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 3 3 0 0 0 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part237)))))
private theorem part524 : Route 2 2 6 0 3 9 0 :=
  (Route.split 2 2 3 3 0 0 0 3 6 3 0 part523 part32)
private theorem part525 : Route 2 4 6 0 18 3 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 9 9 0 0 3 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part524))))
private theorem part526 : Route 2 6 8 0 36 0 3 :=
  (Route.split 2 6 4 4 0 0 18 18 0 0 3 (Route.bc part525) (Route.bc part525))
private theorem part527 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part15) (Route.bc part10))
private theorem part528 : Route 1 3 4 0 8 0 1 :=
  (Route.split 1 3 2 2 0 0 4 4 0 0 1 (Route.bc part15) (Route.bc part15))
private theorem part529 : Route 1 3 8 1 14 0 0 :=
  (Route.split 1 3 4 4 1 0 6 8 0 0 0 part527 part528)
private theorem part530 : Route 1 1 4 0 0 4 0 :=
  (Route.split 1 1 2 2 0 0 0 0 2 2 0 part235 part235)
private theorem part531 : Route 1 1 8 0 1 7 0 :=
  (Route.split 1 1 4 4 0 0 0 1 4 3 0 part530 part300)
private theorem part532 : Route 1 2 8 0 14 1 0 :=
  (Route.bc (Route.split 1 8 1 1 0 0 7 7 0 0 1 (Route.bc (Route.ab part531)) (Route.bc (Route.ab part531))))
private theorem part533 : Route 1 3 8 0 21 1 0 :=
  (Route.bc (Route.split 1 8 1 2 0 0 7 14 0 0 1 (Route.bc (Route.ab part531)) (Route.bc part532)))
private theorem part534 : Route 1 6 8 1 35 0 0 :=
  (Route.bc (Route.split 1 8 3 3 1 0 14 21 0 0 0 (Route.bc part529) (Route.bc part533)))
private theorem part535 : Route 3 6 8 1 35 0 3 :=
  (Route.ab (Route.bc (Route.split 6 8 1 2 1 0 0 0 0 3 35 (Route.bc (Route.ab part534)) (Route.bc (Route.ab part526)))))
private theorem part536 : Route 5 6 8 1 35 0 6 :=
  (Route.ab (Route.bc (Route.split 6 8 2 3 0 1 0 0 3 3 35 (Route.bc (Route.ab part526)) (Route.bc (Route.ab part535)))))
private theorem part537 : Route 5 8 11 1 42 26 0 :=
  (Route.split 5 8 5 6 0 1 7 35 20 6 0 (Route.bc (Route.ab part522)) (Route.bc part536))
private theorem part538 : Route 5 11 14 3 70 0 24 :=
  (Route.split 5 11 6 8 2 1 28 42 0 0 24 (Route.bc part516) (Route.bc part537))
private theorem part539 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 1 0 1 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part274)))))
private theorem part540 : Route 2 2 5 0 4 4 1 :=
  (Route.split 2 2 2 3 0 0 1 3 2 2 1 (Route.bc part4) (Route.ab part539))
private theorem part541 : Route 2 4 5 0 10 4 1 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 4 0 1 4 (Route.bc (Route.ab part99)) (Route.bc part540)))
private theorem part542 : Route 4 4 5 0 9 10 1 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 5 1 0 10 (Route.bc (Route.ab part541)) (Route.bc (Route.ab part81))))
private theorem part543 : Route 4 5 6 0 14 1 10 :=
  (Route.split 4 5 2 4 0 0 5 9 0 1 10 (Route.bc (Route.ab part81)) (Route.bc part542))
private theorem part544 : Route 4 6 6 1 16 0 11 :=
  (Route.split 4 6 3 3 0 1 9 7 0 0 11 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part183)))
private theorem part545 : Route 4 6 11 1 30 21 0 :=
  (Route.split 4 6 5 6 0 1 14 16 10 11 0 (Route.bc part543) (Route.bc part544))
private theorem part546 : Route 6 7 11 2 36 29 0 :=
  (Route.bc (Route.split 6 11 3 4 1 1 15 21 0 0 29 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part545))))
private theorem part547 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part6) (Route.bc part6))
private theorem part548 : Route 1 3 7 0 12 3 0 :=
  (Route.split 1 3 3 4 0 0 6 6 1 2 0 (Route.bc part55) part547)
private theorem part549 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part550 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part14 part549)
private theorem part551 : Route 1 2 7 0 8 3 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part550)) (Route.bc (Route.ab part550))))
private theorem part552 : Route 1 4 7 0 16 3 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 8 8 0 0 3 (Route.bc part551) (Route.bc part551)))
private theorem part553 : Route 1 7 7 0 28 0 3 :=
  (Route.split 1 7 3 4 0 0 12 16 0 0 3 (Route.bc part548) (Route.bc part552))
private theorem part554 : Route 2 7 7 0 28 0 6 :=
  (Route.ab (Route.bc (Route.split 7 7 1 1 0 0 0 0 3 3 28 (Route.bc (Route.ab part553)) (Route.bc (Route.ab part553)))))
private theorem part555 : Route 1 3 4 0 9 1 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 3 6 0 0 1 (Route.bc (Route.ab part300)) (Route.bc part315)))
private theorem part556 : Route 2 3 4 0 9 2 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 1 1 0 0 9 (Route.bc (Route.ab part555)) (Route.bc (Route.ab part555)))))
private theorem part557 : Route 2 2 4 0 2 6 0 :=
  (Route.bc (Route.split 2 4 1 1 0 0 1 1 0 0 6 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part315))))
private theorem part558 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part557)))
private theorem part559 : Route 2 4 7 0 19 1 2 :=
  (Route.split 2 4 3 4 0 0 9 10 0 1 2 (Route.bc part556) part558)
private theorem part560 : Route 2 7 7 0 28 1 5 :=
  (Route.bc (Route.split 2 7 3 4 0 0 9 19 3 2 1 (Route.bc part127) (Route.bc part559)))
private theorem part561 : Route 4 7 7 0 28 1 11 :=
  (Route.ab (Route.bc (Route.split 7 7 2 2 0 0 0 1 6 5 28 (Route.bc (Route.ab part554)) (Route.bc (Route.ab part560)))))
private theorem part562 : Route 4 7 11 1 37 20 0 :=
  (Route.split 4 7 4 7 1 0 9 28 9 11 0 (Route.bc (Route.ab part320)) (Route.bc part561))
private theorem part563 : Route 7 8 11 2 40 36 0 :=
  (Route.bc (Route.split 7 11 4 4 1 1 20 20 0 0 36 (Route.bc (Route.ab part562)) (Route.bc (Route.ab part562))))
private theorem part564 : Route 7 11 14 4 69 0 34 :=
  (Route.split 7 11 6 8 2 2 29 40 0 0 34 (Route.bc (Route.ab part546)) (Route.bc part563))
private theorem part565 : Route 11 12 14 7 0 66 58 :=
  (Route.bc (Route.split 11 14 5 7 3 4 0 0 24 34 66 (Route.bc (Route.ab part538)) (Route.bc (Route.ab part564))))
private theorem part566 : Route 11 14 27 16 0 130 57 :=
  (Route.split 11 14 12 15 7 9 0 0 58 72 57 (Route.bc part565) part392)
private theorem part567 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part246)))
private theorem part568 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part567)))
private theorem part569 : Route 3 4 11 1 20 14 0 :=
  (Route.split 3 4 5 6 1 0 10 10 5 9 0 part437 part568)
private theorem part570 : Route 3 9 11 2 46 13 0 :=
  (Route.bc (Route.split 3 11 4 5 1 1 20 26 0 0 13 (Route.bc part569) (Route.bc part515)))
private theorem part571 : Route 3 3 9 0 1 17 3 :=
  (Route.split 3 3 4 5 0 0 0 1 8 9 3 part331 part159)
private theorem part572 : Route 3 6 9 0 2 17 6 :=
  (Route.bc (Route.split 3 9 3 3 0 0 1 1 3 3 17 (Route.bc part571) (Route.bc part571)))
private theorem part573 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part226) part227)
private theorem part574 : Route 2 4 6 0 12 0 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 2 2 0 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part474))))
private theorem part575 : Route 2 6 8 0 21 9 0 :=
  (Route.split 2 6 4 4 0 0 9 12 5 4 0 (Route.bc part573) (Route.bc part574))
private theorem part576 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part11)))
private theorem part577 : Route 2 4 6 1 10 0 3 :=
  (Route.split 2 4 3 3 0 1 6 4 0 0 3 (Route.bc part215) (Route.bc part576))
private theorem part578 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part136))))
private theorem part579 : Route 2 6 8 1 20 7 0 :=
  (Route.split 2 6 4 4 1 0 10 10 3 4 0 (Route.bc part577) (Route.bc part578))
private theorem part580 : Route 4 6 8 1 20 16 0 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 0 1 9 7 0 0 20 (Route.bc (Route.ab part575)) (Route.bc (Route.ab part579)))))
private theorem part581 : Route 6 6 8 1 20 25 0 :=
  (Route.ab (Route.bc (Route.split 6 8 2 4 0 1 9 16 0 0 20 (Route.bc (Route.ab part575)) (Route.bc (Route.ab part580)))))
private theorem part582 : Route 6 8 9 2 29 0 24 :=
  (Route.split 6 8 3 6 1 1 9 20 0 0 24 (Route.bc (Route.ab part357)) (Route.bc part581))
private theorem part583 : Route 6 9 11 2 46 30 0 :=
  (Route.split 6 9 3 8 0 2 17 29 6 24 0 (Route.bc (Route.ab part572)) (Route.bc part582))
private theorem part584 : Route 9 9 11 4 43 44 0 :=
  (Route.bc (Route.split 9 11 3 6 2 2 13 30 0 0 44 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part583))))
private theorem part585 : Route 3 4 6 0 12 0 6 :=
  (Route.split 3 4 3 3 0 0 6 6 0 0 6 (Route.bc part364) (Route.bc part364))
private theorem part586 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part106 part4)
private theorem part587 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part586))))
private theorem part588 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part226)) part587)
private theorem part589 : Route 4 4 6 1 1 11 6 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 2 4 11 (Route.bc (Route.ab part588)) (Route.bc (Route.ab part574))))
private theorem part590 : Route 4 6 7 1 1 12 11 :=
  (Route.split 4 6 3 4 0 1 0 1 6 6 11 (Route.bc (Route.ab part585)) (Route.bc part589))
private theorem part591 : Route 4 6 9 1 1 16 11 :=
  (Route.split 4 6 2 7 0 1 0 1 4 12 11 (Route.bc (Route.ab part574)) part590)
private theorem part592 : Route 4 9 12 2 2 22 15 :=
  (Route.split 4 9 6 6 1 1 1 1 11 11 15 (Route.bc part591) (Route.bc part591))
private theorem part593 : Route 4 9 18 3 3 33 14 :=
  (Route.split 4 9 6 12 1 2 1 2 11 22 14 (Route.bc part591) part592)
private theorem part594 : Route 2 2 4 0 4 4 0 :=
  (Route.split 2 2 2 2 0 0 2 2 2 2 0 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3)))
private theorem part595 : Route 2 2 7 0 7 7 0 :=
  (Route.split 2 2 3 4 0 0 3 4 3 4 0 part32 part594)
private theorem part596 : Route 2 4 7 0 14 7 0 :=
  (Route.bc (Route.split 2 7 2 2 0 0 7 7 0 0 7 (Route.bc part595) (Route.bc part595)))
private theorem part597 : Route 2 7 8 0 28 0 7 :=
  (Route.split 2 7 4 4 0 0 14 14 0 0 7 (Route.bc part596) (Route.bc part596))
private theorem part598 : Route 4 7 8 0 28 0 14 :=
  (Route.ab (Route.bc (Route.split 7 8 2 2 0 0 0 0 7 7 28 (Route.bc (Route.ab part597)) (Route.bc (Route.ab part597)))))
private theorem part599 : Route 3 3 8 0 2 14 3 :=
  (Route.split 3 3 4 4 0 0 1 1 7 7 3 part76 part76)
private theorem part600 : Route 3 7 8 1 27 1 8 :=
  (Route.bc (Route.split 3 8 3 4 0 1 14 13 3 5 1 (Route.bc (Route.ab part599)) (Route.bc part217)))
private theorem part601 : Route 5 7 8 1 27 1 15 :=
  (Route.ab (Route.bc (Route.split 7 8 2 3 0 1 0 1 7 8 27 (Route.bc (Route.ab part597)) (Route.bc (Route.ab part600)))))
private theorem part602 : Route 7 8 9 1 1 29 27 :=
  (Route.split 7 8 4 5 0 1 0 1 14 15 27 (Route.bc (Route.ab part598)) (Route.bc (Route.ab part601)))
private theorem part603 : Route 2 7 9 1 29 1 5 :=
  (Route.bc (Route.split 2 9 3 4 0 1 15 14 2 3 1 (Route.bc part22) (Route.bc part27)))
private theorem part604 : Route 7 9 10 2 2 32 28 :=
  (Route.split 7 9 2 8 1 1 1 1 5 27 28 (Route.bc (Route.ab part603)) (Route.bc part602))
private theorem part605 : Route 7 9 18 3 3 59 27 :=
  (Route.split 7 9 8 10 1 2 1 2 27 32 27 (Route.bc part602) part604)
private theorem part606 : Route 9 11 18 6 92 0 41 :=
  (Route.bc (Route.split 9 18 4 7 3 3 33 59 14 27 0 (Route.bc (Route.ab part593)) (Route.bc (Route.ab part605))))
private theorem part607 : Route 9 11 27 10 136 0 37 :=
  (Route.split 9 11 9 18 4 6 44 92 0 0 37 (Route.bc (Route.ab part584)) part606)
private theorem part608 : Route 11 18 27 20 0 126 74 :=
  (Route.bc (Route.split 11 27 9 9 10 10 0 0 37 37 126 (Route.bc (Route.ab part607)) (Route.bc (Route.ab part607))))
private theorem part609 : Route 11 27 32 36 0 131 110 :=
  (Route.split 11 27 14 18 16 20 0 0 57 74 110 (Route.bc part566) (Route.bc part608))
private theorem part610 : Route 11 27 59 69 0 238 77 :=
  (Route.split 11 27 27 32 33 36 0 0 107 131 77 part512 part609)
private theorem part611 : Route 11 15 29 19 0 132 62 :=
  (Route.split 11 15 14 15 9 10 0 0 64 68 62 (Route.bc part392) part401)
private theorem part612 : Route 11 15 30 20 0 136 61 :=
  (Route.split 11 15 15 15 10 10 0 0 68 68 61 part401 part401)
private theorem part613 : Route 11 15 59 39 0 268 42 :=
  (Route.split 11 15 29 30 19 20 0 0 132 136 42 part611 part612)
private theorem part614 : Route 11 30 59 78 0 229 84 :=
  (Route.bc (Route.split 11 59 15 15 39 39 0 0 42 42 229 (Route.bc part613) (Route.bc part613)))
private theorem part615 : Route 11 57 59 147 0 160 161 :=
  (Route.bc (Route.split 11 59 27 30 69 78 0 0 77 84 160 (Route.bc part610) (Route.bc part614)))
private theorem part616 : Route 11 59 114 307 0 307 0 :=
  (Route.split 11 59 57 57 160 147 0 0 146 161 0 (Route.bc part408) (Route.bc part615))
private theorem part617 : Route 11 114 118 614 0 0 0 :=
  (Route.split 11 114 59 59 307 307 0 0 0 0 0 (Route.bc part616) (Route.bc part616))
theorem route_11_114_118 : Route 11 114 118 614 0 0 0 := part617
private theorem part618 : Route 2 2 16 0 1 15 2 :=
  (Route.split 2 2 7 9 0 0 0 1 7 8 2 part375 part31)
private theorem part619 : Route 2 4 16 0 2 15 4 :=
  (Route.bc (Route.split 2 16 2 2 0 0 1 1 2 2 15 (Route.bc part618) (Route.bc part618)))
private theorem part620 : Route 2 6 16 0 3 15 6 :=
  (Route.bc (Route.split 2 16 2 4 0 0 1 2 2 4 15 (Route.bc part618) (Route.bc part619)))
private theorem part621 : Route 2 2 8 1 0 7 1 :=
  (Route.split 2 2 4 4 0 1 0 0 4 3 1 part30 part107)
private theorem part622 : Route 2 2 16 1 1 14 1 :=
  (Route.split 2 2 8 8 0 1 1 0 7 7 1 part212 part621)
private theorem part623 : Route 2 4 16 1 2 14 3 :=
  (Route.bc (Route.split 2 16 2 2 1 0 1 1 1 2 14 (Route.bc part622) (Route.bc part618)))
private theorem part624 : Route 2 8 16 1 4 14 7 :=
  (Route.bc (Route.split 2 16 4 4 0 1 2 2 4 3 14 (Route.bc part619) (Route.bc part623)))
private theorem part625 : Route 2 14 16 1 7 14 13 :=
  (Route.bc (Route.split 2 16 6 8 0 1 3 4 6 7 14 (Route.bc part620) (Route.bc part624)))
private theorem part626 : Route 3 8 14 2 2 18 10 :=
  (Route.bc (Route.split 3 14 4 4 1 1 1 1 5 5 18 (Route.bc part444) (Route.bc part444)))
private theorem part627 : Route 3 14 16 4 4 20 16 :=
  (Route.split 3 14 8 8 2 2 2 2 10 10 16 (Route.bc part626) (Route.bc part626))
private theorem part628 : Route 5 14 16 5 3 34 29 :=
  (Route.ab (Route.bc (Route.split 14 16 2 3 1 4 14 20 13 16 3 (Route.bc (Route.ab part625)) (Route.bc (Route.ab part627)))))
private theorem part629 : Route 2 14 16 2 8 14 11 :=
  (Route.split 2 14 8 8 1 1 4 4 7 7 11 (Route.bc part379) (Route.bc part379))
private theorem part630 : Route 3 6 8 0 2 11 9 :=
  (Route.split 3 6 4 4 0 0 0 2 6 5 9 (Route.bc part121) (Route.bc part115))
private theorem part631 : Route 3 6 16 0 4 22 9 :=
  (Route.split 3 6 8 8 0 0 2 2 11 11 9 part630 part630)
private theorem part632 : Route 3 4 8 0 0 12 6 :=
  (Route.bc (Route.split 3 8 2 2 0 0 0 0 3 3 12 (Route.bc (Route.ab part382)) (Route.bc (Route.ab part382))))
private theorem part633 : Route 3 8 8 0 0 12 12 :=
  (Route.split 3 8 4 4 0 0 0 0 6 6 12 (Route.bc part632) (Route.bc part632))
private theorem part634 : Route 3 4 4 0 4 4 5 :=
  (Route.split 3 4 2 2 0 0 2 2 2 2 5 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part150)))
private theorem part635 : Route 3 4 8 1 5 11 3 :=
  (Route.split 3 4 4 4 0 1 4 1 5 6 3 (Route.bc part634) (Route.bc part309))
private theorem part636 : Route 3 8 8 1 5 9 11 :=
  (Route.split 3 8 4 4 0 1 0 5 6 3 11 (Route.bc part632) (Route.bc part635))
private theorem part637 : Route 3 8 16 1 5 21 11 :=
  (Route.split 3 8 8 8 0 1 0 5 12 9 11 part633 part636)
private theorem part638 : Route 3 14 16 1 9 21 20 :=
  (Route.bc (Route.split 3 16 6 8 0 1 4 5 9 11 21 (Route.bc part631) (Route.bc part637)))
private theorem part639 : Route 5 14 16 3 7 35 31 :=
  (Route.ab (Route.bc (Route.split 14 16 2 3 2 1 14 21 11 20 7 (Route.bc (Route.ab part629)) (Route.bc (Route.ab part638)))))
private theorem part640 : Route 5 14 32 8 10 69 26 :=
  (Route.split 5 14 16 16 5 3 3 7 34 35 26 part628 part639)
private theorem part641 : Route 2 6 16 1 3 14 5 :=
  (Route.bc (Route.split 2 16 2 4 0 1 1 2 2 3 14 (Route.bc part618) (Route.bc part623)))
private theorem part642 : Route 2 14 16 2 7 13 12 :=
  (Route.bc (Route.split 2 16 6 8 1 1 3 4 5 7 13 (Route.bc part641) (Route.bc part624)))
private theorem part643 : Route 2 8 14 0 4 13 8 :=
  (Route.bc (Route.split 2 14 4 4 0 0 2 2 4 4 13 (Route.bc part378) (Route.bc part378)))
private theorem part644 : Route 2 14 16 1 8 15 12 :=
  (Route.split 2 14 8 8 0 1 4 4 8 7 12 (Route.bc part643) (Route.bc part379))
private theorem part645 : Route 4 14 16 3 6 28 24 :=
  (Route.ab (Route.bc (Route.split 14 16 2 2 2 1 13 15 12 12 6 (Route.bc (Route.ab part642)) (Route.bc (Route.ab part644)))))
private theorem part646 : Route 6 14 16 5 4 41 36 :=
  (Route.ab (Route.bc (Route.split 14 16 2 4 2 3 13 28 12 24 4 (Route.bc (Route.ab part642)) (Route.bc (Route.ab part645)))))
private theorem part647 : Route 6 14 32 10 8 82 31 :=
  (Route.split 6 14 16 16 5 5 4 4 41 41 31 part646 part646)
private theorem part648 : Route 11 14 32 18 0 151 57 :=
  (Route.ab (Route.bc (Route.split 14 32 5 6 8 10 69 82 26 31 0 (Route.bc (Route.ab part640)) (Route.bc (Route.ab part647)))))
private theorem part649 : Route 8 10 11 2 52 41 0 :=
  (Route.bc (Route.split 8 11 5 5 1 1 26 26 0 0 41 (Route.bc (Route.ab part537)) (Route.bc (Route.ab part537))))
private theorem part650 : Route 8 11 15 3 78 0 40 :=
  (Route.split 8 11 5 10 1 2 26 52 0 0 40 (Route.bc (Route.ab part537)) (Route.bc part649))
private theorem part651 : Route 6 9 11 1 47 32 0 :=
  (Route.bc (Route.split 6 11 4 5 0 1 22 25 0 0 32 (Route.bc (Route.ab part341)) (Route.bc (Route.ab part251))))
private theorem part652 : Route 9 9 11 3 45 45 0 :=
  (Route.bc (Route.split 9 11 3 6 2 1 13 32 0 0 45 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part651))))
private theorem part653 : Route 9 11 15 4 77 0 44 :=
  (Route.split 9 11 6 9 1 3 32 45 0 0 44 (Route.bc (Route.ab part651)) (Route.bc part652))
private theorem part654 : Route 11 15 17 7 0 84 74 :=
  (Route.split 11 15 8 9 3 4 0 0 40 44 74 (Route.bc (Route.ab part650)) (Route.bc (Route.ab part653)))
private theorem part655 : Route 11 15 32 17 0 152 64 :=
  (Route.split 11 15 15 17 10 7 0 0 68 84 64 part401 part654)
private theorem part656 : Route 11 29 32 35 0 134 121 :=
  (Route.bc (Route.split 11 32 14 15 18 17 0 0 57 64 134 (Route.bc part648) (Route.bc part655)))
private theorem part657 : Route 5 8 11 1 4 25 18 :=
  (Route.split 5 8 3 8 0 1 3 1 6 19 18 (Route.bc (Route.ab part79)) (Route.bc part462))
private theorem part658 : Route 5 8 19 2 5 44 17 :=
  (Route.split 5 8 8 11 1 1 1 4 19 25 17 (Route.bc part462) part657)
private theorem part659 : Route 5 16 19 4 10 42 34 :=
  (Route.bc (Route.split 5 19 8 8 2 2 5 5 17 17 42 (Route.bc part658) (Route.bc part658)))
private theorem part660 : Route 3 4 16 1 1 22 5 :=
  (Route.split 3 4 8 8 0 1 0 1 12 10 5 part632 part387)
private theorem part661 : Route 4 5 16 1 37 1 9 :=
  (Route.bc (Route.split 4 16 2 3 0 1 15 22 4 5 1 (Route.bc (Route.ab part619)) (Route.bc (Route.ab part660))))
private theorem part662 : Route 5 8 16 2 2 36 18 :=
  (Route.bc (Route.split 5 16 4 4 1 1 1 1 9 9 36 (Route.bc (Route.ab part661)) (Route.bc (Route.ab part661))))
private theorem part663 : Route 5 12 16 3 3 35 27 :=
  (Route.bc (Route.split 5 16 4 8 1 2 1 2 9 18 35 (Route.bc (Route.ab part661)) (Route.bc part662)))
private theorem part664 : Route 5 16 20 5 5 45 33 :=
  (Route.split 5 16 8 12 2 3 2 3 18 27 33 (Route.bc part662) (Route.bc part663))
private theorem part665 : Route 5 16 39 9 15 87 29 :=
  (Route.split 5 16 19 20 4 5 10 5 42 45 29 part659 part664)
private theorem part666 : Route 5 8 16 2 2 38 17 :=
  (Route.split 5 8 8 8 1 1 1 1 19 19 17 (Route.bc part462) (Route.bc part462))
private theorem part667 : Route 5 8 23 5 4 51 14 :=
  (Route.split 5 8 9 14 2 3 3 1 19 32 14 part89 part463)
private theorem part668 : Route 5 8 39 7 6 89 12 :=
  (Route.split 5 8 16 23 2 5 2 4 38 51 12 part666 part667)
private theorem part669 : Route 5 16 39 14 12 82 24 :=
  (Route.bc (Route.split 5 39 8 8 7 7 6 6 12 12 82 (Route.bc part668) (Route.bc part668)))
private theorem part670 : Route 5 32 39 23 27 73 53 :=
  (Route.bc (Route.split 5 39 16 16 9 14 15 12 29 24 73 (Route.bc part665) (Route.bc part669)))
private theorem part671 : Route 4 4 6 0 0 12 8 :=
  (Route.bc (Route.split 4 6 2 2 0 0 0 0 4 4 12 (Route.bc (Route.ab part574)) (Route.bc (Route.ab part574))))
private theorem part672 : Route 4 6 8 1 1 14 11 :=
  (Route.split 4 6 4 4 0 1 0 1 8 6 11 (Route.bc part671) (Route.bc part589))
private theorem part673 : Route 4 4 4 0 0 8 8 :=
  (Route.split 4 4 2 2 0 0 0 0 4 4 8 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part295)))
private theorem part674 : Route 4 4 8 0 1 15 8 :=
  (Route.split 4 4 4 4 0 0 0 1 8 7 8 part673 part298)
private theorem part675 : Route 4 8 10 1 2 19 14 :=
  (Route.split 4 8 4 6 0 1 1 1 8 11 14 (Route.bc part674) (Route.bc part672))
private theorem part676 : Route 4 8 16 2 3 30 13 :=
  (Route.split 4 8 6 10 1 1 1 2 11 19 13 (Route.bc part672) part675)
private theorem part677 : Route 6 8 16 3 2 44 20 :=
  (Route.ab (Route.bc (Route.split 8 16 2 4 1 2 14 30 7 13 2 (Route.bc (Route.ab part624)) (Route.bc (Route.ab part676)))))
private theorem part678 : Route 4 6 6 0 18 0 12 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 0 0 6 6 18 (Route.bc (Route.ab part233)) (Route.bc (Route.ab part233)))))
private theorem part679 : Route 4 6 11 1 31 0 11 :=
  (Route.split 4 6 5 6 1 0 13 18 0 0 11 (Route.bc part199) part678)
private theorem part680 : Route 6 8 11 2 0 30 22 :=
  (Route.bc (Route.split 6 11 4 4 1 1 0 0 11 11 30 (Route.bc (Route.ab part679)) (Route.bc (Route.ab part679))))
private theorem part681 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part539)))
private theorem part682 : Route 2 3 5 0 9 1 2 :=
  (Route.split 2 3 2 3 0 0 4 5 0 1 2 (Route.bc (Route.ab part16)) part681)
private theorem part683 : Route 2 5 6 0 15 5 1 :=
  (Route.split 2 5 3 3 0 0 6 9 3 2 1 (Route.bc part35) (Route.bc part682))
private theorem part684 : Route 4 5 6 0 15 11 1 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 5 0 1 15 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part683)))))
private theorem part685 : Route 4 6 6 1 16 1 10 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 7 5 5 1 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part52))))
private theorem part686 : Route 4 6 11 1 31 2 10 :=
  (Route.split 4 6 5 6 0 1 15 16 1 1 10 (Route.bc part684) part685)
private theorem part687 : Route 6 8 11 2 2 30 21 :=
  (Route.bc (Route.split 6 11 4 4 1 1 2 0 10 11 30 (Route.bc (Route.ab part686)) (Route.bc (Route.ab part679))))
private theorem part688 : Route 6 11 16 4 2 43 28 :=
  (Route.split 6 11 8 8 2 2 0 2 22 21 28 (Route.bc part680) (Route.bc part687))
private theorem part689 : Route 6 16 19 7 4 48 40 :=
  (Route.split 6 16 8 11 3 4 2 2 20 28 40 (Route.bc part677) (Route.bc part688))
private theorem part690 : Route 2 4 6 0 11 5 1 :=
  (Route.split 2 4 2 4 0 0 3 8 2 3 1 (Route.bc (Route.ab part5)) (Route.bc part297))
private theorem part691 : Route 4 4 6 0 10 11 2 :=
  (Route.bc (Route.split 4 6 2 2 0 0 5 5 1 1 11 (Route.bc (Route.ab part690)) (Route.bc (Route.ab part690))))
private theorem part692 : Route 4 6 8 1 21 2 10 :=
  (Route.split 4 6 4 4 0 1 10 11 2 0 10 (Route.bc part691) (Route.bc (Route.ab part177)))
private theorem part693 : Route 5 6 8 1 21 1 14 :=
  (Route.split 5 6 3 5 0 1 9 12 0 1 14 (Route.bc (Route.ab part284)) (Route.bc part196))
private theorem part694 : Route 6 8 9 2 3 24 20 :=
  (Route.split 6 8 4 5 1 1 2 1 10 14 20 (Route.bc (Route.ab part692)) (Route.bc (Route.ab part693)))
private theorem part695 : Route 4 4 6 0 12 12 0 :=
  (Route.bc (Route.split 4 6 2 2 0 0 6 6 0 0 12 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part176))))
private theorem part696 : Route 4 6 9 1 25 0 11 :=
  (Route.split 4 6 4 5 0 1 12 13 0 0 11 (Route.bc part695) (Route.bc part199))
private theorem part697 : Route 6 8 9 2 0 24 22 :=
  (Route.bc (Route.split 6 9 4 4 1 1 0 0 11 11 24 (Route.bc (Route.ab part696)) (Route.bc (Route.ab part696))))
private theorem part698 : Route 6 9 16 4 3 42 22 :=
  (Route.split 6 9 8 8 2 2 3 0 20 22 22 (Route.bc part694) (Route.bc part697))
private theorem part699 : Route 4 5 6 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 6 0 0 15 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part193)))))
private theorem part700 : Route 5 6 8 0 24 0 15 :=
  (Route.split 5 6 4 4 0 0 12 12 0 0 15 (Route.bc (Route.ab part699)) (Route.bc (Route.ab part699)))
private theorem part701 : Route 5 6 16 1 45 1 14 :=
  (Route.split 5 6 8 8 1 0 21 24 1 0 14 part693 part700)
private theorem part702 : Route 1 6 6 0 18 0 3 :=
  (Route.split 1 6 3 3 0 0 9 9 0 0 3 (Route.bc part169) (Route.bc part169))
private theorem part703 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part226)) part297)
private theorem part704 : Route 2 6 6 0 18 1 5 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 13 2 3 1 (Route.bc (Route.ab part136)) (Route.bc part703)))
private theorem part705 : Route 3 6 6 0 18 1 8 :=
  (Route.ab (Route.bc (Route.split 6 6 1 2 0 0 0 1 3 5 18 (Route.bc (Route.ab part702)) (Route.bc (Route.ab part704)))))
private theorem part706 : Route 5 6 6 0 18 1 14 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 0 0 0 1 6 8 18 (Route.bc (Route.ab part233)) (Route.bc (Route.ab part705)))))
private theorem part707 : Route 5 6 16 2 44 3 12 :=
  (Route.split 5 6 6 10 0 2 18 26 1 2 12 part706 part168)
private theorem part708 : Route 6 10 16 3 4 43 26 :=
  (Route.bc (Route.split 6 16 5 5 1 2 1 3 14 12 43 (Route.bc (Route.ab part701)) (Route.bc (Route.ab part707))))
private theorem part709 : Route 6 16 19 7 7 48 39 :=
  (Route.split 6 16 9 10 4 3 3 4 22 26 39 (Route.bc part698) (Route.bc part708))
private theorem part710 : Route 6 19 32 14 11 79 41 :=
  (Route.split 6 19 16 16 7 7 4 7 40 39 41 (Route.bc part689) (Route.bc part709))
private theorem part711 : Route 6 16 20 6 8 52 40 :=
  (Route.split 6 16 10 10 3 3 4 4 26 26 40 (Route.bc part708) (Route.bc part708))
private theorem part712 : Route 3 8 16 2 2 21 10 :=
  (Route.bc (Route.split 3 16 4 4 1 1 1 1 5 5 21 (Route.bc part660) (Route.bc part660)))
private theorem part713 : Route 3 12 16 3 3 20 15 :=
  (Route.bc (Route.split 3 16 4 8 1 2 1 2 5 10 20 (Route.bc part660) (Route.bc part712)))
private theorem part714 : Route 3 6 12 0 2 17 9 :=
  (Route.split 3 6 6 6 0 0 0 2 9 8 9 part427 part116)
private theorem part715 : Route 3 10 12 1 3 16 14 :=
  (Route.bc (Route.split 3 12 4 6 1 0 1 2 5 9 16 (Route.bc part122) (Route.bc part714)))
private theorem part716 : Route 3 12 16 1 5 23 16 :=
  (Route.split 3 12 6 10 0 1 2 3 9 14 16 (Route.bc part714) (Route.bc part715))
private theorem part717 : Route 6 12 16 4 2 43 31 :=
  (Route.ab (Route.bc (Route.split 12 16 3 3 3 1 20 23 15 16 2 (Route.bc (Route.ab part713)) (Route.bc (Route.ab part716)))))
private theorem part718 : Route 6 16 20 7 4 51 40 :=
  (Route.split 6 16 8 12 3 4 2 2 20 31 40 (Route.bc part677) (Route.bc part717))
private theorem part719 : Route 6 20 32 13 12 80 45 :=
  (Route.split 6 20 16 16 6 7 8 4 40 40 45 (Route.bc part711) (Route.bc part718))
private theorem part720 : Route 6 32 39 27 23 86 66 :=
  (Route.split 6 32 19 20 14 13 11 12 41 45 66 (Route.bc part710) (Route.bc part719))
private theorem part721 : Route 11 32 39 50 0 159 119 :=
  (Route.ab (Route.bc (Route.split 32 39 5 6 23 27 73 86 53 66 0 (Route.bc (Route.ab part670)) (Route.bc (Route.ab part720)))))
private theorem part722 : Route 11 32 68 85 0 280 84 :=
  (Route.split 11 32 29 39 35 50 0 0 121 159 84 (Route.bc part656) part721)
private theorem part723 : Route 8 11 17 5 85 0 38 :=
  (Route.split 8 11 7 10 3 2 33 52 0 0 38 (Route.bc (Route.ab part338)) (Route.bc part649))
private theorem part724 : Route 11 16 17 10 0 80 76 :=
  (Route.bc (Route.split 11 17 8 8 5 5 0 0 38 38 80 (Route.bc (Route.ab part723)) (Route.bc (Route.ab part723))))
private theorem part725 : Route 11 17 32 20 0 152 70 :=
  (Route.split 11 17 16 16 10 10 0 0 76 76 70 (Route.bc part724) (Route.bc part724))
private theorem part726 : Route 11 32 34 40 0 140 132 :=
  (Route.split 11 32 17 17 20 20 0 0 70 70 132 (Route.bc part725) (Route.bc part725))
private theorem part727 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part212) (Route.bc part212)))
private theorem part728 : Route 2 8 8 0 4 7 8 :=
  (Route.bc (Route.split 2 8 4 4 0 0 2 2 4 4 7 (Route.bc part727) (Route.bc part727)))
private theorem part729 : Route 3 8 8 2 2 9 10 :=
  (Route.bc (Route.split 3 8 4 4 1 1 1 1 5 5 9 (Route.bc part387) (Route.bc part387)))
private theorem part730 : Route 5 8 8 2 2 17 17 :=
  (Route.ab (Route.bc (Route.split 8 8 2 3 0 2 7 10 8 9 2 (Route.bc (Route.ab part728)) (Route.bc (Route.ab (Route.bc part729))))))
private theorem part731 : Route 5 8 16 3 3 36 16 :=
  (Route.split 5 8 8 8 2 1 2 1 17 19 16 part730 (Route.bc part462))
private theorem part732 : Route 2 8 10 0 4 9 8 :=
  (Route.bc (Route.split 2 10 4 4 0 0 2 2 4 4 9 (Route.bc part47) (Route.bc part47)))
private theorem part733 : Route 3 8 10 1 3 14 10 :=
  (Route.split 3 8 4 6 1 0 1 2 5 9 10 (Route.bc part387) (Route.bc part630))
private theorem part734 : Route 5 8 10 1 3 23 18 :=
  (Route.ab (Route.bc (Route.split 8 10 2 3 0 1 9 14 8 10 3 (Route.bc (Route.ab part732)) (Route.bc (Route.ab part733)))))
private theorem part735 : Route 5 8 10 1 1 23 19 :=
  (Route.split 5 8 4 6 0 1 0 1 10 13 19 (Route.bc (Route.ab part461)) (Route.bc part459))
private theorem part736 : Route 5 10 16 2 4 37 22 :=
  (Route.split 5 10 8 8 1 1 3 1 18 19 22 (Route.bc part734) (Route.bc part735))
private theorem part737 : Route 5 16 18 5 7 38 34 :=
  (Route.split 5 16 8 10 3 2 3 4 16 22 34 (Route.bc part731) (Route.bc part736))
private theorem part738 : Route 1 2 9 0 9 0 1 :=
  (Route.split 1 2 4 5 0 0 4 5 0 0 1 part373 part44)
private theorem part739 : Route 2 2 9 0 0 9 2 :=
  (Route.bc (Route.split 2 9 1 1 0 0 0 0 1 1 9 (Route.bc (Route.ab part738)) (Route.bc (Route.ab part738))))
private theorem part740 : Route 2 2 18 0 1 17 2 :=
  (Route.split 2 2 9 9 0 0 0 1 9 8 2 part739 part31)
private theorem part741 : Route 2 4 18 0 2 17 4 :=
  (Route.bc (Route.split 2 18 2 2 0 0 1 1 2 2 17 (Route.bc part740) (Route.bc part740)))
private theorem part742 : Route 2 2 9 1 0 8 1 :=
  (Route.split 2 2 4 5 0 1 0 0 4 4 1 part30 part12)
private theorem part743 : Route 2 2 18 1 1 16 1 :=
  (Route.split 2 2 9 9 1 0 0 1 8 8 1 part742 part31)
private theorem part744 : Route 2 4 18 1 2 16 3 :=
  (Route.bc (Route.split 2 18 2 2 1 0 1 1 1 2 16 (Route.bc part743) (Route.bc part740)))
private theorem part745 : Route 2 8 18 1 4 16 7 :=
  (Route.bc (Route.split 2 18 4 4 0 1 2 2 4 3 16 (Route.bc part741) (Route.bc part744)))
private theorem part746 : Route 2 8 18 0 4 17 8 :=
  (Route.bc (Route.split 2 18 4 4 0 0 2 2 4 4 17 (Route.bc part741) (Route.bc part741)))
private theorem part747 : Route 2 16 18 1 8 16 15 :=
  (Route.bc (Route.split 2 18 8 8 1 0 4 4 7 8 16 (Route.bc part745) (Route.bc part746)))
private theorem part748 : Route 3 6 8 0 0 12 9 :=
  (Route.split 3 6 4 4 0 0 0 0 6 6 9 (Route.bc part121) (Route.bc part121))
private theorem part749 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part271)) part1)
private theorem part750 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part749) (Route.bc part14)))
private theorem part751 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part750)) (Route.bc part32))
private theorem part752 : Route 2 3 6 1 8 0 2 :=
  (Route.split 2 3 3 3 1 0 3 5 0 0 2 part38 part751)
private theorem part753 : Route 3 4 6 1 0 8 5 :=
  (Route.bc (Route.split 3 6 2 2 0 1 0 0 3 2 8 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part752))))
private theorem part754 : Route 3 6 8 1 2 10 8 :=
  (Route.split 3 6 4 4 0 1 2 0 5 5 8 (Route.bc part115) (Route.bc part753))
private theorem part755 : Route 3 6 16 1 2 22 8 :=
  (Route.split 3 6 8 8 0 1 0 2 12 10 8 part748 part754)
private theorem part756 : Route 3 10 16 2 3 21 13 :=
  (Route.bc (Route.split 3 16 4 6 1 1 1 2 5 8 21 (Route.bc part660) (Route.bc part755)))
private theorem part757 : Route 3 16 18 4 5 23 19 :=
  (Route.split 3 16 8 10 2 2 2 3 10 13 19 (Route.bc part712) (Route.bc part756))
private theorem part758 : Route 5 16 18 5 4 39 34 :=
  (Route.ab (Route.bc (Route.split 16 18 2 3 1 4 16 23 15 19 4 (Route.bc (Route.ab part747)) (Route.bc (Route.ab part757)))))
private theorem part759 : Route 5 16 36 10 11 77 29 :=
  (Route.split 5 16 18 18 5 5 7 4 38 39 29 part737 part758)
private theorem part760 : Route 1 6 7 0 21 0 3 :=
  (Route.split 1 6 3 4 0 0 9 12 0 0 3 (Route.bc part169) (Route.bc part182))
private theorem part761 : Route 2 6 7 0 21 0 6 :=
  (Route.ab (Route.bc (Route.split 6 7 1 1 0 0 0 0 3 3 21 (Route.bc (Route.ab part760)) (Route.bc (Route.ab part760)))))
private theorem part762 : Route 4 6 7 0 21 0 12 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 0 0 0 0 6 6 21 (Route.bc (Route.ab part761)) (Route.bc (Route.ab part761)))))
private theorem part763 : Route 6 7 8 0 0 24 21 :=
  (Route.split 6 7 4 4 0 0 0 0 12 12 21 (Route.bc (Route.ab part762)) (Route.bc (Route.ab part762)))
private theorem part764 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part104) (Route.bc part108)))
private theorem part765 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part766 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part765))))
private theorem part767 : Route 4 4 7 1 2 14 5 :=
  (Route.split 4 4 3 4 1 0 1 1 5 9 5 (Route.bc (Route.ab part216)) (Route.bc part766))
private theorem part768 : Route 4 6 7 2 19 1 8 :=
  (Route.bc (Route.split 4 7 2 4 1 1 5 14 3 5 1 (Route.bc (Route.ab part764)) (Route.bc (Route.ab part767))))
private theorem part769 : Route 6 7 8 2 1 20 19 :=
  (Route.split 6 7 4 4 2 0 1 0 8 12 19 (Route.bc (Route.ab part768)) (Route.bc (Route.ab part762)))
private theorem part770 : Route 6 7 16 2 1 44 19 :=
  (Route.split 6 7 8 8 0 2 0 1 24 20 19 part763 part769)
private theorem part771 : Route 6 16 17 5 5 45 41 :=
  (Route.split 6 16 7 10 2 3 1 4 19 26 41 (Route.bc part770) (Route.bc part708))
private theorem part772 : Route 4 6 16 2 44 0 10 :=
  (Route.bc (Route.split 4 16 3 3 1 1 22 22 5 5 0 (Route.bc (Route.ab part660)) (Route.bc (Route.ab part660))))
private theorem part773 : Route 6 9 16 3 1 43 24 :=
  (Route.bc (Route.split 6 16 4 5 2 1 0 1 10 14 43 (Route.bc (Route.ab part772)) (Route.bc (Route.ab part701))))
private theorem part774 : Route 6 16 19 6 5 50 40 :=
  (Route.split 6 16 9 10 3 3 1 4 24 26 40 (Route.bc part773) (Route.bc part708))
private theorem part775 : Route 6 16 36 11 10 95 35 :=
  (Route.split 6 16 17 19 5 6 5 5 45 50 35 part771 part774)
private theorem part776 : Route 11 16 36 21 0 172 64 :=
  (Route.ab (Route.bc (Route.split 16 36 5 6 10 11 77 95 29 35 0 (Route.bc (Route.ab part759)) (Route.bc (Route.ab part775)))))
private theorem part777 : Route 5 6 9 3 0 18 12 :=
  (Route.bc (Route.split 5 9 2 4 1 2 0 0 4 8 18 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part70))))
private theorem part778 : Route 4 5 12 0 30 0 10 :=
  (Route.split 4 5 6 6 0 0 15 15 0 0 10 part83 part83)
private theorem part779 : Route 2 5 12 0 30 0 5 :=
  (Route.split 2 5 6 6 0 0 15 15 0 0 5 part82 part82)
private theorem part780 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 1 0 0 0 2 3 2 part432 part239)
private theorem part781 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part239 part34)
private theorem part782 : Route 2 3 12 1 3 9 2 :=
  (Route.split 2 3 6 6 1 0 0 3 5 4 2 part780 part781)
private theorem part783 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part158) (Route.bc part158))
private theorem part784 : Route 3 3 12 0 4 20 3 :=
  (Route.split 3 3 6 6 0 0 2 2 10 10 3 part783 part783)
private theorem part785 : Route 3 5 12 1 29 3 5 :=
  (Route.bc (Route.split 3 12 2 3 1 0 9 20 2 3 3 (Route.bc (Route.ab part782)) (Route.bc (Route.ab part784))))
private theorem part786 : Route 5 5 12 1 3 29 10 :=
  (Route.bc (Route.split 5 12 2 3 0 1 0 3 5 5 29 (Route.bc (Route.ab part779)) (Route.bc (Route.ab part785))))
private theorem part787 : Route 5 9 12 1 3 29 20 :=
  (Route.bc (Route.split 5 12 4 5 0 1 0 3 10 10 29 (Route.bc (Route.ab part778)) (Route.bc part786)))
private theorem part788 : Route 5 9 18 4 3 41 17 :=
  (Route.split 5 9 6 12 3 1 0 3 12 29 17 (Route.bc part777) part787)
private theorem part789 : Route 3 4 9 1 1 16 3 :=
  (Route.split 3 4 4 5 0 1 0 1 8 8 3 (Route.bc part333) part165)
private theorem part790 : Route 3 7 9 1 2 16 6 :=
  (Route.bc (Route.split 3 9 3 4 0 1 1 1 3 3 16 (Route.bc part571) (Route.bc part789)))
private theorem part791 : Route 3 6 7 0 2 13 6 :=
  (Route.bc (Route.split 3 7 3 3 0 0 1 1 3 3 13 (Route.bc part311) (Route.bc part311)))
private theorem part792 : Route 3 7 9 0 3 9 13 :=
  (Route.split 3 7 3 6 0 0 1 2 3 6 13 (Route.bc part311) (Route.bc part791))
private theorem part793 : Route 6 7 9 1 2 25 19 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 0 16 9 6 13 2 (Route.bc (Route.ab part790)) (Route.bc (Route.ab part792)))))
private theorem part794 : Route 6 9 11 2 2 30 24 :=
  (Route.split 6 9 4 7 1 1 0 2 11 19 24 (Route.bc (Route.ab part696)) (Route.bc part793))
private theorem part795 : Route 6 9 18 3 4 49 23 :=
  (Route.split 6 9 7 11 1 2 2 2 19 30 23 (Route.bc part793) part794)
private theorem part796 : Route 9 11 18 7 90 0 40 :=
  (Route.bc (Route.split 9 18 5 6 4 3 41 49 17 23 0 (Route.bc (Route.ab part788)) (Route.bc (Route.ab part795))))
private theorem part797 : Route 9 11 12 3 62 0 45 :=
  (Route.split 9 11 6 6 1 2 32 30 0 0 45 (Route.bc (Route.ab part651)) (Route.bc (Route.ab part583)))
private theorem part798 : Route 9 11 18 5 92 0 43 :=
  (Route.split 9 11 6 12 2 3 30 62 0 0 43 (Route.bc (Route.ab part583)) part797)
private theorem part799 : Route 11 18 18 12 0 83 85 :=
  (Route.split 11 18 9 9 7 5 0 0 40 43 85 (Route.bc (Route.ab part796)) (Route.bc (Route.ab part798)))
private theorem part800 : Route 9 11 18 7 88 0 41 :=
  (Route.split 9 11 9 9 3 4 45 43 0 0 41 (Route.bc part652) (Route.bc part584))
private theorem part801 : Route 11 18 18 14 0 81 82 :=
  (Route.bc (Route.split 11 18 9 9 7 7 0 0 41 41 81 (Route.bc (Route.ab part800)) (Route.bc (Route.ab part800))))
private theorem part802 : Route 11 18 36 26 0 167 69 :=
  (Route.split 11 18 18 18 12 14 0 0 85 82 69 (Route.bc part799) (Route.bc part801))
private theorem part803 : Route 11 34 36 47 0 146 133 :=
  (Route.bc (Route.split 11 36 16 18 21 26 0 0 64 69 146 (Route.bc part776) (Route.bc part802)))
private theorem part804 : Route 11 34 68 87 0 278 93 :=
  (Route.split 11 34 32 36 40 47 0 0 132 146 93 (Route.bc part726) part803)
private theorem part805 : Route 11 66 68 172 0 193 177 :=
  (Route.bc (Route.split 11 68 32 34 85 87 0 0 84 93 193 (Route.bc part722) (Route.bc part804)))
private theorem part806 : Route 6 6 11 2 29 30 0 :=
  (Route.ab (Route.bc (Route.split 6 11 3 3 1 1 15 15 0 0 29 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part358)))))
private theorem part807 : Route 6 11 15 4 75 0 28 :=
  (Route.split 6 11 6 9 2 2 29 46 0 0 28 (Route.bc part806) (Route.bc part583))
private theorem part808 : Route 2 5 18 0 45 0 5 :=
  (Route.split 2 5 8 10 0 0 20 25 0 0 5 part93 part419)
private theorem part809 : Route 2 3 10 0 15 0 3 :=
  (Route.split 2 3 4 6 0 0 6 9 0 0 3 part33 part112)
private theorem part810 : Route 2 3 18 0 27 0 3 :=
  (Route.split 2 3 8 10 0 0 12 15 0 0 3 part382 part809)
private theorem part811 : Route 2 6 18 0 54 0 6 :=
  (Route.bc (Route.split 2 18 3 3 0 0 27 27 3 3 0 (Route.bc part810) (Route.bc part810)))
private theorem part812 : Route 2 11 18 0 99 0 11 :=
  (Route.bc (Route.split 2 18 5 6 0 0 45 54 5 6 0 (Route.bc part808) (Route.bc part811)))
private theorem part813 : Route 2 2 18 0 2 16 2 :=
  (Route.split 2 2 9 9 0 0 1 1 8 8 2 part31 part31)
private theorem part814 : Route 2 3 18 1 24 1 2 :=
  (Route.split 2 3 9 9 1 0 12 12 0 1 2 part40 part36)
private theorem part815 : Route 2 5 18 1 40 1 4 :=
  (Route.bc (Route.split 2 18 2 3 0 1 16 24 2 2 1 (Route.bc (Route.ab part813)) (Route.bc part814)))
private theorem part816 : Route 1 3 9 0 18 0 1 :=
  (Route.split 1 3 4 5 0 0 8 10 0 0 1 part528 part56)
private theorem part817 : Route 2 3 9 0 18 0 2 :=
  (Route.ab (Route.bc (Route.split 3 9 1 1 0 0 0 0 1 1 18 (Route.bc (Route.ab part816)) (Route.bc (Route.ab part816)))))
private theorem part818 : Route 2 3 18 0 33 2 2 :=
  (Route.split 2 3 9 9 0 0 18 15 0 2 2 part817 part22)
private theorem part819 : Route 2 6 18 1 57 1 4 :=
  (Route.bc (Route.split 2 18 3 3 1 0 24 33 2 2 1 (Route.bc part814) (Route.bc part818)))
private theorem part820 : Route 2 11 18 2 97 0 8 :=
  (Route.bc (Route.split 2 18 5 6 1 1 40 57 4 4 0 (Route.bc part815) (Route.bc part819)))
private theorem part821 : Route 4 11 18 2 97 0 19 :=
  (Route.ab (Route.bc (Route.split 11 18 2 2 2 0 0 0 8 11 97 (Route.bc (Route.ab part820)) (Route.bc (Route.ab part812)))))
private theorem part822 : Route 6 11 18 2 97 0 30 :=
  (Route.ab (Route.bc (Route.split 11 18 2 4 0 2 0 0 11 19 97 (Route.bc (Route.ab part812)) (Route.bc (Route.ab part821)))))
private theorem part823 : Route 6 11 33 6 172 0 26 :=
  (Route.split 6 11 15 18 4 2 75 97 0 0 26 part807 part822)
private theorem part824 : Route 9 11 33 9 169 0 39 :=
  (Route.split 9 11 15 18 4 5 77 92 0 0 39 part653 part798)
private theorem part825 : Route 11 15 33 15 0 163 65 :=
  (Route.bc (Route.split 11 33 6 9 6 9 0 0 26 39 163 (Route.bc (Route.ab part823)) (Route.bc (Route.ab part824))))
private theorem part826 : Route 11 18 33 18 0 160 78 :=
  (Route.bc (Route.split 11 33 9 9 9 9 0 0 39 39 160 (Route.bc (Route.ab part824)) (Route.bc (Route.ab part824))))
private theorem part827 : Route 11 33 33 33 0 143 145 :=
  (Route.split 11 33 15 18 15 18 0 0 65 78 145 (Route.bc part825) (Route.bc part826))
private theorem part828 : Route 2 2 15 1 1 13 1 :=
  (Route.split 2 2 7 8 0 1 1 0 6 7 1 part104 part621)
private theorem part829 : Route 1 3 7 0 14 0 1 :=
  (Route.split 1 3 3 4 0 0 6 8 0 0 1 part55 part528)
private theorem part830 : Route 2 3 7 0 14 0 2 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 0 0 1 1 14 (Route.bc (Route.ab part829)) (Route.bc (Route.ab part829)))))
private theorem part831 : Route 2 3 8 0 13 2 2 :=
  (Route.split 2 3 4 4 0 0 8 5 0 2 2 part17 part150)
private theorem part832 : Route 2 3 15 0 27 2 2 :=
  (Route.split 2 3 7 8 0 0 14 13 0 2 2 part830 part831)
private theorem part833 : Route 2 5 15 1 40 1 3 :=
  (Route.bc (Route.split 2 15 2 3 1 0 13 27 1 2 1 (Route.bc (Route.ab part828)) (Route.bc part832)))
private theorem part834 : Route 2 2 15 0 2 13 2 :=
  (Route.split 2 2 7 8 0 0 1 1 6 7 2 part104 part212)
private theorem part835 : Route 2 4 15 1 26 1 3 :=
  (Route.bc (Route.split 2 15 2 2 0 1 13 13 2 1 1 (Route.bc (Route.ab part834)) (Route.bc (Route.ab part828))))
private theorem part836 : Route 2 6 15 1 39 1 5 :=
  (Route.bc (Route.split 2 15 2 4 0 1 13 26 2 3 1 (Route.bc (Route.ab part834)) (Route.bc part835)))
private theorem part837 : Route 2 11 15 2 79 0 8 :=
  (Route.bc (Route.split 2 15 5 6 1 1 40 39 3 5 0 (Route.bc part833) (Route.bc part836)))
private theorem part838 : Route 4 11 15 4 77 0 16 :=
  (Route.ab (Route.bc (Route.split 11 15 2 2 2 2 0 0 8 8 77 (Route.bc (Route.ab part837)) (Route.bc (Route.ab part837)))))
private theorem part839 : Route 3 11 15 3 78 0 12 :=
  (Route.split 3 11 6 9 1 2 32 46 0 0 12 (Route.bc part250) (Route.bc part570))
private theorem part840 : Route 5 11 15 5 76 0 20 :=
  (Route.ab (Route.bc (Route.split 11 15 2 3 2 3 0 0 8 12 76 (Route.bc (Route.ab part837)) (Route.bc (Route.ab part839)))))
private theorem part841 : Route 9 11 15 9 72 0 36 :=
  (Route.ab (Route.bc (Route.split 11 15 4 5 4 5 0 0 16 20 72 (Route.bc (Route.ab part838)) (Route.bc (Route.ab part840)))))
private theorem part842 : Route 11 15 18 13 0 80 68 :=
  (Route.split 11 15 9 9 4 9 0 0 44 36 68 (Route.bc (Route.ab part653)) (Route.bc (Route.ab part841)))
private theorem part843 : Route 3 11 12 2 60 0 14 :=
  (Route.split 3 11 6 6 1 1 30 30 0 0 14 (Route.bc part358) (Route.bc part358))
private theorem part844 : Route 3 11 18 3 90 0 13 :=
  (Route.split 3 11 6 12 1 2 30 60 0 0 13 (Route.bc part358) part843)
private theorem part845 : Route 6 10 11 2 50 31 0 :=
  (Route.bc (Route.split 6 11 5 5 1 1 25 25 0 0 31 (Route.bc (Route.ab part251)) (Route.bc (Route.ab part251))))
private theorem part846 : Route 6 11 18 4 89 0 29 :=
  (Route.split 6 11 8 10 2 2 39 50 0 0 29 (Route.bc part395) (Route.bc part845))
private theorem part847 : Route 9 11 18 7 86 0 42 :=
  (Route.ab (Route.bc (Route.split 11 18 3 6 3 4 0 0 13 29 86 (Route.bc (Route.ab part844)) (Route.bc (Route.ab part846)))))
private theorem part848 : Route 6 9 11 3 45 28 0 :=
  (Route.bc (Route.split 6 11 3 6 1 2 15 30 0 0 28 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part806))))
private theorem part849 : Route 9 9 11 5 41 43 0 :=
  (Route.bc (Route.split 9 11 3 6 2 3 13 28 0 0 43 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part848))))
private theorem part850 : Route 9 11 18 9 84 0 39 :=
  (Route.split 9 11 9 9 4 5 43 41 0 0 39 (Route.bc part584) (Route.bc part849))
private theorem part851 : Route 11 18 18 16 0 77 81 :=
  (Route.bc (Route.split 11 18 9 9 7 9 0 0 42 39 77 (Route.bc (Route.ab part847)) (Route.bc (Route.ab part850))))
private theorem part852 : Route 11 18 33 29 0 149 64 :=
  (Route.split 11 18 15 18 13 16 0 0 68 81 64 (Route.bc part842) (Route.bc part851))
private theorem part853 : Route 11 33 33 44 0 129 134 :=
  (Route.split 11 33 15 18 15 29 0 0 65 64 134 (Route.bc part825) (Route.bc part852))
private theorem part854 : Route 11 33 66 77 0 272 101 :=
  (Route.split 11 33 33 33 33 44 0 0 143 129 101 part827 part853)
private theorem part855 : Route 9 11 15 5 75 0 43 :=
  (Route.split 9 11 6 9 2 3 30 45 0 0 43 (Route.bc (Route.ab part583)) (Route.bc part652))
private theorem part856 : Route 9 11 33 12 163 0 36 :=
  (Route.split 9 11 15 18 5 7 75 88 0 0 36 part855 part800)
private theorem part857 : Route 9 11 15 6 73 0 42 :=
  (Route.split 9 11 6 9 2 4 30 43 0 0 42 (Route.bc (Route.ab part583)) (Route.bc part584))
private theorem part858 : Route 9 11 33 13 161 0 35 :=
  (Route.split 9 11 15 18 6 7 73 88 0 0 35 part857 part800)
private theorem part859 : Route 9 11 66 25 324 0 23 :=
  (Route.split 9 11 33 33 12 13 163 161 0 0 23 part856 part858)
private theorem part860 : Route 11 18 66 50 0 299 46 :=
  (Route.bc (Route.split 11 66 9 9 25 25 0 0 23 23 299 (Route.bc (Route.ab part859)) (Route.bc (Route.ab part859))))
private theorem part861 : Route 11 36 66 100 0 249 92 :=
  (Route.bc (Route.split 11 66 18 18 50 50 0 0 46 46 249 (Route.bc part860) (Route.bc part860)))
private theorem part862 : Route 11 66 69 177 0 193 172 :=
  (Route.split 11 66 33 36 77 100 0 0 101 92 172 (Route.bc part854) (Route.bc part861))
private theorem part863 : Route 11 66 137 349 0 386 0 :=
  (Route.split 11 66 68 69 172 177 0 0 193 193 0 part805 part862)
private theorem part864 : Route 2 8 10 1 4 8 7 :=
  (Route.bc (Route.split 2 10 4 4 0 1 2 2 4 3 8 (Route.bc part47) (Route.bc part143)))
private theorem part865 : Route 4 8 10 2 3 16 14 :=
  (Route.ab (Route.bc (Route.split 8 10 2 2 1 1 8 8 7 7 3 (Route.bc (Route.ab part864)) (Route.bc (Route.ab part864)))))
private theorem part866 : Route 6 8 10 3 2 24 21 :=
  (Route.ab (Route.bc (Route.split 8 10 2 4 1 2 8 16 7 14 2 (Route.bc (Route.ab part864)) (Route.bc (Route.ab part865)))))
private theorem part867 : Route 6 8 19 5 2 48 19 :=
  (Route.split 6 8 9 10 2 3 0 2 24 24 19 part697 part866)
private theorem part868 : Route 8 11 19 7 92 0 36 :=
  (Route.bc (Route.split 8 19 5 6 2 5 44 48 17 19 0 (Route.bc (Route.ab part658)) (Route.bc (Route.ab part867))))
private theorem part869 : Route 8 11 36 12 177 0 31 :=
  (Route.split 8 11 17 19 5 7 85 92 0 0 31 part723 part868)
private theorem part870 : Route 9 11 18 8 86 0 40 :=
  (Route.split 9 11 9 9 4 4 43 43 0 0 40 (Route.bc part584) (Route.bc part584))
private theorem part871 : Route 9 11 36 15 174 0 33 :=
  (Route.split 9 11 18 18 8 7 86 88 0 0 33 part870 part800)
private theorem part872 : Route 11 17 36 27 0 162 64 :=
  (Route.bc (Route.split 11 36 8 9 12 15 0 0 31 33 162 (Route.bc (Route.ab part869)) (Route.bc (Route.ab part871))))
private theorem part873 : Route 2 2 6 0 6 6 0 :=
  (Route.bc (Route.split 2 6 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part181)) (Route.bc (Route.ab part181))))
private theorem part874 : Route 2 2 11 0 11 11 0 :=
  (Route.split 2 2 5 6 0 0 5 6 5 6 0 part80 part873)
private theorem part875 : Route 2 4 11 0 22 11 0 :=
  (Route.bc (Route.split 2 11 2 2 0 0 11 11 0 0 11 (Route.bc part874) (Route.bc part874)))
private theorem part876 : Route 2 8 11 0 44 11 0 :=
  (Route.bc (Route.split 2 11 4 4 0 0 22 22 0 0 11 (Route.bc part875) (Route.bc part875)))
private theorem part877 : Route 2 11 17 1 88 0 10 :=
  (Route.split 2 11 8 9 0 1 44 44 0 0 10 (Route.bc part876) (Route.bc part42))
private theorem part878 : Route 2 10 11 0 55 11 0 :=
  (Route.split 2 10 5 6 0 0 25 30 5 6 0 (Route.bc part419) (Route.bc part60))
private theorem part879 : Route 2 11 19 1 99 0 10 :=
  (Route.split 2 11 9 10 1 0 44 55 0 0 10 (Route.bc part42) (Route.bc part878))
private theorem part880 : Route 2 11 36 2 187 0 9 :=
  (Route.split 2 11 17 19 1 1 88 99 0 0 9 part877 part879)
private theorem part881 : Route 4 11 36 4 185 0 18 :=
  (Route.ab (Route.bc (Route.split 11 36 2 2 2 2 0 0 9 9 185 (Route.bc (Route.ab part880)) (Route.bc (Route.ab part880)))))
private theorem part882 : Route 5 9 11 3 42 24 0 :=
  (Route.ab (Route.bc (Route.split 9 11 2 3 1 2 10 14 0 0 42 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part359)))))
private theorem part883 : Route 5 11 17 4 84 0 23 :=
  (Route.split 5 11 8 9 1 3 42 42 0 0 23 (Route.bc part537) (Route.bc part882))
private theorem part884 : Route 5 11 11 2 56 0 25 :=
  (Route.split 5 11 3 8 1 1 14 42 0 0 25 (Route.bc (Route.ab part515)) (Route.bc part537))
private theorem part885 : Route 5 11 19 3 98 0 24 :=
  (Route.split 5 11 8 11 1 2 42 56 0 0 24 (Route.bc part537) part884)
private theorem part886 : Route 5 11 36 7 182 0 20 :=
  (Route.split 5 11 17 19 4 3 84 98 0 0 20 part883 part885)
private theorem part887 : Route 9 11 36 11 178 0 38 :=
  (Route.ab (Route.bc (Route.split 11 36 4 5 4 7 0 0 18 20 178 (Route.bc (Route.ab part881)) (Route.bc (Route.ab part886)))))
private theorem part888 : Route 11 17 36 23 0 166 69 :=
  (Route.bc (Route.split 11 36 8 9 12 11 0 0 31 38 166 (Route.bc (Route.ab part869)) (Route.bc (Route.ab part887))))
private theorem part889 : Route 11 34 36 50 0 139 133 :=
  (Route.bc (Route.split 11 36 17 17 27 23 0 0 64 69 139 (Route.bc part872) (Route.bc part888)))
private theorem part890 : Route 4 11 17 3 88 0 18 :=
  (Route.split 4 11 7 10 1 2 37 51 0 0 18 (Route.bc part562) (Route.bc part66))
private theorem part891 : Route 8 11 17 6 85 0 36 :=
  (Route.ab (Route.bc (Route.split 11 17 4 4 3 3 0 0 18 18 85 (Route.bc (Route.ab part890)) (Route.bc (Route.ab part890)))))
private theorem part892 : Route 11 16 17 12 0 79 72 :=
  (Route.bc (Route.split 11 17 8 8 6 6 0 0 36 36 79 (Route.bc (Route.ab part891)) (Route.bc (Route.ab part891))))
private theorem part893 : Route 4 11 18 0 99 0 22 :=
  (Route.ab (Route.bc (Route.split 11 18 2 2 0 0 0 0 11 11 99 (Route.bc (Route.ab part812)) (Route.bc (Route.ab part812)))))
private theorem part894 : Route 8 11 18 2 97 0 41 :=
  (Route.ab (Route.bc (Route.split 11 18 4 4 2 0 0 0 19 22 97 (Route.bc (Route.ab part821)) (Route.bc (Route.ab part893)))))
private theorem part895 : Route 9 11 12 2 64 0 46 :=
  (Route.split 9 11 6 6 1 1 32 32 0 0 46 (Route.bc (Route.ab part651)) (Route.bc (Route.ab part651)))
private theorem part896 : Route 9 11 18 3 96 0 45 :=
  (Route.split 9 11 6 12 1 2 32 64 0 0 45 (Route.bc (Route.ab part651)) part895)
private theorem part897 : Route 11 17 18 5 0 94 86 :=
  (Route.bc (Route.split 11 18 8 9 2 3 0 0 41 45 94 (Route.bc (Route.ab part894)) (Route.bc (Route.ab part896))))
private theorem part898 : Route 11 17 34 17 0 166 74 :=
  (Route.split 11 17 16 18 12 5 0 0 72 94 74 (Route.bc part892) part897)
private theorem part899 : Route 6 8 11 0 44 33 0 :=
  (Route.bc (Route.split 6 11 4 4 0 0 22 22 0 0 33 (Route.bc (Route.ab part341)) (Route.bc (Route.ab part341))))
private theorem part900 : Route 6 11 15 1 80 0 32 :=
  (Route.split 6 11 7 8 1 0 36 44 0 0 32 (Route.bc part342) (Route.bc part899))
private theorem part901 : Route 10 11 15 5 76 0 48 :=
  (Route.ab (Route.bc (Route.split 11 15 4 6 4 1 0 0 16 32 76 (Route.bc (Route.ab part838)) (Route.bc (Route.ab part900)))))
private theorem part902 : Route 2 4 5 0 8 6 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 0 0 6 (Route.bc part99) (Route.bc part99)))
private theorem part903 : Route 2 5 8 0 16 0 6 :=
  (Route.split 2 5 4 4 0 0 8 8 0 0 6 (Route.bc part902) (Route.bc part902))
private theorem part904 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part97) (Route.bc part97)))
private theorem part905 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part904) (Route.bc part243))
private theorem part906 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part25)) (Route.bc part35)))
private theorem part907 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part905)) (Route.bc (Route.ab part906)))))
private theorem part908 : Route 3 5 8 1 15 1 7 :=
  (Route.split 3 5 3 5 1 0 5 10 0 1 7 (Route.bc part245) part907)
private theorem part909 : Route 5 5 8 1 1 15 13 :=
  (Route.bc (Route.split 5 8 2 3 0 1 0 1 6 7 15 (Route.bc (Route.ab part903)) (Route.bc (Route.ab part908))))
private theorem part910 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part6) (Route.bc part55))
private theorem part911 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part98) (Route.bc part910))
private theorem part912 : Route 2 5 5 0 15 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 2 2 15 (Route.bc (Route.ab part911)) (Route.bc (Route.ab part911)))))
private theorem part913 : Route 4 5 5 0 15 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 0 4 4 15 (Route.bc (Route.ab part912)) (Route.bc (Route.ab part912)))))
private theorem part914 : Route 5 5 8 0 0 16 15 :=
  (Route.split 5 5 4 4 0 0 0 0 8 8 15 (Route.bc (Route.ab part913)) (Route.bc (Route.ab part913)))
private theorem part915 : Route 5 8 10 1 1 28 15 :=
  (Route.split 5 8 5 5 1 0 1 0 13 15 15 (Route.bc part909) (Route.bc part914))
private theorem part916 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab part905)) (Route.bc (Route.ab part905)))))
private theorem part917 : Route 5 5 5 0 1 10 14 :=
  (Route.bc (Route.split 5 5 2 3 0 0 0 1 6 8 10 (Route.bc (Route.ab part916)) (Route.bc (Route.ab part907))))
private theorem part918 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part436)) (Route.bc (Route.ab part245)))
private theorem part919 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part24)) (Route.bc part34))
private theorem part920 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 1 2 0 0 0 8 (Route.bc (Route.ab part910)) (Route.bc (Route.ab part350)))))
private theorem part921 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part910)) (Route.bc (Route.ab part920))))
private theorem part922 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part919)) (Route.bc (Route.ab part921)))
private theorem part923 : Route 5 5 6 2 1 9 12 :=
  (Route.split 5 5 3 3 1 1 0 1 5 4 12 (Route.bc (Route.ab part918)) (Route.bc (Route.ab part922)))
private theorem part924 : Route 5 5 11 2 2 19 12 :=
  (Route.split 5 5 5 6 0 2 1 1 10 9 12 part917 part923)
private theorem part925 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part910)) (Route.bc (Route.ab part910)))))
private theorem part926 : Route 3 5 5 0 10 0 9 :=
  (Route.split 3 5 2 3 0 0 4 6 0 0 9 (Route.bc (Route.ab part925)) (Route.bc part240))
private theorem part927 : Route 5 5 5 0 0 10 15 :=
  (Route.bc (Route.split 5 5 2 3 0 0 0 0 6 9 10 (Route.bc (Route.ab part916)) (Route.bc (Route.ab part926))))
private theorem part928 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part24)) part246)
private theorem part929 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part353)) (Route.bc part928))
private theorem part930 : Route 3 5 5 0 15 1 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 2 3 15 (Route.bc (Route.ab part911)) (Route.bc (Route.ab part929)))))
private theorem part931 : Route 3 5 5 0 15 0 6 :=
  (Route.split 3 5 2 3 0 0 6 9 0 0 6 (Route.bc (Route.ab part436)) (Route.bc (Route.ab part240)))
private theorem part932 : Route 5 5 6 0 1 11 15 :=
  (Route.split 5 5 3 3 0 0 1 0 5 6 15 (Route.bc (Route.ab part930)) (Route.bc (Route.ab part931)))
private theorem part933 : Route 5 5 11 0 1 21 15 :=
  (Route.split 5 5 5 6 0 0 0 1 10 11 15 part927 part932)
private theorem part934 : Route 5 10 11 2 3 19 27 :=
  (Route.bc (Route.split 5 11 5 5 2 0 2 1 12 15 19 (Route.bc part924) (Route.bc part933)))
private theorem part935 : Route 5 10 19 3 4 34 26 :=
  (Route.split 5 10 8 11 1 2 1 3 15 19 26 (Route.bc part915) part934)
private theorem part936 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc part172) (Route.bc part172)))
private theorem part937 : Route 4 4 6 0 10 14 0 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 0 7 7 0 0 10 (Route.bc (Route.ab part936)) (Route.bc (Route.ab part936)))))
private theorem part938 : Route 2 4 6 0 14 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 7 0 0 5 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part172))))
private theorem part939 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part4) part173)
private theorem part940 : Route 1 1 6 0 2 4 0 :=
  (Route.split 1 1 3 3 0 0 1 1 2 2 0 part14 part14)
private theorem part941 : Route 1 2 6 0 8 2 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 4 4 0 0 2 (Route.bc (Route.ab part940)) (Route.bc (Route.ab part940))))
private theorem part942 : Route 2 2 6 0 4 8 0 :=
  (Route.bc (Route.split 2 6 1 1 0 0 2 2 0 0 8 (Route.bc (Route.ab part941)) (Route.bc (Route.ab part941))))
private theorem part943 : Route 2 4 6 1 13 3 0 :=
  (Route.bc (Route.split 2 6 2 2 1 0 5 8 0 0 3 (Route.bc (Route.ab part939)) (Route.bc (Route.ab part942))))
private theorem part944 : Route 4 4 6 1 8 13 0 :=
  (Route.bc (Route.split 4 6 2 2 1 0 3 5 0 0 13 (Route.bc (Route.ab part943)) (Route.bc (Route.ab part938))))
private theorem part945 : Route 4 6 6 1 13 0 13 :=
  (Route.split 4 6 2 4 0 1 5 8 0 0 13 (Route.bc (Route.ab part938)) (Route.bc part944))
private theorem part946 : Route 4 6 10 1 23 0 13 :=
  (Route.split 4 6 4 6 0 1 10 13 0 0 13 (Route.bc part937) part945)
private theorem part947 : Route 4 5 6 0 16 10 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 7 9 0 1 10 (Route.bc (Route.ab part936)) (Route.bc (Route.ab part568))))
private theorem part948 : Route 2 5 6 2 14 2 0 :=
  (Route.split 2 5 3 3 1 1 7 7 1 1 0 (Route.bc part156) (Route.bc part156))
private theorem part949 : Route 5 6 6 2 12 1 14 :=
  (Route.split 5 6 2 4 2 0 2 10 0 1 14 (Route.bc (Route.ab part948)) (Route.bc (Route.ab part947)))
private theorem part950 : Route 5 6 10 2 22 2 14 :=
  (Route.split 5 6 4 6 0 2 10 12 1 1 14 (Route.bc (Route.ab part947)) part949)
private theorem part951 : Route 6 9 10 3 2 21 27 :=
  (Route.bc (Route.split 6 10 4 5 1 2 0 2 13 14 21 (Route.bc (Route.ab part946)) (Route.bc (Route.ab part950))))
private theorem part952 : Route 2 3 10 0 20 0 2 :=
  (Route.split 2 3 5 5 0 0 10 10 0 0 2 part62 part62)
private theorem part953 : Route 2 6 10 0 35 0 5 :=
  (Route.bc (Route.split 2 10 3 3 0 0 20 15 2 3 0 (Route.bc part952) (Route.bc part809)))
private theorem part954 : Route 4 6 10 0 35 0 10 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 0 0 0 0 5 5 35 (Route.bc (Route.ab part953)) (Route.bc (Route.ab part953)))))
private theorem part955 : Route 2 6 10 1 34 1 3 :=
  (Route.bc (Route.split 2 10 3 3 0 1 17 17 2 1 1 (Route.bc part63) (Route.bc part157)))
private theorem part956 : Route 4 6 10 1 34 1 8 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 1 0 1 0 3 5 34 (Route.bc (Route.ab part955)) (Route.bc (Route.ab part953)))))
private theorem part957 : Route 6 6 10 1 1 34 13 :=
  (Route.bc (Route.split 6 10 2 4 0 1 0 1 5 8 34 (Route.bc (Route.ab part953)) (Route.bc (Route.ab part956))))
private theorem part958 : Route 6 10 10 1 1 23 34 :=
  (Route.split 6 10 4 6 0 1 0 1 10 13 34 (Route.bc (Route.ab part954)) (Route.bc part957))
private theorem part959 : Route 6 10 19 4 3 61 20 :=
  (Route.split 6 10 9 10 3 1 2 1 27 34 20 (Route.bc part951) (Route.bc part958))
private theorem part960 : Route 10 11 19 7 95 0 46 :=
  (Route.bc (Route.split 10 19 5 6 3 4 34 61 26 20 0 (Route.bc (Route.ab part935)) (Route.bc (Route.ab part959))))
private theorem part961 : Route 10 11 34 12 171 0 41 :=
  (Route.split 10 11 15 19 5 7 76 95 0 0 41 part901 part960)
private theorem part962 : Route 11 20 34 24 0 159 82 :=
  (Route.bc (Route.split 11 34 10 10 12 12 0 0 41 41 159 (Route.bc (Route.ab part961)) (Route.bc (Route.ab part961))))
private theorem part963 : Route 11 34 37 41 0 156 142 :=
  (Route.split 11 34 17 20 17 24 0 0 74 82 142 (Route.bc part898) (Route.bc part962))
private theorem part964 : Route 11 34 73 91 0 295 92 :=
  (Route.split 11 34 36 37 50 41 0 0 139 156 92 part889 part963)
private theorem part965 : Route 11 68 73 182 0 204 184 :=
  (Route.bc (Route.split 11 73 34 34 91 91 0 0 92 92 204 (Route.bc part964) (Route.bc part964)))
private theorem part966 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part31) (Route.bc part31)))
private theorem part967 : Route 2 8 9 0 4 8 8 :=
  (Route.bc (Route.split 2 9 4 4 0 0 2 2 4 4 8 (Route.bc part966) (Route.bc part966)))
private theorem part968 : Route 2 6 9 0 3 8 6 :=
  (Route.bc (Route.split 2 9 2 4 0 0 1 2 2 4 8 (Route.bc part31) (Route.bc part966)))
private theorem part969 : Route 2 9 10 0 5 10 8 :=
  (Route.split 2 9 4 6 0 0 2 3 4 6 8 (Route.bc part966) (Route.bc part968))
private theorem part970 : Route 2 9 18 0 9 18 8 :=
  (Route.split 2 9 8 10 0 0 4 5 8 10 8 (Route.bc part967) part969)
private theorem part971 : Route 3 9 9 0 3 9 17 :=
  (Route.split 3 9 3 6 0 0 1 2 3 6 17 (Route.bc part571) (Route.bc part572))
private theorem part972 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc part76) (Route.bc part76))
private theorem part973 : Route 3 4 9 0 3 9 7 :=
  (Route.split 3 4 3 6 0 0 1 2 3 6 7 (Route.bc part76) part972)
private theorem part974 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc part159) (Route.bc part159))
private theorem part975 : Route 3 5 9 0 3 9 9 :=
  (Route.split 3 5 3 6 0 0 1 2 3 6 9 (Route.bc part159) part974)
private theorem part976 : Route 3 9 9 0 6 9 16 :=
  (Route.bc (Route.split 3 9 4 5 0 0 3 3 7 9 9 (Route.bc part973) (Route.bc part975)))
private theorem part977 : Route 3 9 18 0 9 33 9 :=
  (Route.split 3 9 9 9 0 0 3 6 17 16 9 (Route.bc part971) (Route.bc part976))
private theorem part978 : Route 5 9 18 0 9 51 17 :=
  (Route.ab (Route.bc (Route.split 9 18 2 3 0 0 18 33 8 9 9 (Route.bc (Route.ab part970)) (Route.bc (Route.ab part977)))))
private theorem part979 : Route 4 6 8 0 20 0 14 :=
  (Route.split 4 6 4 4 0 0 10 10 0 0 14 (Route.bc part937) (Route.bc part937))
private theorem part980 : Route 2 6 8 0 20 0 7 :=
  (Route.split 2 6 4 4 0 0 10 10 0 0 7 (Route.bc part936) (Route.bc part936))
private theorem part981 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part24) (Route.bc part49))
private theorem part982 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part300) (Route.bc part300)))
private theorem part983 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part982)) (Route.bc (Route.ab part94))))
private theorem part984 : Route 2 3 4 2 5 0 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 1 0 0 0 0 5 (Route.bc (Route.ab part527)) (Route.bc (Route.ab part527)))))
private theorem part985 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 2 2 0 2 2 0 1 0 5 (Route.bc (Route.ab part983)) (Route.bc (Route.ab part984)))
private theorem part986 : Route 3 4 6 3 5 6 0 :=
  (Route.split 3 4 2 4 1 2 3 2 1 5 0 (Route.bc (Route.ab part981)) (Route.bc part985))
private theorem part987 : Route 3 6 8 3 17 0 6 :=
  (Route.split 3 6 4 4 0 3 12 5 0 0 6 (Route.bc part171) (Route.bc part986))
private theorem part988 : Route 5 6 8 3 17 0 13 :=
  (Route.ab (Route.bc (Route.split 6 8 2 3 0 3 0 0 7 6 17 (Route.bc (Route.ab part980)) (Route.bc (Route.ab part987)))))
private theorem part989 : Route 6 8 9 3 0 27 17 :=
  (Route.split 6 8 4 5 0 3 0 0 14 13 17 (Route.bc (Route.ab part979)) (Route.bc (Route.ab part988)))
private theorem part990 : Route 3 4 5 2 0 5 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 0 0 2 2 5 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part39))))
private theorem part991 : Route 3 5 6 3 0 6 4 :=
  (Route.split 3 5 2 4 1 2 0 0 2 4 4 (Route.bc (Route.ab part39)) (Route.bc part990))
private theorem part992 : Route 3 5 10 5 0 10 2 :=
  (Route.split 3 5 4 6 2 3 0 0 4 6 2 (Route.bc part990) part991)
private theorem part993 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part73)) (Route.bc part567))
private theorem part994 : Route 3 5 10 0 5 9 9 :=
  (Route.split 3 5 4 6 0 0 3 2 3 6 9 (Route.bc part993) part974)
private theorem part995 : Route 5 6 10 5 19 0 11 :=
  (Route.bc (Route.split 5 10 3 3 5 0 10 9 2 9 0 (Route.bc (Route.ab part992)) (Route.bc (Route.ab part994))))
private theorem part996 : Route 6 9 10 6 0 18 24 :=
  (Route.bc (Route.split 6 10 4 5 1 5 0 0 13 11 18 (Route.bc (Route.ab part946)) (Route.bc (Route.ab part995))))
private theorem part997 : Route 6 9 18 9 0 35 21 :=
  (Route.split 6 9 8 10 3 6 0 0 17 18 21 (Route.bc part989) part996)
private theorem part998 : Route 9 11 18 9 86 0 38 :=
  (Route.bc (Route.split 9 18 5 6 0 9 51 35 17 21 0 (Route.bc (Route.ab part978)) (Route.bc (Route.ab part997))))
private theorem part999 : Route 2 4 9 1 16 0 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 8 8 2 1 0 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part742))))
private theorem part1000 : Route 4 4 9 2 0 15 6 :=
  (Route.bc (Route.split 4 9 2 2 1 1 0 0 3 3 15 (Route.bc (Route.ab part999)) (Route.bc (Route.ab part999))))
private theorem part1001 : Route 1 1 9 0 1 8 0 :=
  (Route.split 1 1 4 5 0 0 0 1 4 4 0 part530 part346)
private theorem part1002 : Route 1 2 9 0 2 8 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 1 1 0 0 8 (Route.bc part1001) (Route.bc part1001)))
private theorem part1003 : Route 1 3 9 0 3 8 0 :=
  (Route.bc (Route.split 1 9 1 2 0 0 1 2 0 0 8 (Route.bc part1001) (Route.bc part1002)))
private theorem part1004 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part158 part158)
private theorem part1005 : Route 3 3 9 0 3 9 5 :=
  (Route.split 3 3 3 6 0 0 1 2 3 6 5 part158 part1004)
private theorem part1006 : Route 3 4 9 0 17 3 5 :=
  (Route.bc (Route.split 3 9 1 3 0 0 8 9 0 5 3 (Route.bc (Route.ab part1003)) (Route.bc (Route.ab part1005))))
private theorem part1007 : Route 4 5 9 1 3 16 8 :=
  (Route.bc (Route.split 4 9 2 3 1 0 0 3 3 5 16 (Route.bc (Route.ab part999)) (Route.bc (Route.ab part1006))))
private theorem part1008 : Route 4 9 9 3 3 14 14 :=
  (Route.split 4 9 4 5 2 1 0 3 6 8 14 (Route.bc part1000) (Route.bc part1007))
private theorem part1009 : Route 2 7 9 1 28 0 6 :=
  (Route.bc (Route.split 2 9 3 4 0 1 12 16 3 3 0 (Route.bc part36) (Route.bc part999)))
private theorem part1010 : Route 4 7 9 2 27 0 12 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 1 0 0 6 6 27 (Route.bc (Route.ab part1009)) (Route.bc (Route.ab part1009)))))
private theorem part1011 : Route 3 3 9 0 3 15 3 :=
  (Route.split 3 3 4 5 0 0 1 2 7 8 3 part76 part416)
private theorem part1012 : Route 2 3 9 0 3 7 3 :=
  (Route.split 2 3 4 5 0 0 0 3 4 3 3 part72 part413)
private theorem part1013 : Route 3 4 9 0 14 3 6 :=
  (Route.bc (Route.split 3 9 2 2 0 0 7 7 3 3 3 (Route.bc (Route.ab part1012)) (Route.bc (Route.ab part1012))))
private theorem part1014 : Route 3 7 9 0 29 3 9 :=
  (Route.bc (Route.split 3 9 3 4 0 0 15 14 3 6 3 (Route.bc (Route.ab part1011)) (Route.bc part1013)))
private theorem part1015 : Route 5 7 9 1 28 3 15 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 1 0 0 3 6 9 28 (Route.bc (Route.ab part1009)) (Route.bc (Route.ab part1014)))))
private theorem part1016 : Route 7 9 9 3 3 26 27 :=
  (Route.bc (Route.split 7 9 4 5 2 1 0 3 12 15 26 (Route.bc (Route.ab part1010)) (Route.bc (Route.ab part1015))))
private theorem part1017 : Route 9 9 11 6 40 41 0 :=
  (Route.split 9 9 4 7 3 3 14 26 14 27 0 (Route.bc (Route.ab part1008)) (Route.bc (Route.ab part1016)))
private theorem part1018 : Route 9 11 18 10 84 0 37 :=
  (Route.split 9 11 9 9 6 4 40 44 0 0 37 (Route.bc part1017) (Route.bc (Route.ab part584)))
private theorem part1019 : Route 9 11 36 19 170 0 28 :=
  (Route.split 9 11 18 18 9 10 86 84 0 0 28 part998 part1018)
private theorem part1020 : Route 11 18 36 34 0 155 61 :=
  (Route.bc (Route.split 11 36 9 9 19 15 0 0 28 33 155 (Route.bc (Route.ab part1019)) (Route.bc (Route.ab part871))))
private theorem part1021 : Route 11 35 36 61 0 128 125 :=
  (Route.bc (Route.split 11 36 17 18 27 34 0 0 64 61 128 (Route.bc part872) (Route.bc part1020)))
private theorem part1022 : Route 5 8 12 2 2 26 18 :=
  (Route.split 5 8 6 6 1 1 1 1 13 13 18 (Route.bc part459) (Route.bc part459))
private theorem part1023 : Route 3 8 12 0 4 18 11 :=
  (Route.split 3 8 6 6 0 0 2 2 9 9 11 (Route.bc part630) (Route.bc part630))
private theorem part1024 : Route 6 8 12 2 2 33 21 :=
  (Route.ab (Route.bc (Route.split 8 12 3 3 2 0 15 18 10 11 2 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part1023)))))
private theorem part1025 : Route 8 11 12 4 59 0 39 :=
  (Route.bc (Route.split 8 12 5 6 2 2 26 33 18 21 0 (Route.bc (Route.ab part1022)) (Route.bc (Route.ab part1024))))
private theorem part1026 : Route 9 11 12 5 58 0 43 :=
  (Route.split 9 11 6 6 3 2 28 30 0 0 43 (Route.bc (Route.ab part848)) (Route.bc (Route.ab part583)))
private theorem part1027 : Route 11 12 17 9 0 82 54 :=
  (Route.split 11 12 8 9 4 5 0 0 39 43 54 (Route.bc (Route.ab part1025)) (Route.bc (Route.ab part1026)))
private theorem part1028 : Route 11 17 20 15 0 90 76 :=
  (Route.split 11 17 8 12 6 9 0 0 36 54 76 (Route.bc (Route.ab part891)) (Route.bc part1027))
private theorem part1029 : Route 11 17 35 22 0 164 69 :=
  (Route.split 11 17 15 20 7 15 0 0 74 90 69 (Route.bc part654) part1028)
private theorem part1030 : Route 8 10 11 4 49 38 0 :=
  (Route.ab (Route.bc (Route.split 10 11 4 4 2 2 19 19 0 0 49 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part66)))))
private theorem part1031 : Route 10 11 16 8 76 0 45 :=
  (Route.split 10 11 8 8 4 4 38 38 0 0 45 (Route.bc (Route.ab part1030)) (Route.bc (Route.ab part1030)))
private theorem part1032 : Route 10 11 35 15 171 0 38 :=
  (Route.split 10 11 16 19 8 7 76 95 0 0 38 part1031 part960)
private theorem part1033 : Route 11 20 35 30 0 156 76 :=
  (Route.bc (Route.split 11 35 10 10 15 15 0 0 38 38 156 (Route.bc (Route.ab part1032)) (Route.bc (Route.ab part1032))))
private theorem part1034 : Route 11 35 37 52 0 145 134 :=
  (Route.split 11 35 17 20 22 30 0 0 69 76 134 (Route.bc part1029) (Route.bc part1033))
private theorem part1035 : Route 11 35 73 113 0 273 73 :=
  (Route.split 11 35 36 37 61 52 0 0 128 145 73 part1021 part1034)
private theorem part1036 : Route 11 69 73 204 0 182 165 :=
  (Route.bc (Route.split 11 73 34 35 91 113 0 0 92 73 182 (Route.bc part964) (Route.bc part1035)))
private theorem part1037 : Route 11 73 137 386 0 349 0 :=
  (Route.split 11 73 68 69 182 204 0 0 184 165 0 (Route.bc part965) (Route.bc part1036))
private theorem part1038 : Route 11 137 139 735 0 0 0 :=
  (Route.split 11 137 66 73 349 386 0 0 0 0 0 (Route.bc part863) (Route.bc part1037))
theorem route_11_137_139 : Route 11 137 139 735 0 0 0 := part1038
private theorem part1039 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part547)) (Route.bc (Route.ab part50))))
private theorem part1040 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part364) (Route.bc part1039))
private theorem part1041 : Route 3 4 12 1 21 1 5 :=
  (Route.split 3 4 6 6 1 0 9 12 1 0 5 part1040 part585)
private theorem part1042 : Route 3 4 12 0 24 0 6 :=
  (Route.split 3 4 6 6 0 0 12 12 0 0 6 part585 part585)
private theorem part1043 : Route 3 4 24 1 45 1 5 :=
  (Route.split 3 4 12 12 1 0 21 24 1 0 5 part1041 part1042)
private theorem part1044 : Route 1 2 11 0 11 0 1 :=
  (Route.split 1 2 5 6 0 0 5 6 0 0 1 part44 part502)
private theorem part1045 : Route 2 2 11 0 0 11 2 :=
  (Route.bc (Route.split 2 11 1 1 0 0 0 0 1 1 11 (Route.bc (Route.ab part1044)) (Route.bc (Route.ab part1044))))
private theorem part1046 : Route 2 2 24 0 1 23 2 :=
  (Route.split 2 2 11 13 0 0 0 1 11 12 2 part1045 part475)
private theorem part1047 : Route 2 4 24 0 2 23 4 :=
  (Route.bc (Route.split 2 24 2 2 0 0 1 1 2 2 23 (Route.bc part1046) (Route.bc part1046)))
private theorem part1048 : Route 4 4 24 0 2 46 8 :=
  (Route.ab (Route.bc (Route.split 4 24 2 2 0 0 23 23 4 4 2 (Route.bc (Route.ab part1047)) (Route.bc (Route.ab part1047)))))
private theorem part1049 : Route 4 7 24 1 3 45 13 :=
  (Route.bc (Route.split 4 24 3 4 1 0 1 2 5 8 45 (Route.bc (Route.ab part1043)) (Route.bc part1048)))
private theorem part1050 : Route 4 8 24 0 4 46 16 :=
  (Route.bc (Route.split 4 24 4 4 0 0 2 2 8 8 46 (Route.bc part1048) (Route.bc part1048)))
private theorem part1051 : Route 4 15 24 1 7 45 29 :=
  (Route.bc (Route.split 4 24 7 8 1 0 3 4 13 16 45 (Route.bc part1049) (Route.bc part1050)))
private theorem part1052 : Route 3 6 12 0 0 18 9 :=
  (Route.split 3 6 6 6 0 0 0 0 9 9 9 part427 part427)
private theorem part1053 : Route 3 6 24 0 2 35 9 :=
  (Route.split 3 6 12 12 0 0 0 2 18 17 9 part1052 part714)
private theorem part1054 : Route 4 6 12 0 0 24 12 :=
  (Route.bc (Route.split 4 12 3 3 0 0 0 0 6 6 24 (Route.bc (Route.ab part1042)) (Route.bc (Route.ab part1042))))
private theorem part1055 : Route 1 4 4 0 8 0 2 :=
  (Route.bc (Route.split 1 4 2 2 0 0 4 4 1 1 0 (Route.bc part373) (Route.bc part373)))
private theorem part1056 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part1055)) (Route.bc (Route.ab part297)))))
private theorem part1057 : Route 3 4 6 1 11 1 4 :=
  (Route.split 3 4 2 4 1 0 3 8 0 1 4 (Route.bc (Route.ab part576)) part1056)
private theorem part1058 : Route 4 6 6 1 1 10 11 :=
  (Route.split 4 6 3 3 0 1 0 1 6 4 11 (Route.bc (Route.ab part585)) (Route.bc (Route.ab part1057)))
private theorem part1059 : Route 4 6 6 0 0 12 12 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 0 0 6 6 6 6 0 (Route.bc (Route.ab part426)) (Route.bc (Route.ab part426)))))
private theorem part1060 : Route 4 6 12 1 1 22 11 :=
  (Route.split 4 6 6 6 1 0 1 0 10 12 11 part1058 part1059)
private theorem part1061 : Route 4 6 24 1 1 46 11 :=
  (Route.split 4 6 12 12 0 1 0 1 24 22 11 part1054 part1060)
private theorem part1062 : Route 6 7 24 1 81 1 20 :=
  (Route.bc (Route.split 6 24 3 4 0 1 35 46 9 11 1 (Route.bc (Route.ab part1053)) (Route.bc (Route.ab part1061))))
private theorem part1063 : Route 3 3 9 0 0 18 3 :=
  (Route.split 3 3 4 5 0 0 0 0 8 10 3 part331 part190)
private theorem part1064 : Route 3 6 9 0 0 18 6 :=
  (Route.bc (Route.split 3 9 3 3 0 0 0 0 3 3 18 (Route.bc part1063) (Route.bc part1063)))
private theorem part1065 : Route 3 6 6 0 2 5 12 :=
  (Route.bc (Route.split 3 6 3 3 0 0 1 1 6 6 5 (Route.bc part345) (Route.bc part345)))
private theorem part1066 : Route 3 6 9 0 3 18 5 :=
  (Route.split 3 6 3 6 0 0 1 2 6 12 5 (Route.bc part345) (Route.bc part1065))
private theorem part1067 : Route 3 9 12 0 3 11 18 :=
  (Route.split 3 9 6 6 0 0 0 3 6 5 18 (Route.bc part1064) (Route.bc part1066))
private theorem part1068 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part317)) (Route.bc (Route.ab part318)))
private theorem part1069 : Route 4 4 9 1 0 12 9 :=
  (Route.split 4 4 4 5 0 1 0 0 6 6 9 part319 part1068)
private theorem part1070 : Route 4 8 9 2 0 11 18 :=
  (Route.bc (Route.split 4 9 4 4 1 1 0 0 9 9 11 (Route.bc part1069) (Route.bc part1069)))
private theorem part1071 : Route 4 9 12 3 0 27 10 :=
  (Route.split 4 9 4 8 1 2 0 0 9 18 10 (Route.bc part1069) (Route.bc part1070))
private theorem part1072 : Route 7 9 12 3 0 38 28 :=
  (Route.ab (Route.bc (Route.split 9 12 3 4 0 3 11 27 18 10 0 (Route.bc (Route.ab part1067)) (Route.bc (Route.ab part1071)))))
private theorem part1073 : Route 7 9 24 6 0 76 25 :=
  (Route.split 7 9 12 12 3 3 0 0 38 38 25 part1072 part1072)
private theorem part1074 : Route 7 15 24 7 1 75 45 :=
  (Route.bc (Route.split 7 24 6 9 1 6 1 0 20 25 75 (Route.bc (Route.ab part1062)) (Route.bc part1073)))
private theorem part1075 : Route 11 15 24 8 0 120 74 :=
  (Route.ab (Route.bc (Route.split 15 24 4 7 1 7 45 75 29 45 0 (Route.bc (Route.ab part1051)) (Route.bc (Route.ab part1074)))))
private theorem part1076 : Route 2 11 12 0 66 0 11 :=
  (Route.split 2 11 6 6 0 0 33 33 0 0 11 (Route.bc part234) (Route.bc part234))
private theorem part1077 : Route 2 11 27 1 143 0 10 :=
  (Route.split 2 11 12 15 0 1 66 77 0 0 10 part1076 part398)
private theorem part1078 : Route 5 11 16 2 84 0 25 :=
  (Route.split 5 11 8 8 1 1 42 42 0 0 25 (Route.bc part537) (Route.bc part537))
private theorem part1079 : Route 5 11 27 4 140 0 23 :=
  (Route.split 5 11 11 16 2 2 56 84 0 0 23 part884 part1078)
private theorem part1080 : Route 7 11 27 5 139 0 33 :=
  (Route.ab (Route.bc (Route.split 11 27 2 5 1 4 0 0 10 23 139 (Route.bc (Route.ab part1077)) (Route.bc (Route.ab part1079)))))
private theorem part1081 : Route 4 11 27 2 142 0 20 :=
  (Route.ab (Route.bc (Route.split 11 27 2 2 1 1 0 0 10 10 142 (Route.bc (Route.ab part1077)) (Route.bc (Route.ab part1077)))))
private theorem part1082 : Route 8 11 27 4 140 0 40 :=
  (Route.ab (Route.bc (Route.split 11 27 4 4 2 2 0 0 20 20 140 (Route.bc (Route.ab part1081)) (Route.bc (Route.ab part1081)))))
private theorem part1083 : Route 11 15 27 9 0 135 73 :=
  (Route.bc (Route.split 11 27 7 8 5 4 0 0 33 40 135 (Route.bc (Route.ab part1080)) (Route.bc (Route.ab part1082))))
private theorem part1084 : Route 11 15 51 17 0 255 65 :=
  (Route.split 11 15 24 27 8 9 0 0 120 135 65 part1075 part1083)
private theorem part1085 : Route 11 15 48 16 0 240 66 :=
  (Route.split 11 15 24 24 8 8 0 0 120 120 66 part1075 part1075)
private theorem part1086 : Route 11 15 72 24 0 360 58 :=
  (Route.split 11 15 24 48 8 16 0 0 120 240 58 part1075 part1085)
private theorem part1087 : Route 11 15 123 41 0 615 41 :=
  (Route.split 11 15 51 72 17 24 0 0 255 360 41 part1084 part1086)
private theorem part1088 : Route 11 30 123 82 0 574 82 :=
  (Route.bc (Route.split 11 123 15 15 41 41 0 0 41 41 574 (Route.bc part1087) (Route.bc part1087)))
private theorem part1089 : Route 11 60 123 164 0 492 164 :=
  (Route.bc (Route.split 11 123 30 30 82 82 0 0 82 82 492 (Route.bc part1088) (Route.bc part1088)))
private theorem part1090 : Route 11 120 123 328 0 328 328 :=
  (Route.bc (Route.split 11 123 60 60 164 164 0 0 164 164 328 (Route.bc part1089) (Route.bc part1089)))
private theorem part1091 : Route 11 123 240 656 0 656 0 :=
  (Route.split 11 123 120 120 328 328 0 0 328 328 0 (Route.bc part1090) (Route.bc part1090))
private theorem part1092 : Route 11 240 246 1312 0 0 0 :=
  (Route.split 11 240 123 123 656 656 0 0 0 0 0 (Route.bc part1091) (Route.bc part1091))
theorem route_11_240_246 : Route 11 240 246 1312 0 0 0 := part1092
private theorem part1093 : Route 4 11 14 2 74 0 19 :=
  (Route.split 4 11 7 7 1 1 37 37 0 0 19 (Route.bc part562) (Route.bc part562))
private theorem part1094 : Route 4 11 21 3 111 0 18 :=
  (Route.split 4 11 7 14 1 2 37 74 0 0 18 (Route.bc part562) part1093)
private theorem part1095 : Route 5 6 10 0 0 25 15 :=
  (Route.split 5 6 4 6 0 0 0 0 10 15 15 (Route.bc (Route.ab part83)) part428)
private theorem part1096 : Route 3 6 10 0 0 15 9 :=
  (Route.split 3 6 4 6 0 0 0 0 6 9 9 (Route.bc part121) part427)
private theorem part1097 : Route 6 6 10 0 0 30 18 :=
  (Route.ab (Route.bc (Route.split 6 10 3 3 0 0 15 15 9 9 0 (Route.bc (Route.ab part1096)) (Route.bc (Route.ab part1096)))))
private theorem part1098 : Route 6 10 11 0 55 33 0 :=
  (Route.split 6 10 5 6 0 0 25 30 15 18 0 (Route.bc (Route.ab part1095)) (Route.bc (Route.ab part1097)))
private theorem part1099 : Route 6 11 11 1 58 0 32 :=
  (Route.split 6 11 4 7 0 1 22 36 0 0 32 (Route.bc (Route.ab part341)) (Route.bc part342))
private theorem part1100 : Route 6 11 21 1 113 0 32 :=
  (Route.split 6 11 10 11 0 1 55 58 0 0 32 (Route.bc part1098) part1099)
private theorem part1101 : Route 10 11 21 4 110 0 50 :=
  (Route.ab (Route.bc (Route.split 11 21 4 6 3 1 0 0 18 32 110 (Route.bc (Route.ab part1094)) (Route.bc (Route.ab part1100)))))
private theorem part1102 : Route 10 11 42 8 220 0 46 :=
  (Route.split 10 11 21 21 4 4 110 110 0 0 46 part1101 part1101)
private theorem part1103 : Route 10 11 18 2 97 0 52 :=
  (Route.ab (Route.bc (Route.split 11 18 4 6 0 2 0 0 22 30 97 (Route.bc (Route.ab part893)) (Route.bc (Route.ab part822)))))
private theorem part1104 : Route 10 11 26 4 138 0 50 :=
  (Route.split 10 11 8 18 2 2 41 97 0 0 50 (Route.bc (Route.ab part649)) part1103)
private theorem part1105 : Route 10 11 44 6 235 0 48 :=
  (Route.split 10 11 18 26 2 4 97 138 0 0 48 part1103 part1104)
private theorem part1106 : Route 10 11 86 14 455 0 40 :=
  (Route.split 10 11 42 44 8 6 220 235 0 0 40 part1102 part1105)
private theorem part1107 : Route 10 11 88 12 470 0 42 :=
  (Route.split 10 11 44 44 6 6 235 235 0 0 42 part1105 part1105)
private theorem part1108 : Route 10 11 174 26 925 0 28 :=
  (Route.split 10 11 86 88 14 12 455 470 0 0 28 part1106 part1107)
private theorem part1109 : Route 11 20 174 52 0 899 56 :=
  (Route.bc (Route.split 11 174 10 10 26 26 0 0 28 28 899 (Route.bc (Route.ab part1108)) (Route.bc (Route.ab part1108))))
private theorem part1110 : Route 11 40 174 104 0 847 112 :=
  (Route.bc (Route.split 11 174 20 20 52 52 0 0 56 56 847 (Route.bc part1109) (Route.bc part1109)))
private theorem part1111 : Route 11 12 15 2 0 79 64 :=
  (Route.bc (Route.split 11 15 6 6 1 1 0 0 32 32 79 (Route.bc (Route.ab part900)) (Route.bc (Route.ab part900))))
private theorem part1112 : Route 11 15 20 5 0 104 76 :=
  (Route.split 11 15 8 12 3 2 0 0 40 64 76 (Route.bc (Route.ab part650)) (Route.bc part1111))
private theorem part1113 : Route 11 15 40 10 0 208 71 :=
  (Route.split 11 15 20 20 5 5 0 0 104 104 71 part1112 part1112)
private theorem part1114 : Route 11 14 15 4 0 77 72 :=
  (Route.bc (Route.split 11 15 6 8 1 3 0 0 32 40 77 (Route.bc (Route.ab part900)) (Route.bc (Route.ab part650))))
private theorem part1115 : Route 11 15 26 6 0 136 75 :=
  (Route.split 11 15 12 14 2 4 0 0 64 72 75 (Route.bc part1111) (Route.bc part1114))
private theorem part1116 : Route 11 15 46 11 0 240 70 :=
  (Route.split 11 15 20 26 5 6 0 0 104 136 70 part1112 part1115)
private theorem part1117 : Route 11 15 86 21 0 448 60 :=
  (Route.split 11 15 40 46 10 11 0 0 208 240 60 part1113 part1116)
private theorem part1118 : Route 11 25 86 35 0 434 100 :=
  (Route.bc (Route.split 11 86 10 15 14 21 0 0 40 60 434 (Route.bc (Route.ab part1106)) (Route.bc part1117)))
private theorem part1119 : Route 11 15 24 4 0 128 77 :=
  (Route.split 11 15 12 12 2 2 0 0 64 64 77 (Route.bc part1111) (Route.bc part1111))
private theorem part1120 : Route 11 15 44 9 0 232 72 :=
  (Route.split 11 15 20 24 5 4 0 0 104 128 72 part1112 part1119)
private theorem part1121 : Route 11 25 44 15 0 226 120 :=
  (Route.bc (Route.split 11 44 10 15 6 9 0 0 48 72 226 (Route.bc (Route.ab part1105)) (Route.bc part1120)))
private theorem part1122 : Route 11 25 88 30 0 452 105 :=
  (Route.split 11 25 44 44 15 15 0 0 226 226 105 part1121 part1121)
private theorem part1123 : Route 11 25 174 65 0 886 70 :=
  (Route.split 11 25 86 88 35 30 0 0 434 452 70 part1118 part1122)
private theorem part1124 : Route 11 45 174 117 0 834 126 :=
  (Route.bc (Route.split 11 174 20 25 52 65 0 0 56 70 834 (Route.bc part1109) (Route.bc part1123)))
private theorem part1125 : Route 11 85 174 221 0 730 238 :=
  (Route.bc (Route.split 11 174 40 45 104 117 0 0 112 126 730 (Route.bc part1110) (Route.bc part1124)))
private theorem part1126 : Route 11 20 86 28 0 441 80 :=
  (Route.bc (Route.split 11 86 10 10 14 14 0 0 40 40 441 (Route.bc (Route.ab part1106)) (Route.bc (Route.ab part1106))))
private theorem part1127 : Route 11 40 86 56 0 413 160 :=
  (Route.bc (Route.split 11 86 20 20 28 28 0 0 80 80 413 (Route.bc part1126) (Route.bc part1126)))
private theorem part1128 : Route 11 45 86 63 0 406 180 :=
  (Route.bc (Route.split 11 86 20 25 28 35 0 0 80 100 406 (Route.bc part1126) (Route.bc part1118)))
private theorem part1129 : Route 11 85 86 119 0 350 340 :=
  (Route.bc (Route.split 11 86 40 45 56 63 0 0 160 180 350 (Route.bc part1127) (Route.bc part1128)))
private theorem part1130 : Route 10 11 47 8 248 0 46 :=
  (Route.split 10 11 21 26 4 4 110 138 0 0 46 part1101 part1104)
private theorem part1131 : Route 10 11 91 14 483 0 40 :=
  (Route.split 10 11 44 47 6 8 235 248 0 0 40 part1105 part1130)
private theorem part1132 : Route 11 20 91 28 0 469 80 :=
  (Route.bc (Route.split 11 91 10 10 14 14 0 0 40 40 469 (Route.bc (Route.ab part1131)) (Route.bc (Route.ab part1131))))
private theorem part1133 : Route 11 40 91 56 0 441 160 :=
  (Route.bc (Route.split 11 91 20 20 28 28 0 0 80 80 441 (Route.bc part1132) (Route.bc part1132)))
private theorem part1134 : Route 11 15 15 5 0 76 76 :=
  (Route.split 11 15 6 9 1 4 0 0 32 44 76 (Route.bc (Route.ab part900)) (Route.bc (Route.ab part653)))
private theorem part1135 : Route 11 15 27 7 0 140 74 :=
  (Route.split 11 15 12 15 2 5 0 0 64 76 74 (Route.bc part1111) part1134)
private theorem part1136 : Route 11 15 47 12 0 244 69 :=
  (Route.split 11 15 20 27 5 7 0 0 104 140 69 part1112 part1135)
private theorem part1137 : Route 11 25 47 20 0 236 115 :=
  (Route.bc (Route.split 11 47 10 15 8 12 0 0 46 69 236 (Route.bc (Route.ab part1130)) (Route.bc part1136)))
private theorem part1138 : Route 11 25 91 35 0 462 100 :=
  (Route.split 11 25 44 47 15 20 0 0 226 236 100 part1121 part1137)
private theorem part1139 : Route 11 45 91 63 0 434 180 :=
  (Route.bc (Route.split 11 91 20 25 28 35 0 0 80 100 434 (Route.bc part1132) (Route.bc part1138)))
private theorem part1140 : Route 11 85 91 119 0 378 340 :=
  (Route.bc (Route.split 11 91 40 45 56 63 0 0 160 180 378 (Route.bc part1133) (Route.bc part1139)))
private theorem part1141 : Route 11 85 177 238 0 728 221 :=
  (Route.split 11 85 86 91 119 119 0 0 350 378 221 part1129 part1140)
private theorem part1142 : Route 11 85 351 459 0 1458 0 :=
  (Route.split 11 85 174 177 221 238 0 0 730 728 0 part1125 part1141)
private theorem part1143 : Route 11 45 177 126 0 840 117 :=
  (Route.split 11 45 86 91 63 63 0 0 406 434 117 part1128 part1139)
private theorem part1144 : Route 11 45 351 243 0 1674 0 :=
  (Route.split 11 45 174 177 117 126 0 0 834 840 0 part1124 part1143)
private theorem part1145 : Route 11 90 351 486 0 1431 0 :=
  (Route.bc (Route.split 11 351 45 45 243 243 0 0 0 0 1431 (Route.bc part1144) (Route.bc part1144)))
private theorem part1146 : Route 11 175 351 945 0 972 0 :=
  (Route.bc (Route.split 11 351 85 90 459 486 0 0 0 0 972 (Route.bc part1142) (Route.bc part1145)))
private theorem part1147 : Route 11 180 351 972 0 945 0 :=
  (Route.bc (Route.split 11 351 90 90 486 486 0 0 0 0 945 (Route.bc part1145) (Route.bc part1145)))
private theorem part1148 : Route 11 351 355 1917 0 0 0 :=
  (Route.split 11 351 175 180 945 972 0 0 0 0 0 (Route.bc part1146) (Route.bc part1147))
theorem route_11_351_355 : Route 11 351 355 1917 0 0 0 := part1148
private theorem part1149 : Route 11 12 21 2 0 112 64 :=
  (Route.bc (Route.split 11 21 6 6 1 1 0 0 32 32 112 (Route.bc (Route.ab part1100)) (Route.bc (Route.ab part1100))))
private theorem part1150 : Route 11 21 22 6 0 114 108 :=
  (Route.split 11 21 10 12 4 2 0 0 50 64 108 (Route.bc (Route.ab part1101)) (Route.bc part1149))
private theorem part1151 : Route 5 6 10 2 0 22 13 :=
  (Route.split 5 6 4 6 0 2 0 0 10 12 13 (Route.bc (Route.ab part83)) part458)
private theorem part1152 : Route 5 6 12 0 0 30 15 :=
  (Route.split 5 6 6 6 0 0 0 0 15 15 15 part428 part428)
private theorem part1153 : Route 5 6 22 2 0 52 13 :=
  (Route.split 5 6 10 12 2 0 0 0 22 30 13 part1151 part1152)
private theorem part1154 : Route 5 8 10 0 0 25 20 :=
  (Route.bc (Route.split 5 10 4 4 0 0 0 0 10 10 25 (Route.bc (Route.ab part420)) (Route.bc (Route.ab part420))))
private theorem part1155 : Route 5 8 12 1 1 28 19 :=
  (Route.split 5 8 6 6 1 0 1 0 13 15 19 (Route.bc part459) (Route.bc part429))
private theorem part1156 : Route 5 8 22 1 1 53 19 :=
  (Route.split 5 8 10 12 0 1 0 1 25 28 19 part1154 part1155)
private theorem part1157 : Route 5 14 22 3 1 51 32 :=
  (Route.bc (Route.split 5 22 6 8 2 1 0 1 13 19 51 (Route.bc part1153) (Route.bc part1156)))
private theorem part1158 : Route 4 6 10 0 30 0 12 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 0 0 0 0 6 6 30 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part60)))))
private theorem part1159 : Route 6 8 10 1 1 29 22 :=
  (Route.bc (Route.split 6 10 4 4 0 1 0 1 12 10 29 (Route.bc (Route.ab part1158)) (Route.bc (Route.ab part65))))
private theorem part1160 : Route 6 10 14 1 1 40 29 :=
  (Route.split 6 10 6 8 0 1 0 1 18 22 29 (Route.bc part1097) (Route.bc part1159))
private theorem part1161 : Route 3 6 7 0 21 0 9 :=
  (Route.split 3 6 3 4 0 0 9 12 0 0 9 (Route.bc part241) (Route.bc part171))
private theorem part1162 : Route 6 6 7 0 0 21 18 :=
  (Route.bc (Route.split 6 7 3 3 0 0 0 0 9 9 21 (Route.bc (Route.ab part1161)) (Route.bc (Route.ab part1161))))
private theorem part1163 : Route 6 6 7 0 1 20 18 :=
  (Route.split 6 6 3 4 0 0 1 0 8 12 18 (Route.bc (Route.ab part705)) (Route.bc (Route.ab part678)))
private theorem part1164 : Route 6 6 14 0 1 41 18 :=
  (Route.split 6 6 7 7 0 0 0 1 21 20 18 part1162 part1163)
private theorem part1165 : Route 6 12 14 0 2 41 36 :=
  (Route.bc (Route.split 6 14 6 6 0 0 1 1 18 18 41 (Route.bc part1164) (Route.bc part1164)))
private theorem part1166 : Route 6 14 22 1 3 65 40 :=
  (Route.split 6 14 10 12 1 0 1 2 29 36 40 (Route.bc part1160) (Route.bc part1165))
private theorem part1167 : Route 11 14 22 4 0 116 72 :=
  (Route.ab (Route.bc (Route.split 14 22 5 6 3 1 51 65 32 40 0 (Route.bc (Route.ab part1157)) (Route.bc (Route.ab part1166)))))
private theorem part1168 : Route 11 22 28 8 0 144 112 :=
  (Route.split 11 22 14 14 4 4 0 0 72 72 112 (Route.bc part1167) (Route.bc part1167))
private theorem part1169 : Route 11 22 49 14 0 252 106 :=
  (Route.split 11 22 21 28 6 8 0 0 108 144 106 (Route.bc part1150) part1168)
private theorem part1170 : Route 11 22 56 16 0 288 104 :=
  (Route.split 11 22 28 28 8 8 0 0 144 144 104 part1168 part1168)
private theorem part1171 : Route 11 22 105 30 0 540 90 :=
  (Route.split 11 22 49 56 14 16 0 0 252 288 90 part1169 part1170)
private theorem part1172 : Route 6 6 6 0 0 18 18 :=
  (Route.ab (Route.bc (Route.split 6 6 3 3 0 0 9 9 9 9 0 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part427)))))
private theorem part1173 : Route 6 6 11 0 33 33 0 :=
  (Route.split 6 6 5 6 0 0 15 18 15 18 0 (Route.bc (Route.ab part428)) (Route.bc (Route.ab part1172)))
private theorem part1174 : Route 6 11 13 1 69 0 32 :=
  (Route.split 6 11 6 7 0 1 33 36 0 0 32 (Route.bc part1173) (Route.bc part342))
private theorem part1175 : Route 6 11 14 0 77 0 33 :=
  (Route.split 6 11 6 8 0 0 33 44 0 0 33 (Route.bc part1173) (Route.bc part899))
private theorem part1176 : Route 6 11 27 1 146 0 32 :=
  (Route.split 6 11 13 14 1 0 69 77 0 0 32 part1174 part1175)
private theorem part1177 : Route 6 11 27 4 143 0 28 :=
  (Route.split 6 11 9 18 2 2 46 97 0 0 28 (Route.bc part583) part822)
private theorem part1178 : Route 11 12 27 5 0 142 60 :=
  (Route.bc (Route.split 11 27 6 6 1 4 0 0 32 28 142 (Route.bc (Route.ab part1176)) (Route.bc (Route.ab part1177))))
private theorem part1179 : Route 11 24 27 10 0 137 120 :=
  (Route.bc (Route.split 11 27 12 12 5 5 0 0 60 60 137 (Route.bc part1178) (Route.bc part1178)))
private theorem part1180 : Route 11 12 27 2 0 145 64 :=
  (Route.bc (Route.split 11 27 6 6 1 1 0 0 32 32 145 (Route.bc (Route.ab part1176)) (Route.bc (Route.ab part1176))))
private theorem part1181 : Route 11 27 27 9 0 138 138 :=
  (Route.split 11 27 12 15 2 7 0 0 64 74 138 (Route.bc part1180) (Route.bc part1135))
private theorem part1182 : Route 11 27 51 19 0 258 128 :=
  (Route.split 11 27 24 27 10 9 0 0 120 138 128 (Route.bc part1179) part1181)
private theorem part1183 : Route 11 27 27 12 0 134 135 :=
  (Route.split 11 27 12 15 5 7 0 0 60 74 135 (Route.bc part1178) (Route.bc part1135))
private theorem part1184 : Route 11 27 54 21 0 272 126 :=
  (Route.split 11 27 27 27 12 9 0 0 134 138 126 part1183 part1181)
private theorem part1185 : Route 11 27 105 40 0 530 107 :=
  (Route.split 11 27 51 54 19 21 0 0 258 272 107 part1182 part1184)
private theorem part1186 : Route 11 49 105 70 0 500 197 :=
  (Route.bc (Route.split 11 105 22 27 30 40 0 0 90 107 500 (Route.bc part1171) (Route.bc part1185)))
private theorem part1187 : Route 11 16 21 5 0 109 82 :=
  (Route.bc (Route.split 11 21 6 10 1 4 0 0 32 50 109 (Route.bc (Route.ab part1100)) (Route.bc (Route.ab part1101))))
private theorem part1188 : Route 11 21 28 7 0 146 107 :=
  (Route.split 11 21 12 16 2 5 0 0 64 82 107 (Route.bc part1149) (Route.bc part1187))
private theorem part1189 : Route 8 11 28 4 149 0 39 :=
  (Route.split 8 11 10 18 2 2 52 97 0 0 39 (Route.bc part649) part894)
private theorem part1190 : Route 11 28 29 11 0 146 142 :=
  (Route.split 11 28 8 21 4 7 0 0 39 107 142 (Route.bc (Route.ab part1189)) (Route.bc part1188))
private theorem part1191 : Route 11 28 50 18 0 253 135 :=
  (Route.split 11 28 21 29 7 11 0 0 107 146 135 (Route.bc part1188) part1190)
private theorem part1192 : Route 5 8 12 0 0 30 20 :=
  (Route.bc (Route.split 5 12 4 4 0 0 0 0 10 10 30 (Route.bc (Route.ab part778)) (Route.bc (Route.ab part778))))
private theorem part1193 : Route 5 8 8 0 0 20 20 :=
  (Route.split 5 8 4 4 0 0 0 0 10 10 20 (Route.bc (Route.ab part461)) (Route.bc (Route.ab part461)))
private theorem part1194 : Route 5 8 16 1 1 38 19 :=
  (Route.split 5 8 8 8 0 1 0 1 20 18 19 part1193 part462)
private theorem part1195 : Route 5 8 28 1 1 68 19 :=
  (Route.split 5 8 12 16 0 1 0 1 30 38 19 part1192 part1194)
private theorem part1196 : Route 5 10 14 0 0 35 25 :=
  (Route.split 5 10 6 8 0 0 0 0 15 20 25 (Route.bc part1095) (Route.bc part1154))
private theorem part1197 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part25 part25)
private theorem part1198 : Route 2 5 10 0 25 2 4 :=
  (Route.bc (Route.split 2 10 2 3 0 0 8 17 2 2 2 (Route.bc (Route.ab part1197)) (Route.bc part63)))
private theorem part1199 : Route 4 5 10 0 25 2 9 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 0 0 0 2 5 4 25 (Route.bc (Route.ab part419)) (Route.bc (Route.ab part1198)))))
private theorem part1200 : Route 5 8 10 0 2 25 19 :=
  (Route.bc (Route.split 5 10 4 4 0 0 0 2 10 9 25 (Route.bc (Route.ab part420)) (Route.bc (Route.ab part1199))))
private theorem part1201 : Route 5 10 14 0 2 34 25 :=
  (Route.split 5 10 6 8 0 0 0 2 15 19 25 (Route.bc part1095) (Route.bc part1200))
private theorem part1202 : Route 5 10 28 0 2 69 25 :=
  (Route.split 5 10 14 14 0 0 0 2 35 34 25 part1196 part1201)
private theorem part1203 : Route 5 18 28 1 3 68 44 :=
  (Route.bc (Route.split 5 28 8 10 1 0 1 2 19 25 68 (Route.bc part1195) (Route.bc part1202)))
private theorem part1204 : Route 5 26 28 2 4 67 63 :=
  (Route.bc (Route.split 5 28 8 18 1 1 1 3 19 44 67 (Route.bc part1195) (Route.bc part1203)))
private theorem part1205 : Route 6 6 14 0 0 42 18 :=
  (Route.split 6 6 7 7 0 0 0 0 21 21 18 part1162 part1162)
private theorem part1206 : Route 3 6 10 0 30 0 9 :=
  (Route.split 3 6 5 5 0 0 15 15 0 0 9 (Route.bc part284) (Route.bc part284))
private theorem part1207 : Route 6 7 10 1 1 29 19 :=
  (Route.bc (Route.split 6 10 3 4 0 1 0 1 9 10 29 (Route.bc (Route.ab part1206)) (Route.bc (Route.ab part65))))
private theorem part1208 : Route 6 7 14 2 1 40 18 :=
  (Route.split 6 7 4 10 1 1 0 1 11 29 18 (Route.bc (Route.ab part178)) part1207)
private theorem part1209 : Route 6 13 14 2 1 40 36 :=
  (Route.bc (Route.split 6 14 6 7 0 2 0 1 18 18 40 (Route.bc part1205) (Route.bc part1208)))
private theorem part1210 : Route 3 3 7 0 0 7 6 :=
  (Route.split 3 3 3 4 0 0 0 0 3 4 6 part189 part308)
private theorem part1211 : Route 1 3 7 0 7 0 2 :=
  (Route.split 1 3 3 4 0 0 3 4 0 0 2 part19 part163)
private theorem part1212 : Route 2 3 7 0 7 0 4 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 0 0 2 2 7 (Route.bc (Route.ab part1211)) (Route.bc (Route.ab part1211)))))
private theorem part1213 : Route 3 4 7 0 0 7 8 :=
  (Route.bc (Route.split 3 7 2 2 0 0 0 0 4 4 7 (Route.bc (Route.ab part1212)) (Route.bc (Route.ab part1212))))
private theorem part1214 : Route 3 7 7 0 0 7 14 :=
  (Route.bc (Route.split 3 7 3 4 0 0 0 0 6 8 7 (Route.bc part1210) (Route.bc part1213)))
private theorem part1215 : Route 6 7 7 0 0 21 21 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 0 0 14 7 7 14 0 (Route.bc (Route.ab (Route.bc part1214))) (Route.bc (Route.ab part1214)))))
private theorem part1216 : Route 6 7 13 0 0 39 21 :=
  (Route.split 6 7 6 7 0 0 0 0 18 21 21 (Route.bc part1162) part1215)
private theorem part1217 : Route 6 13 14 0 0 42 39 :=
  (Route.split 6 13 7 7 0 0 0 0 21 21 39 (Route.bc part1216) (Route.bc part1216))
private theorem part1218 : Route 6 14 26 2 1 75 40 :=
  (Route.split 6 14 13 13 2 0 1 0 36 39 40 (Route.bc part1209) (Route.bc part1217))
private theorem part1219 : Route 6 26 28 4 2 80 73 :=
  (Route.split 6 26 14 14 2 2 1 1 40 40 73 (Route.bc part1218) (Route.bc part1218))
private theorem part1220 : Route 11 26 28 6 0 147 136 :=
  (Route.ab (Route.bc (Route.split 26 28 5 6 2 4 67 80 63 73 0 (Route.bc (Route.ab part1204)) (Route.bc (Route.ab part1219)))))
private theorem part1221 : Route 11 28 55 17 0 282 136 :=
  (Route.split 11 28 26 29 6 11 0 0 136 146 136 (Route.bc part1220) part1190)
private theorem part1222 : Route 11 28 105 35 0 535 118 :=
  (Route.split 11 28 50 55 18 17 0 0 253 282 118 part1191 part1221)
private theorem part1223 : Route 11 55 105 75 0 495 225 :=
  (Route.bc (Route.split 11 105 27 28 40 35 0 0 107 118 495 (Route.bc part1185) (Route.bc part1222)))
private theorem part1224 : Route 11 104 105 145 0 425 422 :=
  (Route.bc (Route.split 11 105 49 55 70 75 0 0 197 225 425 (Route.bc part1186) (Route.bc part1223)))
private theorem part1225 : Route 11 50 105 65 0 505 208 :=
  (Route.bc (Route.split 11 105 22 28 30 35 0 0 90 118 505 (Route.bc part1171) (Route.bc part1222)))
private theorem part1226 : Route 11 105 105 140 0 430 433 :=
  (Route.bc (Route.split 11 105 50 55 65 75 0 0 208 225 430 (Route.bc part1225) (Route.bc part1223)))
private theorem part1227 : Route 11 105 209 285 0 855 285 :=
  (Route.split 11 105 104 105 145 140 0 0 422 433 285 (Route.bc part1224) (Route.bc part1226))
private theorem part1228 : Route 11 209 210 570 0 570 570 :=
  (Route.split 11 209 105 105 285 285 0 0 285 285 570 (Route.bc part1227) (Route.bc part1227))
private theorem part1229 : Route 11 210 418 1140 0 1140 0 :=
  (Route.split 11 210 209 209 570 570 0 0 570 570 0 (Route.bc part1228) (Route.bc part1228))
private theorem part1230 : Route 11 418 420 2280 0 0 0 :=
  (Route.split 11 418 210 210 1140 1140 0 0 0 0 0 (Route.bc part1229) (Route.bc part1229))
theorem route_11_418_420 : Route 11 418 420 2280 0 0 0 := part1230

end RectangularH3.SplitRoute26
