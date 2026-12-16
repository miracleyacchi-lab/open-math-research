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
private theorem part4 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part3)
private theorem part5 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4))))
private theorem part6 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part7 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part8 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part7)
private theorem part9 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part6 part8)
private theorem part10 : Route 2 2 10 0 1 9 2 :=
  (Route.split 2 2 5 5 0 0 0 1 5 4 2 part5 part9)
private theorem part11 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part12 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part11)
private theorem part13 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part12) (Route.bc part1))
private theorem part14 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part13)
private theorem part15 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part14))))
private theorem part16 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part6 part15)
private theorem part17 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 5 5 1 0 0 1 4 4 1 part16 part9)
private theorem part18 : Route 2 4 10 1 2 8 3 :=
  (Route.bc (Route.split 2 10 2 2 0 1 1 1 2 1 8 (Route.bc part10) (Route.bc part17)))
private theorem part19 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part6 part7)
private theorem part20 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part19) (Route.bc part19)))
private theorem part21 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part22 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 0 1 3 2 2 part21 part8)
private theorem part23 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part7) (Route.ab (Route.bc part7)))
private theorem part24 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part7) part23)
private theorem part25 : Route 2 4 6 0 5 5 3 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 4 2 1 5 (Route.bc part22) (Route.bc part24)))
private theorem part26 : Route 2 4 10 0 7 9 3 :=
  (Route.split 2 4 4 6 0 0 2 5 4 5 3 (Route.bc part20) part25)
private theorem part27 : Route 2 8 10 1 9 8 6 :=
  (Route.bc (Route.split 2 10 4 4 1 0 2 7 3 3 8 (Route.bc part18) (Route.bc part26)))
private theorem part28 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part9) (Route.bc part9)))
private theorem part29 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part13)) (Route.bc (Route.ab part2)))
private theorem part30 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part29 part8)
private theorem part31 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 1 1 2 3 (Route.bc part30) (Route.bc part9)))
private theorem part32 : Route 2 5 8 1 4 7 3 :=
  (Route.split 2 5 4 4 0 1 2 2 4 3 3 (Route.bc part28) (Route.bc part31))
private theorem part33 : Route 2 8 10 2 8 6 6 :=
  (Route.split 2 8 5 5 1 1 4 4 3 3 6 (Route.bc part32) (Route.bc part32))
private theorem part34 : Route 4 8 10 3 7 14 12 :=
  (Route.ab (Route.bc (Route.split 8 10 2 2 1 2 8 6 6 6 7 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part33)))))
private theorem part35 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part36 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part35) (Route.bc part35)))
private theorem part37 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part35) (Route.bc part36))
private theorem part38 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part37)) (Route.bc (Route.ab (Route.bc part37))))))
private theorem part39 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part8) part38)
private theorem part40 : Route 2 5 5 1 5 3 3 :=
  (Route.split 2 5 2 3 1 0 1 4 1 2 3 (Route.bc part30) (Route.bc part39))
private theorem part41 : Route 4 5 5 2 4 6 6 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 3 3 3 3 4 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part40)))))
private theorem part42 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part9))))
private theorem part43 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21)))
private theorem part44 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part3) (Route.bc part3))
private theorem part45 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35))))
private theorem part46 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part45))))
private theorem part47 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part29))
private theorem part48 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part46)) (Route.bc part47))
private theorem part49 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part48))))
private theorem part50 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part43)) (Route.bc part49))
private theorem part51 : Route 4 5 5 1 2 7 9 :=
  (Route.bc (Route.split 4 5 2 3 0 1 1 1 4 5 7 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part50))))
private theorem part52 : Route 4 5 10 3 6 15 5 :=
  (Route.split 4 5 5 5 2 1 4 2 6 9 5 part41 (Route.bc part51))
private theorem part53 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part9 part9)
private theorem part54 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part3)) (Route.bc part15))
private theorem part55 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part21) part54)
private theorem part56 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part57 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part3)) (Route.bc part56))
private theorem part58 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part21) part57)
private theorem part59 : Route 2 3 10 1 3 7 2 :=
  (Route.split 2 3 5 5 1 0 0 3 4 3 2 part55 part58)
private theorem part60 : Route 2 5 10 1 5 7 4 :=
  (Route.bc (Route.split 2 10 2 3 0 1 2 3 2 2 7 (Route.bc part53) (Route.bc part59)))
private theorem part61 : Route 2 5 6 1 3 5 3 :=
  (Route.split 2 5 2 4 0 1 1 2 2 3 3 (Route.bc part9) (Route.bc part31))
private theorem part62 : Route 2 5 10 1 5 9 3 :=
  (Route.split 2 5 4 6 0 1 2 3 4 5 3 (Route.bc part28) part61)
private theorem part63 : Route 4 5 10 2 4 16 7 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 1 1 7 9 4 3 4 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part62)))))
private theorem part64 : Route 4 10 10 5 10 12 13 :=
  (Route.split 4 10 5 5 3 2 6 4 5 7 13 (Route.bc part52) (Route.bc part63))
private theorem part65 : Route 4 10 18 8 17 25 9 :=
  (Route.split 4 10 8 10 3 5 7 10 12 13 9 (Route.bc part34) (Route.bc part64))
private theorem part66 : Route 2 2 10 1 2 7 1 :=
  (Route.split 2 2 5 5 1 0 1 1 3 4 1 part30 part9)
private theorem part67 : Route 2 5 10 2 5 6 3 :=
  (Route.bc (Route.split 2 10 2 3 1 1 2 3 1 2 6 (Route.bc part66) (Route.bc part59)))
private theorem part68 : Route 2 10 10 3 10 5 7 :=
  (Route.bc (Route.split 2 10 5 5 2 1 5 5 3 4 5 (Route.bc part67) (Route.bc part60)))
private theorem part69 : Route 2 10 18 5 18 13 3 :=
  (Route.split 2 10 8 10 2 3 8 10 6 7 3 (Route.bc part33) (Route.bc part68))
private theorem part70 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part8 part15)
private theorem part71 : Route 2 4 6 1 5 4 2 :=
  (Route.bc (Route.split 2 6 2 2 1 0 1 4 1 1 4 (Route.bc part70) (Route.bc part24)))
private theorem part72 : Route 2 4 10 1 7 8 2 :=
  (Route.split 2 4 4 6 0 1 2 5 4 4 2 (Route.bc part20) part71)
private theorem part73 : Route 2 8 10 2 9 7 5 :=
  (Route.bc (Route.split 2 10 4 4 1 1 2 7 3 2 7 (Route.bc part18) (Route.bc part72)))
private theorem part74 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part22) (Route.bc part22)))
private theorem part75 : Route 2 6 6 1 6 4 4 :=
  (Route.split 2 6 2 4 0 1 1 5 2 2 4 (Route.bc part22) (Route.bc part71))
private theorem part76 : Route 2 6 10 1 8 8 4 :=
  (Route.split 2 6 4 6 0 1 2 6 4 4 4 (Route.bc part74) part75)
private theorem part77 : Route 2 10 10 2 10 7 7 :=
  (Route.split 2 10 4 6 1 1 2 8 3 4 7 (Route.bc part18) (Route.bc part76))
private theorem part78 : Route 2 10 18 4 19 12 5 :=
  (Route.split 2 10 8 10 2 2 9 10 5 7 5 (Route.bc part73) part77)
private theorem part79 : Route 4 10 18 9 14 25 8 :=
  (Route.ab (Route.bc (Route.split 10 18 2 2 5 4 13 12 3 5 14 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part78)))))
private theorem part80 : Route 4 10 36 17 31 50 0 :=
  (Route.split 4 10 18 18 8 9 17 14 25 25 0 part65 part79)
private theorem part81 : Route 4 20 36 34 62 33 0 :=
  (Route.bc (Route.split 4 36 10 10 17 17 31 31 0 0 33 (Route.bc part80) (Route.bc part80)))
private theorem part82 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part83 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part82 part35)
private theorem part84 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part83) (Route.bc part83)))
private theorem part85 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part83) (Route.bc part84)))
private theorem part86 : Route 1 5 5 0 5 0 4 :=
  (Route.split 1 5 2 3 0 0 2 3 0 0 4 (Route.bc part84) (Route.bc part85))
private theorem part87 : Route 2 5 5 0 5 4 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 4 4 0 5 (Route.bc (Route.ab part86)) (Route.bc (Route.ab (Route.bc part86))))))
private theorem part88 : Route 2 5 9 1 7 7 3 :=
  (Route.split 2 5 4 5 1 0 2 5 3 4 3 (Route.bc part31) part87)
private theorem part89 : Route 2 9 10 2 14 6 6 :=
  (Route.split 2 9 5 5 1 1 7 7 3 3 6 (Route.bc part88) (Route.bc part88))
private theorem part90 : Route 2 4 10 1 4 7 3 :=
  (Route.split 2 4 5 5 0 1 2 2 4 3 3 part28 part31)
private theorem part91 : Route 2 9 10 2 9 6 7 :=
  (Route.bc (Route.split 2 10 4 5 1 1 4 5 3 4 6 (Route.bc part90) (Route.bc part60)))
private theorem part92 : Route 2 10 18 4 23 13 4 :=
  (Route.split 2 10 9 9 2 2 14 9 6 7 4 (Route.bc part89) (Route.bc part91))
private theorem part93 : Route 4 10 18 8 19 26 8 :=
  (Route.ab (Route.bc (Route.split 10 18 2 2 4 4 13 13 4 4 19 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part92)))))
private theorem part94 : Route 4 5 9 2 6 14 6 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 7 7 3 3 6 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part88)))))
private theorem part95 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part96 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part95)
private theorem part97 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part96)
private theorem part98 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part97) (Route.bc (Route.ab part35))))
private theorem part99 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 1 0 1 2 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part98)))))
private theorem part100 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 0 1 2 0 1 1 2 (Route.bc part99) (Route.bc part15))
private theorem part101 : Route 2 4 5 1 3 4 2 :=
  (Route.split 2 4 2 3 0 1 1 2 2 2 2 (Route.bc part19) (Route.bc part100))
private theorem part102 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part7 part8)
private theorem part103 : Route 2 4 5 0 4 3 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 2 2 2 2 3 (Route.bc part102) (Route.bc part102)))
private theorem part104 : Route 4 4 5 1 3 7 6 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 0 4 3 2 4 3 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part103)))))
private theorem part105 : Route 4 5 9 2 5 15 6 :=
  (Route.split 4 5 4 5 1 1 3 2 6 9 6 (Route.bc part104) (Route.bc part51))
private theorem part106 : Route 4 5 18 4 11 29 4 :=
  (Route.split 4 5 9 9 2 2 6 5 14 15 4 part94 part105)
private theorem part107 : Route 4 10 18 8 22 25 8 :=
  (Route.bc (Route.split 4 18 5 5 4 4 11 11 4 4 25 (Route.bc part106) (Route.bc part106)))
private theorem part108 : Route 4 10 36 16 41 51 0 :=
  (Route.split 4 10 18 18 8 8 19 22 26 25 0 part93 part107)
private theorem part109 : Route 4 20 36 33 72 34 0 :=
  (Route.bc (Route.split 4 36 10 10 16 17 41 31 0 0 34 (Route.bc part108) (Route.bc part80)))
private theorem part110 : Route 4 36 40 67 134 0 0 :=
  (Route.split 4 36 20 20 34 33 62 72 0 0 0 (Route.bc part81) (Route.bc part109))
private theorem part111 : Route 8 36 40 134 67 0 0 :=
  (Route.ab (Route.bc (Route.split 36 40 4 4 67 67 0 0 0 0 67 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part110)))))
private theorem part112 : Route 12 36 40 201 0 0 0 :=
  (Route.ab (Route.bc (Route.split 36 40 4 8 67 134 0 0 0 0 0 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part111)))))
theorem route_12_36_40 : Route 12 36 40 201 0 0 0 := part112
private theorem part113 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part56) part57)
private theorem part114 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part113))))
private theorem part115 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part56) (Route.bc part56))
private theorem part116 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part48)))
private theorem part117 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part115)) part116)
private theorem part118 : Route 3 4 11 1 3 13 5 :=
  (Route.split 3 4 5 6 0 1 2 1 6 7 5 part114 part117)
private theorem part119 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part14)) (Route.bc part56))
private theorem part120 : Route 3 3 4 2 0 4 2 :=
  (Route.split 3 3 2 2 1 1 0 0 2 2 2 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part119)))
private theorem part121 : Route 3 4 5 3 1 3 3 :=
  (Route.split 3 4 2 3 1 2 1 0 1 2 3 (Route.bc (Route.ab part48)) (Route.bc part120))
private theorem part122 : Route 3 5 6 3 2 6 3 :=
  (Route.split 3 5 2 4 0 3 1 1 3 3 3 (Route.bc (Route.ab part113)) (Route.bc part121))
private theorem part123 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part56) part115)
private theorem part124 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part35)) (Route.bc part45))
private theorem part125 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part124)))))
private theorem part126 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part38 part125)
private theorem part127 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 0 2 3 9 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part123))))
private theorem part128 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part123)) (Route.bc part127))
private theorem part129 : Route 3 6 11 3 4 11 6 :=
  (Route.split 3 6 5 6 3 0 2 2 3 8 6 (Route.bc part122) part128)
private theorem part130 : Route 3 10 11 4 7 10 11 :=
  (Route.bc (Route.split 3 11 4 6 1 3 3 4 5 6 10 (Route.bc part118) (Route.bc part129)))
private theorem part131 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part38))))
private theorem part132 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part119)) part131)
private theorem part133 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part113)) (Route.bc part132)))
private theorem part134 : Route 3 5 10 2 6 12 4 :=
  (Route.split 3 5 5 5 1 1 3 3 6 6 4 (Route.bc part133) (Route.bc part133))
private theorem part135 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part8) (Route.bc (Route.ab part46)))
private theorem part136 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part135)) (Route.bc part116))
private theorem part137 : Route 3 6 10 1 5 13 7 :=
  (Route.split 3 6 4 6 1 0 3 2 4 9 7 (Route.bc part136) (Route.bc part128))
private theorem part138 : Route 3 10 11 3 11 11 11 :=
  (Route.split 3 10 5 6 2 1 6 5 4 7 11 (Route.bc part134) (Route.bc part137))
private theorem part139 : Route 3 11 20 7 18 22 7 :=
  (Route.split 3 11 10 10 4 3 7 11 11 11 7 (Route.bc part130) (Route.bc part138))
private theorem part140 : Route 3 5 9 1 5 12 5 :=
  (Route.split 3 5 4 5 0 1 2 3 6 6 5 (Route.bc part114) (Route.bc part133))
private theorem part141 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part57 part115)
private theorem part142 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part141))))
private theorem part143 : Route 3 3 7 2 2 7 2 :=
  (Route.split 3 3 2 5 1 1 0 2 2 5 2 (Route.bc (Route.ab part119)) part132)
private theorem part144 : Route 3 5 7 2 3 7 5 :=
  (Route.bc (Route.split 3 7 2 3 0 2 1 2 3 2 7 (Route.bc (Route.ab part141)) (Route.bc part143)))
private theorem part145 : Route 3 7 9 2 5 11 7 :=
  (Route.split 3 7 4 5 0 2 2 3 6 5 7 (Route.bc part142) (Route.bc part144))
private theorem part146 : Route 3 9 12 3 10 12 10 :=
  (Route.split 3 9 5 7 1 2 5 5 5 7 10 (Route.bc part140) (Route.bc part145))
private theorem part147 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part46)) part38)
private theorem part148 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part56) part119)
private theorem part149 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part148))))
private theorem part150 : Route 3 5 6 1 4 6 6 :=
  (Route.split 3 5 2 4 0 1 2 2 2 4 6 (Route.bc (Route.ab part147)) (Route.bc part149))
private theorem part151 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part57))))
private theorem part152 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 2 1 4 5 3 (Route.bc part131) (Route.bc part151))
private theorem part153 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part45) (Route.bc part98))
private theorem part154 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part115))))
private theorem part155 : Route 3 3 6 1 1 8 3 :=
  (Route.split 3 3 2 4 1 0 0 1 2 6 3 (Route.bc (Route.ab part119)) part154)
private theorem part156 : Route 3 6 6 1 4 6 8 :=
  (Route.split 3 6 3 3 0 1 3 1 3 3 8 (Route.bc part152) (Route.bc part155))
private theorem part157 : Route 3 6 11 2 8 14 5 :=
  (Route.split 3 6 5 6 1 1 4 4 6 8 5 (Route.bc part150) (Route.bc part156))
private theorem part158 : Route 3 5 6 2 2 6 5 :=
  (Route.split 3 5 2 4 1 1 0 2 2 4 5 (Route.bc (Route.ab part148)) (Route.bc part149))
private theorem part159 : Route 3 6 11 2 4 14 6 :=
  (Route.split 3 6 5 6 2 0 2 2 5 9 6 (Route.bc part158) (Route.bc part128))
private theorem part160 : Route 3 11 12 4 12 11 12 :=
  (Route.split 3 11 6 6 2 2 8 4 5 6 12 (Route.bc part157) (Route.bc part159))
private theorem part161 : Route 3 12 20 7 22 22 8 :=
  (Route.split 3 12 9 11 3 4 10 12 10 12 8 (Route.bc part146) (Route.bc part160))
private theorem part162 : Route 3 20 23 14 40 15 15 :=
  (Route.split 3 20 11 12 7 7 18 22 7 8 15 (Route.bc part139) (Route.bc part161))
private theorem part163 : Route 3 5 6 0 3 9 6 :=
  (Route.split 3 5 2 4 0 0 1 2 3 6 6 (Route.bc (Route.ab part113)) (Route.bc part114))
private theorem part164 : Route 3 5 11 1 6 15 5 :=
  (Route.split 3 5 5 6 1 0 3 3 6 9 5 (Route.bc part133) part163)
private theorem part165 : Route 3 11 11 3 10 11 13 :=
  (Route.split 3 11 5 6 1 2 6 4 5 6 13 (Route.bc part164) (Route.bc part159))
private theorem part166 : Route 3 11 21 6 21 24 8 :=
  (Route.split 3 11 10 11 3 3 11 10 11 13 8 (Route.bc part138) (Route.bc part165))
private theorem part167 : Route 3 6 8 2 6 8 6 :=
  (Route.split 3 6 4 4 1 1 3 3 4 4 6 (Route.bc part136) (Route.bc part136))
private theorem part168 : Route 3 6 12 3 9 12 5 :=
  (Route.split 3 6 4 8 1 2 3 6 4 8 5 (Route.bc part136) part167)
private theorem part169 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part57 part119)
private theorem part170 : Route 3 4 6 2 2 5 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 1 2 2 5 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169))))
private theorem part171 : Route 3 6 6 3 3 4 6 :=
  (Route.bc (Route.split 3 6 2 4 1 2 1 2 2 4 4 (Route.bc (Route.ab part169)) (Route.bc part170)))
private theorem part172 : Route 3 6 12 3 5 12 6 :=
  (Route.split 3 6 6 6 0 3 2 3 8 4 6 part128 part171)
private theorem part173 : Route 3 12 12 6 14 9 11 :=
  (Route.bc (Route.split 3 12 6 6 3 3 9 5 5 6 9 (Route.bc part168) (Route.bc part172)))
private theorem part174 : Route 3 12 21 9 24 21 6 :=
  (Route.split 3 12 9 12 3 6 10 14 10 11 6 (Route.bc part146) (Route.bc part173))
private theorem part175 : Route 3 21 23 15 45 14 15 :=
  (Route.split 3 21 11 12 6 9 21 24 8 6 15 (Route.bc part166) (Route.bc part174))
private theorem part176 : Route 3 23 41 29 85 30 0 :=
  (Route.split 3 23 20 21 14 15 40 45 15 15 0 (Route.bc part162) (Route.bc part175))
private theorem part177 : Route 3 6 6 0 4 7 9 :=
  (Route.split 3 6 2 4 0 0 2 2 2 5 9 (Route.bc (Route.ab part126)) (Route.bc part127))
private theorem part178 : Route 3 6 11 1 8 15 6 :=
  (Route.split 3 6 5 6 1 0 4 4 6 9 6 (Route.bc part150) (Route.bc part177))
private theorem part179 : Route 3 11 12 3 12 12 13 :=
  (Route.split 3 11 6 6 1 2 8 4 6 6 13 (Route.bc part178) (Route.bc part159))
private theorem part180 : Route 3 12 20 6 22 23 9 :=
  (Route.split 3 12 9 11 3 3 10 12 10 13 9 (Route.bc part146) (Route.bc part179))
private theorem part181 : Route 3 12 41 15 46 44 0 :=
  (Route.split 3 12 20 21 6 9 22 24 23 21 0 part180 part174)
private theorem part182 : Route 3 24 41 30 92 29 0 :=
  (Route.bc (Route.split 3 41 12 12 15 15 46 46 0 0 29 (Route.bc part181) (Route.bc part181)))
private theorem part183 : Route 3 41 47 59 177 0 0 :=
  (Route.split 3 41 23 24 29 30 85 92 0 0 0 (Route.bc part176) (Route.bc part182))
private theorem part184 : Route 6 41 47 118 118 0 0 :=
  (Route.ab (Route.bc (Route.split 41 47 3 3 59 59 0 0 0 0 118 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part183)))))
private theorem part185 : Route 12 41 47 236 0 0 0 :=
  (Route.ab (Route.bc (Route.split 41 47 6 6 118 118 0 0 0 0 0 (Route.bc (Route.ab part184)) (Route.bc (Route.ab part184)))))
theorem route_12_41_47 : Route 12 41 47 236 0 0 0 := part185
private theorem part186 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 1 1 1 2 4 (Route.bc part70) (Route.bc part22)))
private theorem part187 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part22) (Route.bc part186)))
private theorem part188 : Route 2 6 10 2 5 8 3 :=
  (Route.split 2 6 4 6 1 1 2 3 3 5 3 (Route.bc part186) (Route.bc part187))
private theorem part189 : Route 2 5 6 0 3 6 4 :=
  (Route.split 2 5 2 4 0 0 1 2 2 4 4 (Route.bc part9) (Route.bc part28))
private theorem part190 : Route 2 6 10 1 6 7 5 :=
  (Route.split 2 6 5 5 0 1 3 3 4 3 5 (Route.bc part189) (Route.bc part61))
private theorem part191 : Route 4 6 10 3 4 15 8 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 2 1 8 7 3 5 4 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part190)))))
private theorem part192 : Route 4 10 11 5 8 15 13 :=
  (Route.split 4 10 5 6 2 3 4 4 7 8 13 (Route.bc part63) (Route.bc part191))
private theorem part193 : Route 4 6 10 2 7 16 8 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 1 1 8 8 4 4 7 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part76)))))
private theorem part194 : Route 4 10 11 4 11 15 14 :=
  (Route.split 4 10 5 6 2 2 4 7 7 8 14 (Route.bc part63) (Route.bc part193))
private theorem part195 : Route 4 10 22 9 19 30 9 :=
  (Route.split 4 10 11 11 5 4 8 11 15 15 9 part192 part194)
private theorem part196 : Route 1 4 6 0 12 0 2 :=
  (Route.split 1 4 3 3 0 0 6 6 0 0 2 (Route.bc part44) (Route.bc part44))
private theorem part197 : Route 2 4 6 0 12 0 4 :=
  (Route.ab (Route.bc (Route.split 4 6 1 1 0 0 0 0 2 2 12 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part196)))))
private theorem part198 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part82) (Route.bc part82))
private theorem part199 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part198)) part56)
private theorem part200 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part29 part7)
private theorem part201 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part7) (Route.bc part7))
private theorem part202 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 1 0 2 4 1 1 1 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part201))))
private theorem part203 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part199)) part202)
private theorem part204 : Route 3 4 6 1 11 1 4 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 0 1 2 2 11 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part203)))))
private theorem part205 : Route 4 5 6 1 1 11 8 :=
  (Route.bc (Route.split 4 6 2 3 0 1 0 1 4 4 11 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part204))))
private theorem part206 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part2 part98)
private theorem part207 : Route 2 3 5 0 2 4 3 :=
  (Route.bc (Route.split 2 5 1 2 0 0 1 1 1 2 4 (Route.bc (Route.ab part206)) (Route.bc part9)))
private theorem part208 : Route 2 5 6 0 6 5 4 :=
  (Route.split 2 5 3 3 0 0 4 2 2 3 4 (Route.bc part39) (Route.bc part207))
private theorem part209 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part8 part8)
private theorem part210 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part57 part54)
private theorem part211 : Route 2 5 6 1 5 3 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 2 3 2 2 3 (Route.bc part209) (Route.bc part210)))
private theorem part212 : Route 4 5 6 1 5 8 8 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 1 5 3 4 4 5 (Route.bc (Route.ab part208)) (Route.bc (Route.ab part211)))))
private theorem part213 : Route 4 5 12 2 6 19 7 :=
  (Route.split 4 5 6 6 1 1 1 5 11 8 7 part205 part212)
private theorem part214 : Route 4 6 6 2 2 9 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 5 4 4 5 2 (Route.bc (Route.ab (Route.bc part187))) (Route.bc (Route.ab part187)))))
private theorem part215 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part8) (Route.bc part8))
private theorem part216 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part8) part215)
private theorem part217 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part82)
private theorem part218 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part217) (Route.bc part217)))
private theorem part219 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part217) (Route.bc part218))
private theorem part220 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part219)) (Route.bc (Route.ab (Route.bc part219))))))
private theorem part221 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part220 part57)
private theorem part222 : Route 3 4 6 0 10 3 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 4 2 3 3 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part221))))
private theorem part223 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part220)))
private theorem part224 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part223) (Route.bc part49))
private theorem part225 : Route 4 6 6 1 4 9 10 :=
  (Route.bc (Route.split 4 6 3 3 0 1 3 1 5 5 9 (Route.bc (Route.ab part222)) (Route.bc (Route.ab part224))))
private theorem part226 : Route 4 6 12 3 6 18 8 :=
  (Route.split 4 6 6 6 2 1 2 4 9 9 8 part214 part225)
private theorem part227 : Route 4 11 12 5 12 16 15 :=
  (Route.bc (Route.split 4 12 5 6 2 3 6 6 7 8 16 (Route.bc part213) (Route.bc part226)))
private theorem part228 : Route 4 11 22 10 20 29 10 :=
  (Route.split 4 11 10 12 5 5 8 12 13 16 10 (Route.bc part192) part227)
private theorem part229 : Route 4 21 22 19 39 20 19 :=
  (Route.bc (Route.split 4 22 10 11 9 10 19 20 9 10 20 (Route.bc part195) (Route.bc part228)))
private theorem part230 : Route 2 6 10 2 3 7 4 :=
  (Route.bc (Route.split 2 10 2 4 1 1 1 2 1 3 7 (Route.bc part17) (Route.bc part18)))
private theorem part231 : Route 2 6 10 1 3 8 5 :=
  (Route.bc (Route.split 2 10 2 4 0 1 1 2 2 3 8 (Route.bc part10) (Route.bc part18)))
private theorem part232 : Route 2 10 12 3 6 9 6 :=
  (Route.split 2 10 6 6 2 1 3 3 4 5 6 (Route.bc part230) (Route.bc part231))
private theorem part233 : Route 2 10 22 5 16 16 4 :=
  (Route.split 2 10 10 12 2 3 10 6 7 9 4 part77 part232)
private theorem part234 : Route 2 6 12 2 6 10 3 :=
  (Route.split 2 6 6 6 1 1 3 3 5 5 3 (Route.bc part187) (Route.bc part187))
private theorem part235 : Route 2 6 22 3 14 18 2 :=
  (Route.split 2 6 10 12 1 2 8 6 8 10 2 part76 part234)
private theorem part236 : Route 2 6 6 0 3 5 6 :=
  (Route.bc (Route.split 2 6 2 4 0 0 1 2 2 4 5 (Route.bc part22) (Route.bc part74)))
private theorem part237 : Route 2 6 12 1 6 11 4 :=
  (Route.split 2 6 6 6 0 1 3 3 6 5 4 (Route.bc part236) (Route.bc part187))
private theorem part238 : Route 2 6 22 2 14 19 3 :=
  (Route.split 2 6 10 12 1 1 8 6 8 11 3 part76 part237)
private theorem part239 : Route 2 12 22 5 28 16 5 :=
  (Route.bc (Route.split 2 22 6 6 3 2 14 14 2 3 16 (Route.bc part235) (Route.bc part238)))
private theorem part240 : Route 2 22 22 10 44 9 11 :=
  (Route.split 2 22 10 12 5 5 16 28 4 5 11 (Route.bc part233) (Route.bc part239))
private theorem part241 : Route 2 5 11 1 8 9 3 :=
  (Route.split 2 5 5 6 0 1 5 3 4 5 3 part87 part61)
private theorem part242 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part21) part220)
private theorem part243 : Route 2 5 6 1 0 5 4 :=
  (Route.split 2 5 3 3 1 0 0 0 2 3 4 (Route.bc part55) (Route.bc part242))
private theorem part244 : Route 2 6 11 2 3 8 4 :=
  (Route.split 2 6 5 6 1 1 0 3 4 4 4 (Route.bc part243) part187)
private theorem part245 : Route 2 11 11 3 11 7 7 :=
  (Route.split 2 11 5 6 1 2 8 3 3 4 7 (Route.bc part241) (Route.bc part244))
private theorem part246 : Route 2 6 11 1 3 9 5 :=
  (Route.split 2 6 5 6 1 0 0 3 4 5 5 (Route.bc part243) part236)
private theorem part247 : Route 2 11 11 2 11 8 8 :=
  (Route.split 2 11 5 6 1 1 8 3 3 5 8 (Route.bc part241) (Route.bc part246))
private theorem part248 : Route 2 11 22 5 22 15 5 :=
  (Route.split 2 11 11 11 3 2 11 11 7 8 5 part245 part247)
private theorem part249 : Route 2 22 22 10 44 10 10 :=
  (Route.split 2 22 11 11 5 5 22 22 5 5 10 (Route.bc part248) (Route.bc part248))
private theorem part250 : Route 4 22 22 20 34 19 21 :=
  (Route.ab (Route.bc (Route.split 22 22 2 2 10 10 9 10 11 10 34 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part249)))))
private theorem part251 : Route 4 22 43 39 73 40 0 :=
  (Route.split 4 22 21 22 19 20 39 34 19 21 0 (Route.bc part229) (Route.bc part250))
private theorem part252 : Route 2 2 11 0 2 9 2 :=
  (Route.split 2 2 5 6 0 0 1 1 4 5 2 part9 part22)
private theorem part253 : Route 2 3 11 1 3 8 2 :=
  (Route.split 2 3 5 6 1 0 0 3 4 4 2 part55 part221)
private theorem part254 : Route 2 5 11 1 5 8 4 :=
  (Route.bc (Route.split 2 11 2 3 0 1 2 3 2 2 8 (Route.bc part252) (Route.bc part253)))
private theorem part255 : Route 2 6 11 2 6 7 4 :=
  (Route.bc (Route.split 2 11 3 3 1 1 3 3 2 2 7 (Route.bc part253) (Route.bc part253)))
private theorem part256 : Route 2 11 11 3 11 6 8 :=
  (Route.bc (Route.split 2 11 5 6 1 2 5 6 4 4 6 (Route.bc part254) (Route.bc part255)))
private theorem part257 : Route 4 11 11 6 8 13 15 :=
  (Route.ab (Route.bc (Route.split 11 11 2 2 3 3 7 6 7 8 8 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part256)))))
private theorem part258 : Route 4 11 21 10 19 29 9 :=
  (Route.split 4 11 10 11 4 6 11 8 14 15 9 (Route.bc part194) (Route.bc part257))
private theorem part259 : Route 2 5 7 1 6 5 3 :=
  (Route.split 2 5 3 4 0 1 4 2 2 3 3 (Route.bc part39) (Route.bc part31))
private theorem part260 : Route 4 5 7 2 5 10 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 5 5 3 3 5 (Route.bc (Route.ab part259)) (Route.bc (Route.ab part259)))))
private theorem part261 : Route 4 5 12 3 7 19 5 :=
  (Route.split 4 5 5 7 1 2 2 5 9 10 5 (Route.bc part51) part260)
private theorem part262 : Route 2 6 12 1 6 9 5 :=
  (Route.split 2 6 6 6 1 0 3 3 4 5 5 part187 part236)
private theorem part263 : Route 4 6 12 2 5 20 9 :=
  (Route.ab (Route.bc (Route.split 6 12 2 2 1 1 11 9 4 5 5 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part262)))))
private theorem part264 : Route 4 11 12 5 12 17 14 :=
  (Route.bc (Route.split 4 12 5 6 3 2 7 5 5 9 17 (Route.bc part261) (Route.bc part263)))
private theorem part265 : Route 4 11 22 9 23 31 10 :=
  (Route.split 4 11 10 12 4 5 11 12 14 17 10 (Route.bc part194) part264)
private theorem part266 : Route 4 11 43 19 42 60 0 :=
  (Route.split 4 11 21 22 10 9 19 23 29 31 0 part258 part265)
private theorem part267 : Route 2 6 10 1 5 9 4 :=
  (Route.split 2 6 4 6 0 1 2 3 4 5 4 (Route.bc part74) (Route.bc part187))
private theorem part268 : Route 2 10 12 3 10 7 7 :=
  (Route.split 2 10 6 6 1 2 5 5 4 3 7 (Route.bc part267) (Route.bc part188))
private theorem part269 : Route 2 10 12 2 11 9 7 :=
  (Route.split 2 10 6 6 1 1 3 8 5 4 7 (Route.bc part231) (Route.bc part76))
private theorem part270 : Route 4 10 12 5 8 16 14 :=
  (Route.ab (Route.bc (Route.split 10 12 2 2 3 2 7 9 7 7 8 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part269)))))
private theorem part271 : Route 4 12 21 10 20 29 11 :=
  (Route.split 4 12 10 11 5 5 8 12 14 15 11 (Route.bc part270) (Route.bc part227))
private theorem part272 : Route 4 10 12 5 11 16 13 :=
  (Route.split 4 10 6 6 3 2 4 7 8 8 13 (Route.bc part191) (Route.bc part193))
private theorem part273 : Route 4 12 12 6 12 15 16 :=
  (Route.bc (Route.split 4 12 6 6 3 3 6 6 8 8 15 (Route.bc part226) (Route.bc part226)))
private theorem part274 : Route 4 12 22 11 23 29 10 :=
  (Route.split 4 12 10 12 5 6 11 12 13 16 10 (Route.bc part272) (Route.bc part273))
private theorem part275 : Route 4 12 43 21 43 58 0 :=
  (Route.split 4 12 21 22 10 11 20 23 29 29 0 part271 part274)
private theorem part276 : Route 4 23 43 40 85 39 0 :=
  (Route.bc (Route.split 4 43 11 12 19 21 42 43 0 0 39 (Route.bc part266) (Route.bc part275)))
private theorem part277 : Route 4 43 45 79 158 0 0 :=
  (Route.split 4 43 22 23 39 40 73 85 0 0 0 (Route.bc part251) (Route.bc part276))
private theorem part278 : Route 8 43 45 158 79 0 0 :=
  (Route.ab (Route.bc (Route.split 43 45 4 4 79 79 0 0 0 0 79 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part277)))))
private theorem part279 : Route 12 43 45 237 0 0 0 :=
  (Route.ab (Route.bc (Route.split 43 45 4 8 79 158 0 0 0 0 0 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part278)))))
theorem route_12_43_45 : Route 12 43 45 237 0 0 0 := part279
private theorem part280 : Route 2 6 6 1 15 1 4 :=
  (Route.bc (Route.split 2 6 3 3 1 0 6 9 2 2 1 (Route.bc part169) (Route.bc part126)))
private theorem part281 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part125)))
private theorem part282 : Route 3 3 6 0 9 9 0 :=
  (Route.split 3 3 3 3 0 0 3 6 6 3 0 (Route.bc (Route.ab part281)) (Route.bc (Route.ab (Route.bc part281))))
private theorem part283 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part124)) (Route.bc (Route.ab (Route.bc part124))))))
private theorem part284 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part283)))
private theorem part285 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 2 5 6 3 1 (Route.bc (Route.ab part284)) (Route.bc (Route.ab (Route.bc part151))))
private theorem part286 : Route 3 6 6 0 16 1 9 :=
  (Route.split 3 6 3 3 0 0 9 7 0 1 9 (Route.bc part282) (Route.bc part285))
private theorem part287 : Route 5 6 6 1 15 2 13 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 1 0 1 1 4 9 15 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part286)))))
private theorem part288 : Route 4 6 6 2 14 2 8 :=
  (Route.bc (Route.split 4 6 3 3 1 1 7 7 4 4 2 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part136))))
private theorem part289 : Route 6 6 6 3 3 12 13 :=
  (Route.split 6 6 2 4 1 2 1 2 4 8 13 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part288)))
private theorem part290 : Route 6 6 11 4 5 25 12 :=
  (Route.split 6 6 5 6 1 3 2 3 13 12 12 (Route.bc (Route.ab part287)) part289)
private theorem part291 : Route 2 5 6 1 12 5 0 :=
  (Route.split 2 5 3 3 1 0 6 6 2 3 0 (Route.bc part148) (Route.bc part113))
private theorem part292 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part37)))))
private theorem part293 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part292)) (Route.bc part151))
private theorem part294 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part125)) part284)
private theorem part295 : Route 3 5 6 0 13 9 1 :=
  (Route.split 3 5 3 3 0 0 9 4 3 6 1 (Route.bc (Route.ab part293)) (Route.bc (Route.ab part294)))
private theorem part296 : Route 5 5 6 1 12 14 1 :=
  (Route.ab (Route.bc (Route.split 5 6 2 3 1 0 5 9 0 1 12 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part295)))))
private theorem part297 : Route 5 6 7 2 19 1 11 :=
  (Route.split 5 6 2 5 1 1 5 14 0 1 11 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part296)))
private theorem part298 : Route 1 3 6 0 9 3 0 :=
  (Route.split 1 3 3 3 0 0 3 6 2 1 0 (Route.bc part37) (Route.bc part124))
private theorem part299 : Route 2 3 6 0 9 6 0 :=
  (Route.ab (Route.bc (Route.split 3 6 1 1 0 0 3 3 0 0 9 (Route.bc (Route.ab part298)) (Route.bc (Route.ab part298)))))
private theorem part300 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part57) (Route.bc part119))
private theorem part301 : Route 2 6 6 1 15 0 5 :=
  (Route.split 2 6 3 3 0 1 9 6 0 0 5 (Route.bc part299) (Route.bc part300))
private theorem part302 : Route 5 6 6 1 15 1 14 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 1 0 0 1 5 9 15 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part286)))))
private theorem part303 : Route 6 6 7 2 1 19 14 :=
  (Route.split 6 6 2 5 1 1 0 1 5 14 14 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part302)))
private theorem part304 : Route 6 7 11 4 2 25 17 :=
  (Route.split 6 7 5 6 2 2 1 1 11 14 17 (Route.bc (Route.ab part297)) (Route.bc part303))
private theorem part305 : Route 6 11 13 8 7 29 21 :=
  (Route.split 6 11 6 7 4 4 5 2 12 17 21 (Route.bc part290) (Route.bc part304))
private theorem part306 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part57)))
private theorem part307 : Route 3 4 7 1 4 8 4 :=
  (Route.split 3 4 3 4 0 1 3 1 3 5 4 (Route.bc part306) (Route.bc part116))
private theorem part308 : Route 3 6 7 1 5 8 7 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 4 3 4 8 (Route.bc (Route.ab part141)) (Route.bc part307)))
private theorem part309 : Route 3 6 11 2 6 13 6 :=
  (Route.split 3 6 4 7 1 1 1 5 5 8 6 (Route.bc part117) part308)
private theorem part310 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part132) (Route.bc part114))
private theorem part311 : Route 3 5 6 1 1 8 6 :=
  (Route.bc (Route.split 3 6 2 3 0 1 0 1 3 3 8 (Route.bc (Route.ab part123)) (Route.bc part155)))
private theorem part312 : Route 3 6 7 1 1 9 8 :=
  (Route.split 3 6 2 5 0 1 0 1 3 6 8 (Route.bc (Route.ab part123)) (Route.bc part311))
private theorem part313 : Route 3 7 11 2 5 13 8 :=
  (Route.split 3 7 5 6 1 1 4 1 5 8 8 (Route.bc part310) (Route.bc part312))
private theorem part314 : Route 3 11 13 4 11 14 11 :=
  (Route.split 3 11 6 7 2 2 6 5 6 8 11 (Route.bc part309) (Route.bc part313))
private theorem part315 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part57)))
private theorem part316 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc part315) (Route.bc part315))
private theorem part317 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part15) (Route.bc part56))
private theorem part318 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part36) (Route.bc part36))
private theorem part319 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part318)))))
private theorem part320 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part317)) (Route.bc (Route.ab part319))))
private theorem part321 : Route 3 4 7 1 2 6 6 :=
  (Route.split 3 4 3 4 0 1 1 1 3 3 6 (Route.bc part315) part320)
private theorem part322 : Route 3 4 13 1 4 12 6 :=
  (Route.split 3 4 6 7 0 1 2 2 6 6 6 part316 part321)
private theorem part323 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part151 part151)
private theorem part324 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part317))))
private theorem part325 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part151 part324)
private theorem part326 : Route 3 3 13 1 4 12 4 :=
  (Route.split 3 3 6 7 0 1 2 2 6 6 4 part323 part325)
private theorem part327 : Route 3 7 13 2 8 11 10 :=
  (Route.bc (Route.split 3 13 3 4 1 1 4 4 4 6 11 (Route.bc part326) (Route.bc part322)))
private theorem part328 : Route 3 11 13 3 12 10 16 :=
  (Route.bc (Route.split 3 13 4 7 1 2 4 8 6 10 10 (Route.bc part322) (Route.bc part327)))
private theorem part329 : Route 6 11 13 7 8 24 27 :=
  (Route.ab (Route.bc (Route.split 11 13 3 3 4 3 14 10 11 16 8 (Route.bc (Route.ab part314)) (Route.bc (Route.ab part328)))))
private theorem part330 : Route 11 12 13 15 53 0 48 :=
  (Route.bc (Route.split 11 13 6 6 8 7 29 24 21 27 0 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part329))))
private theorem part331 : Route 3 5 6 0 2 6 9 :=
  (Route.split 3 5 3 3 0 0 1 1 3 3 9 (Route.bc part293) (Route.bc part293))
private theorem part332 : Route 5 6 6 0 12 2 18 :=
  (Route.bc (Route.split 5 6 3 3 0 0 6 6 9 9 2 (Route.bc (Route.ab part331)) (Route.bc (Route.ab part331))))
private theorem part333 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part36)) (Route.bc part47))
private theorem part334 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part125 part333)
private theorem part335 : Route 2 6 6 1 18 1 3 :=
  (Route.bc (Route.split 2 6 3 3 0 1 9 9 2 1 1 (Route.bc part126) (Route.bc part334)))
private theorem part336 : Route 4 6 6 2 17 2 6 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 1 1 3 3 17 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part335)))))
private theorem part337 : Route 6 6 6 3 3 9 16 :=
  (Route.split 6 6 2 4 1 2 1 2 3 6 16 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part336)))
private theorem part338 : Route 6 6 11 3 5 34 9 :=
  (Route.split 6 6 5 6 0 3 2 3 18 16 9 (Route.bc (Route.ab part332)) (Route.bc part337))
private theorem part339 : Route 3 6 7 0 3 9 9 :=
  (Route.bc (Route.split 3 7 2 4 0 0 1 2 3 6 9 (Route.bc (Route.ab part141)) (Route.bc part142)))
private theorem part340 : Route 3 7 11 2 6 14 7 :=
  (Route.split 3 7 5 6 2 0 3 3 5 9 7 (Route.bc part144) (Route.bc part339))
private theorem part341 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part35)) (Route.bc part14))
private theorem part342 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part45) part341)
private theorem part343 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part3) (Route.bc part124))
private theorem part344 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part343)))))
private theorem part345 : Route 3 3 5 2 2 7 0 :=
  (Route.bc (Route.split 3 5 1 2 1 1 0 2 0 0 7 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part344))))
private theorem part346 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part319)) (Route.bc part324))
private theorem part347 : Route 3 5 7 3 3 3 6 :=
  (Route.split 3 5 3 4 2 1 2 1 0 3 6 (Route.bc part345) (Route.bc part346))
private theorem part348 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part283)))
private theorem part349 : Route 3 3 7 0 1 6 6 :=
  (Route.split 3 3 3 4 0 0 0 1 3 3 6 part281 part348)
private theorem part350 : Route 3 6 7 0 2 6 12 :=
  (Route.bc (Route.split 3 7 3 3 0 0 1 1 6 6 6 (Route.bc part349) (Route.bc part349)))
private theorem part351 : Route 3 7 11 3 5 18 3 :=
  (Route.split 3 7 5 6 3 0 3 2 6 12 3 (Route.bc part347) (Route.bc part350))
private theorem part352 : Route 6 7 11 5 3 32 10 :=
  (Route.ab (Route.bc (Route.split 7 11 3 3 2 3 14 18 7 3 3 (Route.bc (Route.ab part340)) (Route.bc (Route.ab part351)))))
private theorem part353 : Route 6 11 13 8 8 19 29 :=
  (Route.split 6 11 6 7 3 5 5 3 9 10 29 (Route.bc part338) (Route.bc part352))
private theorem part354 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 0 1 0 1 3 2 1 part21 part200)
private theorem part355 : Route 2 2 13 1 2 10 1 :=
  (Route.split 2 2 6 7 0 1 1 1 5 5 1 part22 part354)
private theorem part356 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part21) (Route.bc part15))
private theorem part357 : Route 2 3 7 1 0 6 2 :=
  (Route.split 2 3 3 4 0 1 0 0 3 3 2 part220 part356)
private theorem part358 : Route 2 3 13 1 3 10 2 :=
  (Route.split 2 3 6 7 0 1 3 0 4 6 2 part221 part357)
private theorem part359 : Route 2 5 13 2 5 9 3 :=
  (Route.bc (Route.split 2 13 2 3 1 1 2 3 1 2 9 (Route.bc part355) (Route.bc part358)))
private theorem part360 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part199)))
private theorem part361 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part13)
private theorem part362 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part82 part1)
private theorem part363 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part362)) (Route.bc (Route.ab part362))))
private theorem part364 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part361) (Route.bc part363))
private theorem part365 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part364)) (Route.bc (Route.ab part360)))))
private theorem part366 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part360)) (Route.bc (Route.ab part365)))
private theorem part367 : Route 2 5 5 0 5 3 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 2 3 2 3 3 (Route.bc part102) (Route.bc part58)))
private theorem part368 : Route 4 5 5 0 5 7 9 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 3 4 5 4 5 (Route.bc (Route.ab part367)) (Route.bc (Route.ab part87)))))
private theorem part369 : Route 4 5 9 1 5 18 6 :=
  (Route.split 4 5 4 5 1 0 0 5 9 9 6 (Route.bc part366) (Route.bc part368))
private theorem part370 : Route 4 5 13 2 5 27 5 :=
  (Route.split 4 5 4 9 1 1 0 5 9 18 5 (Route.bc part366) part369)
private theorem part371 : Route 5 6 13 4 36 3 8 :=
  (Route.bc (Route.split 5 13 2 4 2 2 9 27 3 5 3 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part370))))
private theorem part372 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part285))))
private theorem part373 : Route 5 6 6 2 12 2 13 :=
  (Route.split 5 6 3 3 1 1 6 6 1 1 13 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part372)))
private theorem part374 : Route 4 6 6 1 13 1 12 :=
  (Route.bc (Route.split 4 6 3 3 0 1 6 7 7 5 1 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part117))))
private theorem part375 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 1 2 2 1 0 part35 (Route.ab part35))
private theorem part376 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part375) (Route.bc part375)))
private theorem part377 : Route 1 4 6 0 12 3 0 :=
  (Route.bc (Route.split 1 6 2 2 0 0 6 6 0 0 3 (Route.bc part376) (Route.bc part376)))
private theorem part378 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part7) (Route.bc (Route.ab part29)))
private theorem part379 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part7) (Route.ab part378))
private theorem part380 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 3 2 3 4 0 part56 part46)
private theorem part381 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 7 0 0 4 (Route.bc part379) (Route.bc (Route.ab part380))))
private theorem part382 : Route 3 4 6 1 11 7 0 :=
  (Route.ab (Route.bc (Route.split 4 6 1 2 0 1 3 4 0 0 11 (Route.bc (Route.ab part377)) (Route.bc (Route.ab part381)))))
private theorem part383 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part57)))
private theorem part384 : Route 3 4 6 0 12 6 2 :=
  (Route.split 3 4 3 3 0 0 6 6 3 3 2 (Route.bc (Route.ab part383)) (Route.bc (Route.ab part383)))
private theorem part385 : Route 4 6 6 1 13 2 11 :=
  (Route.split 4 6 3 3 1 0 7 6 0 2 11 (Route.bc (Route.ab part382)) (Route.bc (Route.ab part384)))
private theorem part386 : Route 6 6 8 2 3 23 12 :=
  (Route.split 6 6 4 4 1 1 1 2 12 11 12 (Route.bc (Route.ab part374)) (Route.bc (Route.ab part385)))
private theorem part387 : Route 6 6 13 4 5 36 10 :=
  (Route.split 6 6 5 8 2 2 2 3 13 23 10 (Route.bc (Route.ab part373)) part386)
private theorem part388 : Route 6 11 13 8 8 32 18 :=
  (Route.bc (Route.split 6 13 5 6 4 4 3 5 8 10 32 (Route.bc (Route.ab part371)) (Route.bc part387)))
private theorem part389 : Route 11 12 13 16 51 0 47 :=
  (Route.bc (Route.split 11 13 6 6 8 8 19 32 29 18 0 (Route.bc (Route.ab part353)) (Route.bc (Route.ab part388))))
private theorem part390 : Route 11 12 26 31 104 0 32 :=
  (Route.split 11 12 13 13 15 16 53 51 0 0 32 part330 part389)
private theorem part391 : Route 3 6 12 0 8 14 9 :=
  (Route.split 3 6 6 6 0 0 4 4 7 7 9 part177 part177)
private theorem part392 : Route 6 6 12 3 5 26 15 :=
  (Route.ab (Route.bc (Route.split 6 12 3 3 0 3 14 12 9 6 5 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part172)))))
private theorem part393 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 4 2 1 1 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part70))))
private theorem part394 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part199) (Route.bc part199))
private theorem part395 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part199) part394)
private theorem part396 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 0 1 0 1 5 3 8 (Route.bc (Route.ab part395)) (Route.bc (Route.ab part393))))
private theorem part397 : Route 4 6 6 2 2 7 11 :=
  (Route.bc (Route.split 4 6 2 4 1 1 1 1 3 8 7 (Route.bc (Route.ab part393)) (Route.bc part396)))
private theorem part398 : Route 6 6 6 3 1 11 16 :=
  (Route.ab (Route.bc (Route.split 6 6 2 4 1 2 4 7 5 11 1 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part397)))))
private theorem part399 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 3 3 0 0 0 1 6 5 3 (Route.bc part281) (Route.bc part151))
private theorem part400 : Route 3 6 6 0 2 6 11 :=
  (Route.split 3 6 3 3 0 0 1 1 3 3 11 (Route.bc part399) (Route.bc part399))
private theorem part401 : Route 6 6 6 0 2 15 19 :=
  (Route.ab (Route.bc (Route.split 6 6 3 3 0 0 6 9 11 8 2 (Route.bc (Route.ab part400)) (Route.bc (Route.ab (Route.bc part128))))))
private theorem part402 : Route 6 6 12 3 3 26 16 :=
  (Route.split 6 6 6 6 3 0 1 2 11 15 16 part398 part401)
private theorem part403 : Route 6 12 12 6 8 23 31 :=
  (Route.bc (Route.split 6 12 6 6 3 3 5 3 15 16 23 (Route.bc part392) (Route.bc part402)))
private theorem part404 : Route 1 3 6 0 3 5 0 :=
  (Route.split 1 3 3 3 0 0 0 3 3 2 0 (Route.bc part219) (Route.bc part37))
private theorem part405 : Route 3 3 6 0 3 11 2 :=
  (Route.ab (Route.bc (Route.split 3 6 1 2 0 0 5 6 0 2 3 (Route.bc (Route.ab part404)) (Route.bc (Route.ab part216)))))
private theorem part406 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part125)))
private theorem part407 : Route 3 4 6 1 1 10 3 :=
  (Route.split 3 4 3 3 0 1 0 1 6 4 3 (Route.bc part406) (Route.bc part324))
private theorem part408 : Route 3 6 7 1 4 5 10 :=
  (Route.split 3 6 3 4 0 1 3 1 2 3 10 (Route.bc part405) (Route.bc part407))
private theorem part409 : Route 3 6 7 1 2 6 10 :=
  (Route.split 3 6 3 4 0 1 1 1 3 3 10 (Route.bc part399) (Route.bc part407))
private theorem part410 : Route 3 6 14 2 6 11 9 :=
  (Route.split 3 6 7 7 1 1 4 2 5 6 9 part408 part409)
private theorem part411 : Route 3 6 8 2 4 9 6 :=
  (Route.split 3 6 4 4 1 1 1 3 5 4 6 (Route.bc part117) (Route.bc part136))
private theorem part412 : Route 3 6 14 2 6 18 6 :=
  (Route.split 3 6 6 8 0 2 2 4 9 9 6 (Route.bc part128) part411)
private theorem part413 : Route 6 6 14 4 4 29 15 :=
  (Route.ab (Route.bc (Route.split 6 14 3 3 2 2 11 18 9 6 4 (Route.bc (Route.ab part410)) (Route.bc (Route.ab part412)))))
private theorem part414 : Route 3 4 7 3 1 6 3 :=
  (Route.split 3 4 3 4 2 1 0 1 2 4 3 (Route.bc part120) part116)
private theorem part415 : Route 3 6 7 3 2 6 6 :=
  (Route.bc (Route.split 3 7 2 4 0 3 1 1 3 3 6 (Route.bc (Route.ab part141)) (Route.bc part414)))
private theorem part416 : Route 3 6 7 0 5 8 9 :=
  (Route.split 3 6 3 4 0 0 3 2 3 5 9 (Route.bc part152) (Route.bc part127))
private theorem part417 : Route 6 6 7 3 2 14 15 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 3 0 6 8 6 9 2 (Route.bc (Route.ab part415)) (Route.bc (Route.ab part416)))))
private theorem part418 : Route 3 6 7 2 4 5 8 :=
  (Route.bc (Route.split 3 7 3 3 1 1 2 2 4 4 5 (Route.bc part325) (Route.bc part325)))
private theorem part419 : Route 6 6 7 3 3 13 15 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 2 1 5 8 8 7 3 (Route.bc (Route.ab part418)) (Route.bc (Route.ab part308)))))
private theorem part420 : Route 6 6 14 6 5 27 12 :=
  (Route.split 6 6 7 7 3 3 2 3 14 13 12 part417 part419)
private theorem part421 : Route 6 12 14 10 9 23 27 :=
  (Route.bc (Route.split 6 14 6 6 4 6 4 5 15 12 23 (Route.bc part413) (Route.bc part420)))
private theorem part422 : Route 6 12 26 16 17 46 21 :=
  (Route.split 6 12 12 14 6 10 8 9 23 23 21 part403 part421)
private theorem part423 : Route 3 6 12 3 7 13 5 :=
  (Route.split 3 6 4 8 1 2 3 4 4 9 5 (Route.bc part136) part411)
private theorem part424 : Route 6 6 12 6 4 26 10 :=
  (Route.ab (Route.bc (Route.split 6 12 3 3 3 3 13 13 5 5 4 (Route.bc (Route.ab part423)) (Route.bc (Route.ab part423)))))
private theorem part425 : Route 6 6 12 3 4 29 14 :=
  (Route.ab (Route.bc (Route.split 6 12 2 4 1 2 9 20 5 9 4 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part263)))))
private theorem part426 : Route 6 12 12 9 8 23 24 :=
  (Route.bc (Route.split 6 12 6 6 6 3 4 4 10 14 23 (Route.bc part424) (Route.bc part425)))
private theorem part427 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 5 3 3 5 1 (Route.bc (Route.ab (Route.bc part151))) (Route.bc (Route.ab part151)))
private theorem part428 : Route 3 6 7 1 19 1 7 :=
  (Route.split 3 6 3 4 0 1 8 11 1 0 7 (Route.bc part427) (Route.bc part382))
private theorem part429 : Route 6 6 7 2 2 18 14 :=
  (Route.bc (Route.split 6 7 3 3 1 1 1 1 7 7 18 (Route.bc (Route.ab part428)) (Route.bc (Route.ab part428))))
private theorem part430 : Route 6 7 12 4 4 28 16 :=
  (Route.split 6 7 6 6 2 2 2 2 14 14 16 (Route.bc part429) (Route.bc part429))
private theorem part431 : Route 6 12 14 8 8 32 24 :=
  (Route.split 6 12 7 7 4 4 4 4 16 16 24 (Route.bc part430) (Route.bc part430))
private theorem part432 : Route 6 12 26 17 16 56 15 :=
  (Route.split 6 12 12 14 9 8 8 8 24 32 15 (Route.bc part426) part431)
private theorem part433 : Route 12 12 26 33 0 102 36 :=
  (Route.ab (Route.bc (Route.split 12 26 6 6 16 17 46 56 21 15 0 (Route.bc (Route.ab part422)) (Route.bc (Route.ab part432)))))
private theorem part434 : Route 12 23 26 64 0 71 68 :=
  (Route.bc (Route.split 12 26 11 12 31 33 0 0 32 36 71 (Route.bc (Route.ab part390)) (Route.bc part433)))
private theorem part435 : Route 3 11 13 4 10 13 12 :=
  (Route.split 3 11 6 7 2 2 4 6 6 7 12 (Route.bc part159) (Route.bc part340))
private theorem part436 : Route 3 6 13 3 4 14 6 :=
  (Route.split 3 6 6 7 0 3 2 2 8 6 6 part128 part415)
private theorem part437 : Route 3 3 6 0 4 8 3 :=
  (Route.split 3 3 3 3 0 0 2 2 4 4 3 (Route.bc part131) (Route.bc part131))
private theorem part438 : Route 3 6 7 1 7 7 7 :=
  (Route.split 3 6 3 4 0 1 4 3 3 4 7 (Route.bc part437) (Route.bc part136))
private theorem part439 : Route 3 6 13 1 9 16 7 :=
  (Route.split 3 6 6 7 0 1 2 7 9 7 7 (Route.bc part128) part438)
private theorem part440 : Route 3 12 13 4 13 13 13 :=
  (Route.bc (Route.split 3 13 6 6 3 1 4 9 6 7 13 (Route.bc part436) (Route.bc part439)))
private theorem part441 : Route 3 13 23 8 23 25 9 :=
  (Route.split 3 13 11 12 4 4 10 13 12 13 9 (Route.bc part435) (Route.bc part440))
private theorem part442 : Route 2 3 11 1 15 0 2 :=
  (Route.split 2 3 5 6 1 0 6 9 0 0 2 part148 part123)
private theorem part443 : Route 3 4 11 2 0 14 4 :=
  (Route.bc (Route.split 3 11 2 2 1 1 0 0 2 2 14 (Route.bc (Route.ab part442)) (Route.bc (Route.ab part442))))
private theorem part444 : Route 3 9 11 3 6 13 9 :=
  (Route.bc (Route.split 3 11 4 5 2 1 0 6 4 5 13 (Route.bc part443) (Route.bc part164)))
private theorem part445 : Route 3 11 16 5 12 16 11 :=
  (Route.split 3 11 7 9 2 3 6 6 7 9 11 (Route.bc part340) (Route.bc part444))
private theorem part446 : Route 3 4 12 1 5 16 4 :=
  (Route.split 3 4 6 6 0 1 2 3 9 7 4 part127 part136)
private theorem part447 : Route 3 8 12 2 10 15 8 :=
  (Route.bc (Route.split 3 12 4 4 1 1 5 5 4 4 15 (Route.bc part446) (Route.bc part446)))
private theorem part448 : Route 3 4 6 0 0 9 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 0 3 3 9 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part123))))
private theorem part449 : Route 3 4 12 1 1 16 5 :=
  (Route.split 3 4 6 6 0 1 0 1 9 7 5 part448 part117)
private theorem part450 : Route 3 8 12 2 6 15 9 :=
  (Route.bc (Route.split 3 12 4 4 1 1 5 1 4 5 15 (Route.bc part446) (Route.bc part449)))
private theorem part451 : Route 3 12 16 4 16 17 13 :=
  (Route.split 3 12 8 8 2 2 10 6 8 9 13 (Route.bc part447) (Route.bc part450))
private theorem part452 : Route 3 16 23 9 28 24 12 :=
  (Route.split 3 16 11 12 5 4 12 16 11 13 12 (Route.bc part445) (Route.bc part451))
private theorem part453 : Route 3 23 29 17 51 21 16 :=
  (Route.split 3 23 13 16 8 9 23 28 9 12 16 (Route.bc part441) (Route.bc part452))
private theorem part454 : Route 6 23 29 34 34 42 32 :=
  (Route.ab (Route.bc (Route.split 23 29 3 3 17 17 21 21 16 16 34 (Route.bc (Route.ab part453)) (Route.bc (Route.ab part453)))))
private theorem part455 : Route 12 23 29 68 0 84 64 :=
  (Route.ab (Route.bc (Route.split 23 29 6 6 34 34 42 42 32 32 0 (Route.bc (Route.ab part454)) (Route.bc (Route.ab part454)))))
private theorem part456 : Route 12 23 55 132 0 155 0 :=
  (Route.split 12 23 26 29 64 68 0 0 71 84 0 part434 part455)
private theorem part457 : Route 3 6 13 1 7 17 7 :=
  (Route.split 3 6 6 7 0 1 2 5 9 8 7 (Route.bc part128) part308)
private theorem part458 : Route 3 7 7 2 4 7 8 :=
  (Route.bc (Route.split 3 7 2 5 0 2 1 3 3 5 7 (Route.bc (Route.ab part141)) (Route.bc part144)))
private theorem part459 : Route 3 7 13 3 9 15 6 :=
  (Route.split 3 7 6 7 1 2 5 4 7 8 6 (Route.bc part308) (Route.bc part458))
private theorem part460 : Route 3 13 13 4 16 13 14 :=
  (Route.split 3 13 6 7 1 3 7 9 7 6 14 (Route.bc part457) (Route.bc part459))
private theorem part461 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part115)) (Route.bc (Route.ab part115)))
private theorem part462 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part461 part116)
private theorem part463 : Route 3 5 8 2 5 9 4 :=
  (Route.split 3 5 3 5 1 1 2 3 3 6 4 (Route.bc part132) (Route.bc part133))
private theorem part464 : Route 3 8 9 3 6 9 8 :=
  (Route.split 3 8 4 5 1 2 1 5 5 4 8 (Route.bc part462) (Route.bc part463))
private theorem part465 : Route 3 8 13 4 7 14 7 :=
  (Route.split 3 8 4 9 1 3 1 6 5 9 7 (Route.bc part462) part464)
private theorem part466 : Route 3 13 14 5 14 14 13 :=
  (Route.split 3 13 6 8 1 4 7 7 7 7 13 (Route.bc part457) (Route.bc part465))
private theorem part467 : Route 3 13 27 9 30 27 9 :=
  (Route.split 3 13 13 14 4 5 16 14 13 14 9 part460 part466)
private theorem part468 : Route 3 12 14 4 12 16 12 :=
  (Route.bc (Route.split 3 14 6 6 2 2 6 6 6 6 16 (Route.bc part412) (Route.bc part412)))
private theorem part469 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part119 part115)
private theorem part470 : Route 3 4 7 2 0 8 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 0 0 2 2 8 (Route.bc (Route.ab part469)) (Route.bc (Route.ab part469))))
private theorem part471 : Route 3 7 9 3 4 9 7 :=
  (Route.split 3 7 4 5 2 1 0 4 4 5 7 (Route.bc part470) (Route.bc part310))
private theorem part472 : Route 3 4 7 0 1 10 6 :=
  (Route.split 3 4 3 4 0 0 1 0 4 6 6 (Route.bc part154) part461)
private theorem part473 : Route 3 7 9 1 5 11 9 :=
  (Route.split 3 7 4 5 0 1 1 4 6 5 9 (Route.bc part472) (Route.bc part310))
private theorem part474 : Route 3 9 14 4 9 16 8 :=
  (Route.split 3 9 7 7 3 1 4 5 7 9 8 (Route.bc part471) (Route.bc part473))
private theorem part475 : Route 3 14 15 6 15 14 14 :=
  (Route.split 3 14 6 9 2 4 6 9 6 8 14 (Route.bc part412) (Route.bc part474))
private theorem part476 : Route 3 14 27 10 27 26 10 :=
  (Route.split 3 14 12 15 4 6 12 15 12 14 10 (Route.bc part468) part475)
private theorem part477 : Route 3 27 27 19 57 17 19 :=
  (Route.bc (Route.split 3 27 13 14 9 10 30 27 9 10 17 (Route.bc part467) (Route.bc part476)))
private theorem part478 : Route 3 6 15 3 5 19 5 :=
  (Route.split 3 6 4 11 1 2 1 4 5 14 5 (Route.bc part117) part159)
private theorem part479 : Route 3 7 15 2 8 20 7 :=
  (Route.split 3 7 6 9 0 2 3 5 9 11 7 (Route.bc part339) part145)
private theorem part480 : Route 3 13 15 5 13 17 12 :=
  (Route.bc (Route.split 3 15 6 7 3 2 5 8 5 7 17 (Route.bc part478) (Route.bc part479)))
private theorem part481 : Route 3 13 27 9 26 30 8 :=
  (Route.split 3 13 12 15 4 5 13 13 13 17 8 (Route.bc part440) part480)
private theorem part482 : Route 3 7 13 2 7 17 7 :=
  (Route.split 3 7 6 7 0 2 3 4 9 8 7 (Route.bc part339) (Route.bc part458))
private theorem part483 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part99) (Route.bc part56))
private theorem part484 : Route 2 3 7 1 8 1 2 :=
  (Route.split 2 3 3 4 1 0 3 5 0 1 2 part119 part483)
private theorem part485 : Route 3 4 7 1 2 8 5 :=
  (Route.bc (Route.split 3 7 2 2 0 1 1 1 3 2 8 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part484))))
private theorem part486 : Route 3 6 7 1 3 8 8 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 2 3 5 8 (Route.bc (Route.ab part141)) (Route.bc part485)))
private theorem part487 : Route 3 7 13 3 7 16 6 :=
  (Route.split 3 7 6 7 1 2 3 4 8 8 6 (Route.bc part486) (Route.bc part458))
private theorem part488 : Route 3 13 14 5 14 13 14 :=
  (Route.split 3 13 7 7 2 3 7 7 7 6 14 (Route.bc part482) (Route.bc part487))
private theorem part489 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part115 part115)
private theorem part490 : Route 3 4 4 0 4 4 5 :=
  (Route.split 3 4 2 2 0 0 2 2 2 2 5 (Route.bc (Route.ab part135)) (Route.bc (Route.ab part135)))
private theorem part491 : Route 3 4 8 1 5 11 3 :=
  (Route.split 3 4 4 4 1 0 1 4 6 5 3 (Route.bc part320) (Route.bc part490))
private theorem part492 : Route 3 6 8 1 5 11 6 :=
  (Route.bc (Route.split 3 8 2 4 0 1 0 5 3 3 11 (Route.bc (Route.ab part489)) (Route.bc part491)))
private theorem part493 : Route 3 8 8 1 5 9 11 :=
  (Route.split 3 8 2 6 0 1 0 5 3 6 11 (Route.bc (Route.ab part489)) (Route.bc part492))
private theorem part494 : Route 3 8 14 3 11 17 7 :=
  (Route.split 3 8 6 8 2 1 6 5 6 11 7 (Route.bc part167) (Route.bc part493))
private theorem part495 : Route 3 14 14 5 17 13 15 :=
  (Route.split 3 14 6 8 2 3 6 11 6 7 15 (Route.bc part412) (Route.bc part494))
private theorem part496 : Route 3 14 27 10 31 29 8 :=
  (Route.split 3 14 13 14 5 5 14 17 14 15 8 (Route.bc part488) (Route.bc part495))
private theorem part497 : Route 3 27 27 19 57 16 20 :=
  (Route.split 3 27 13 14 9 10 26 31 8 8 20 (Route.bc part481) (Route.bc part496))
private theorem part498 : Route 6 27 27 38 38 33 39 :=
  (Route.ab (Route.bc (Route.split 27 27 3 3 19 19 17 16 19 20 38 (Route.bc (Route.ab part477)) (Route.bc (Route.ab part497)))))
private theorem part499 : Route 6 27 27 38 38 32 40 :=
  (Route.ab (Route.bc (Route.split 27 27 3 3 19 19 16 16 20 20 38 (Route.bc (Route.ab part497)) (Route.bc (Route.ab part497)))))
private theorem part500 : Route 12 27 27 76 0 65 79 :=
  (Route.ab (Route.bc (Route.split 27 27 6 6 38 38 33 32 39 40 0 (Route.bc (Route.ab part498)) (Route.bc (Route.ab part499)))))
private theorem part501 : Route 3 6 14 2 8 17 6 :=
  (Route.split 3 6 6 8 0 2 2 6 9 8 6 (Route.bc part128) part167)
private theorem part502 : Route 2 3 7 2 6 1 1 :=
  (Route.split 2 3 3 4 1 1 3 3 0 1 1 part119 part317)
private theorem part503 : Route 3 4 7 1 3 7 5 :=
  (Route.split 3 4 3 4 0 1 2 1 3 4 5 (Route.bc part383) part116)
private theorem part504 : Route 3 6 7 3 4 5 6 :=
  (Route.bc (Route.split 3 7 2 4 2 1 1 3 1 5 5 (Route.bc (Route.ab part502)) (Route.bc part503)))
private theorem part505 : Route 3 6 14 3 7 14 6 :=
  (Route.split 3 6 7 7 3 0 4 3 5 9 6 part504 part339)
private theorem part506 : Route 6 6 14 5 5 31 12 :=
  (Route.ab (Route.bc (Route.split 6 14 3 3 2 3 17 14 6 6 5 (Route.bc (Route.ab part501)) (Route.bc (Route.ab part505)))))
private theorem part507 : Route 3 7 7 2 4 5 10 :=
  (Route.bc (Route.split 3 7 3 4 1 1 2 2 4 6 5 (Route.bc part325) (Route.bc part321)))
private theorem part508 : Route 6 7 7 4 2 13 17 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 2 2 8 5 7 10 2 (Route.bc (Route.ab (Route.bc part458))) (Route.bc (Route.ab part507)))))
private theorem part509 : Route 1 6 7 0 21 0 3 :=
  (Route.split 1 6 3 4 0 0 9 12 0 0 3 (Route.bc part298) (Route.bc part377))
private theorem part510 : Route 2 6 7 0 21 0 6 :=
  (Route.ab (Route.bc (Route.split 6 7 1 1 0 0 0 0 3 3 21 (Route.bc (Route.ab part509)) (Route.bc (Route.ab part509)))))
private theorem part511 : Route 6 7 7 2 1 17 19 :=
  (Route.split 6 7 2 5 0 2 0 1 6 11 19 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part297)))
private theorem part512 : Route 6 7 14 6 3 30 15 :=
  (Route.split 6 7 7 7 4 2 2 1 13 17 15 part508 part511)
private theorem part513 : Route 6 13 14 11 8 25 27 :=
  (Route.bc (Route.split 6 14 6 7 5 6 5 3 12 15 25 (Route.bc part506) (Route.bc part512)))
private theorem part514 : Route 6 7 13 4 5 34 14 :=
  (Route.ab (Route.bc (Route.split 7 13 3 3 2 2 17 17 7 7 5 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part482)))))
private theorem part515 : Route 6 13 14 8 10 28 30 :=
  (Route.split 6 13 7 7 4 4 5 5 14 14 30 (Route.bc part514) (Route.bc part514))
private theorem part516 : Route 6 13 28 19 18 53 19 :=
  (Route.split 6 13 14 14 11 8 8 10 25 28 19 part513 part515)
private theorem part517 : Route 5 6 7 2 18 3 10 :=
  (Route.bc (Route.split 5 7 3 3 1 1 9 9 5 5 3 (Route.bc (Route.ab part310)) (Route.bc (Route.ab part310))))
private theorem part518 : Route 6 7 8 3 4 17 17 :=
  (Route.split 6 7 3 5 1 2 1 3 7 10 17 (Route.bc (Route.ab part428)) (Route.bc (Route.ab part517)))
private theorem part519 : Route 6 7 14 5 6 31 15 :=
  (Route.split 6 7 6 8 2 3 2 4 14 17 15 (Route.bc part429) part518)
private theorem part520 : Route 6 13 14 10 11 26 27 :=
  (Route.bc (Route.split 6 14 6 7 5 5 5 6 12 15 26 (Route.bc part506) (Route.bc part519)))
private theorem part521 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part522 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part521)
private theorem part523 : Route 1 2 3 0 0 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 1 1 0 (Route.bc part522) (Route.bc part522)))
private theorem part524 : Route 1 3 4 0 3 3 0 :=
  (Route.split 1 3 2 2 0 0 0 3 2 1 0 (Route.bc part523) (Route.bc part3))
private theorem part525 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 1 0 1 1 1 2 1 (Route.bc part47) (Route.bc part8))
private theorem part526 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part524)) (Route.bc (Route.ab part525)))))
private theorem part527 : Route 3 3 7 1 3 12 1 :=
  (Route.split 3 3 3 4 0 1 1 2 6 6 1 (Route.bc part284) part526)
private theorem part528 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 0 1 6 7 3 (Route.bc part281) part315)
private theorem part529 : Route 3 6 7 1 4 12 4 :=
  (Route.bc (Route.split 3 7 3 3 1 0 3 1 1 3 12 (Route.bc part527) (Route.bc part528)))
private theorem part530 : Route 6 6 7 2 3 17 14 :=
  (Route.ab (Route.bc (Route.split 6 7 3 3 1 1 5 12 10 4 3 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part529)))))
private theorem part531 : Route 6 7 13 4 4 33 15 :=
  (Route.split 6 7 6 7 2 2 3 1 14 19 15 (Route.bc part530) (Route.bc part511))
private theorem part532 : Route 6 13 14 8 8 30 29 :=
  (Route.split 6 13 7 7 4 4 4 4 15 15 29 (Route.bc part531) (Route.bc part531))
private theorem part533 : Route 6 13 28 18 19 56 19 :=
  (Route.split 6 13 14 14 10 8 11 8 26 30 19 part520 part532)
private theorem part534 : Route 12 13 28 37 0 109 38 :=
  (Route.ab (Route.bc (Route.split 13 28 6 6 19 18 53 56 19 19 0 (Route.bc (Route.ab part516)) (Route.bc (Route.ab part533)))))
private theorem part535 : Route 6 14 14 10 12 26 30 :=
  (Route.bc (Route.split 6 14 7 7 5 5 6 6 15 15 26 (Route.bc part519) (Route.bc part519)))
private theorem part536 : Route 3 6 14 2 38 2 6 :=
  (Route.split 3 6 7 7 1 1 19 19 1 1 6 part428 part428)
private theorem part537 : Route 3 4 6 1 9 7 1 :=
  (Route.split 3 4 3 3 1 0 3 6 4 3 1 (Route.bc (Route.ab part324)) (Route.bc (Route.ab part383)))
private theorem part538 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 3 7 6 3 1 (Route.bc (Route.ab part348)) (Route.bc (Route.ab part315)))
private theorem part539 : Route 4 6 6 1 16 2 9 :=
  (Route.split 4 6 3 3 1 0 7 9 1 1 9 (Route.bc (Route.ab part537)) (Route.bc (Route.ab part538)))
private theorem part540 : Route 2 3 8 1 9 1 2 :=
  (Route.split 2 3 4 4 0 1 6 3 0 1 2 part115 part317)
private theorem part541 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46)))
private theorem part542 : Route 2 3 8 0 13 2 2 :=
  (Route.split 2 3 4 4 0 0 8 5 0 2 2 part541 part135)
private theorem part543 : Route 2 6 8 1 22 1 4 :=
  (Route.bc (Route.split 2 8 3 3 1 0 9 13 2 2 1 (Route.bc part540) (Route.bc part542)))
private theorem part544 : Route 4 6 8 2 21 2 8 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 1 1 1 1 4 4 21 (Route.bc (Route.ab part543)) (Route.bc (Route.ab part543)))))
private theorem part545 : Route 4 6 14 3 37 4 7 :=
  (Route.split 4 6 6 8 1 2 16 21 2 2 7 part539 part544)
private theorem part546 : Route 6 7 14 5 6 35 13 :=
  (Route.bc (Route.split 6 14 3 4 2 3 2 4 6 7 35 (Route.bc (Route.ab part536)) (Route.bc (Route.ab part545))))
private theorem part547 : Route 6 7 7 4 2 15 15 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 2 2 8 7 7 8 2 (Route.bc (Route.ab (Route.bc part458))) (Route.bc (Route.ab part458)))))
private theorem part548 : Route 6 7 14 6 3 34 13 :=
  (Route.split 6 7 7 7 2 4 1 2 19 15 13 (Route.bc part511) part547)
private theorem part549 : Route 6 14 14 11 9 26 29 :=
  (Route.split 6 14 7 7 5 6 6 3 13 13 29 (Route.bc part546) (Route.bc part548))
private theorem part550 : Route 6 14 28 21 21 52 19 :=
  (Route.split 6 14 14 14 10 11 12 9 26 26 19 part535 part549)
private theorem part551 : Route 12 14 28 42 0 104 38 :=
  (Route.ab (Route.bc (Route.split 14 28 6 6 21 21 52 52 19 19 0 (Route.bc (Route.ab part550)) (Route.bc (Route.ab part550)))))
private theorem part552 : Route 12 27 28 79 0 67 76 :=
  (Route.bc (Route.split 12 28 13 14 37 42 0 0 38 38 67 (Route.bc part534) (Route.bc part551)))
private theorem part553 : Route 12 27 55 155 0 132 0 :=
  (Route.split 12 27 27 28 76 79 0 0 65 67 0 part500 part552)
private theorem part554 : Route 12 50 55 287 0 0 0 :=
  (Route.bc (Route.split 12 55 23 27 132 155 0 0 0 0 0 (Route.bc part456) (Route.bc part553)))
theorem route_12_50_55 : Route 12 50 55 287 0 0 0 := part554
private theorem part555 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part115 part113)
private theorem part556 : Route 3 4 9 0 2 12 6 :=
  (Route.bc (Route.split 3 9 2 2 0 0 1 1 3 3 12 (Route.bc (Route.ab part555)) (Route.bc (Route.ab part555))))
private theorem part557 : Route 3 6 9 0 3 12 9 :=
  (Route.bc (Route.split 3 9 2 4 0 0 1 2 3 6 12 (Route.bc (Route.ab part555)) (Route.bc part556)))
private theorem part558 : Route 3 9 14 3 9 17 9 :=
  (Route.split 3 9 6 8 0 3 3 6 9 8 9 (Route.bc part557) (Route.bc part464))
private theorem part559 : Route 3 14 15 5 15 15 15 :=
  (Route.split 3 14 6 9 2 3 6 9 6 9 15 (Route.bc part412) (Route.bc part558))
private theorem part560 : Route 3 14 30 10 30 30 10 :=
  (Route.split 3 14 15 15 5 5 15 15 15 15 10 part559 part559)
private theorem part561 : Route 3 28 30 20 60 20 20 :=
  (Route.bc (Route.split 3 30 14 14 10 10 30 30 10 10 20 (Route.bc part560) (Route.bc part560)))
private theorem part562 : Route 3 28 60 40 120 40 0 :=
  (Route.split 3 28 30 30 20 20 60 60 20 20 0 part561 part561)
private theorem part563 : Route 6 28 60 80 80 80 0 :=
  (Route.ab (Route.bc (Route.split 28 60 3 3 40 40 40 40 0 0 80 (Route.bc (Route.ab part562)) (Route.bc (Route.ab part562)))))
private theorem part564 : Route 12 28 60 160 0 160 0 :=
  (Route.ab (Route.bc (Route.split 28 60 6 6 80 80 80 80 0 0 0 (Route.bc (Route.ab part563)) (Route.bc (Route.ab part563)))))
private theorem part565 : Route 12 56 60 320 0 0 0 :=
  (Route.bc (Route.split 12 60 28 28 160 160 0 0 0 0 0 (Route.bc part564) (Route.bc part564)))
theorem route_12_56_60 : Route 12 56 60 320 0 0 0 := part565
private theorem part566 : Route 6 28 30 40 40 40 40 :=
  (Route.ab (Route.bc (Route.split 28 30 3 3 20 20 20 20 20 20 40 (Route.bc (Route.ab part561)) (Route.bc (Route.ab part561)))))
private theorem part567 : Route 6 14 15 10 10 30 30 :=
  (Route.ab (Route.bc (Route.split 14 15 3 3 5 5 15 15 15 15 10 (Route.bc (Route.ab part559)) (Route.bc (Route.ab part559)))))
private theorem part568 : Route 4 6 6 1 16 1 10 :=
  (Route.bc (Route.split 4 6 3 3 0 1 9 7 5 5 1 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part117))))
private theorem part569 : Route 6 6 8 2 2 20 15 :=
  (Route.split 6 6 4 4 1 1 1 1 10 10 15 (Route.bc (Route.ab part568)) (Route.bc (Route.ab part568)))
private theorem part570 : Route 2 2 4 0 0 4 2 :=
  (Route.split 2 2 2 2 0 0 0 0 2 2 2 part6 part6)
private theorem part571 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part570 part19)
private theorem part572 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part571) (Route.bc part571)))
private theorem part573 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part6 part29)
private theorem part574 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part19 part573)
private theorem part575 : Route 2 4 8 1 2 6 3 :=
  (Route.bc (Route.split 2 8 2 2 0 1 1 1 2 1 6 (Route.bc part571) (Route.bc part574)))
private theorem part576 : Route 2 8 8 1 4 6 7 :=
  (Route.bc (Route.split 2 8 4 4 0 1 2 2 4 3 6 (Route.bc part572) (Route.bc part575)))
private theorem part577 : Route 4 8 8 2 3 13 13 :=
  (Route.ab (Route.bc (Route.split 8 8 2 2 1 1 6 7 7 6 3 (Route.bc (Route.ab part576)) (Route.bc (Route.ab (Route.bc part576))))))
private theorem part578 : Route 6 8 8 3 2 19 20 :=
  (Route.ab (Route.bc (Route.split 8 8 2 4 1 2 6 13 7 13 2 (Route.bc (Route.ab part576)) (Route.bc (Route.ab part577)))))
private theorem part579 : Route 6 8 14 5 4 35 17 :=
  (Route.split 6 8 6 8 2 3 2 2 15 20 17 (Route.bc part569) (Route.bc part578))
private theorem part580 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part99)))
private theorem part581 : Route 2 3 6 1 8 4 0 :=
  (Route.split 2 3 3 3 1 0 3 5 2 2 0 (Route.bc part119) (Route.bc part580))
private theorem part582 : Route 3 4 6 1 10 8 0 :=
  (Route.bc (Route.split 3 6 2 2 1 0 4 6 0 0 8 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part299))))
private theorem part583 : Route 3 6 8 1 20 1 8 :=
  (Route.split 3 6 4 4 1 0 10 10 0 1 8 (Route.bc part582) (Route.bc part538))
private theorem part584 : Route 2 4 6 1 8 4 1 :=
  (Route.split 2 4 3 3 1 0 3 5 2 2 1 (Route.bc part317) (Route.bc part135))
private theorem part585 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19))))
private theorem part586 : Route 2 4 6 0 9 6 1 :=
  (Route.split 2 4 2 4 0 0 3 6 2 4 1 (Route.bc (Route.ab part19)) (Route.bc part585))
private theorem part587 : Route 4 4 6 1 8 10 2 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 0 4 6 1 1 8 (Route.bc (Route.ab part584)) (Route.bc (Route.ab part586)))))
private theorem part588 : Route 2 4 6 0 12 6 0 :=
  (Route.split 2 4 3 3 0 0 6 6 3 3 0 (Route.bc part115) (Route.bc part115))
private theorem part589 : Route 4 4 6 1 10 11 0 :=
  (Route.bc (Route.split 4 6 2 2 0 1 6 4 0 0 11 (Route.bc (Route.ab part588)) (Route.bc (Route.ab part381))))
private theorem part590 : Route 4 6 8 2 19 2 9 :=
  (Route.split 4 6 4 4 1 1 8 11 2 0 9 (Route.bc part587) (Route.bc (Route.ab part589)))
private theorem part591 : Route 6 7 8 3 3 18 17 :=
  (Route.bc (Route.split 6 8 3 4 1 2 1 2 8 9 18 (Route.bc (Route.ab part583)) (Route.bc (Route.ab part590))))
private theorem part592 : Route 6 8 14 6 6 34 15 :=
  (Route.split 6 8 7 7 3 3 3 3 17 17 15 (Route.bc part591) (Route.bc part591))
private theorem part593 : Route 6 14 16 11 10 32 29 :=
  (Route.split 6 14 8 8 5 6 4 6 17 15 29 (Route.bc part579) (Route.bc part592))
private theorem part594 : Route 6 14 31 21 20 62 19 :=
  (Route.split 6 14 15 16 10 11 10 10 30 32 19 part567 part593)
private theorem part595 : Route 6 6 8 2 3 19 15 :=
  (Route.split 6 6 4 4 1 1 2 1 9 10 15 (Route.bc (Route.ab part539)) (Route.bc (Route.ab part568)))
private theorem part596 : Route 3 4 8 0 4 11 5 :=
  (Route.split 3 4 2 6 0 0 2 2 2 9 5 (Route.bc (Route.ab part135)) part127)
private theorem part597 : Route 3 8 8 1 5 10 10 :=
  (Route.split 3 8 4 4 0 1 4 1 5 5 10 (Route.bc part596) (Route.bc part462))
private theorem part598 : Route 6 8 8 2 4 19 21 :=
  (Route.ab (Route.bc (Route.split 8 8 3 3 1 1 10 9 10 11 4 (Route.bc (Route.ab part597)) (Route.bc (Route.ab part493)))))
private theorem part599 : Route 6 8 14 4 7 36 17 :=
  (Route.split 6 8 6 8 2 2 3 4 15 21 17 (Route.bc part595) (Route.bc part598))
private theorem part600 : Route 6 14 16 9 11 34 31 :=
  (Route.split 6 14 8 8 4 5 7 4 17 17 31 (Route.bc part599) (Route.bc part579))
private theorem part601 : Route 6 14 31 19 21 64 21 :=
  (Route.split 6 14 15 16 10 9 10 11 30 34 21 part567 part600)
private theorem part602 : Route 6 28 31 40 41 43 40 :=
  (Route.bc (Route.split 6 31 14 14 21 19 20 21 19 21 43 (Route.bc part594) (Route.bc part601)))
private theorem part603 : Route 6 28 61 80 81 83 0 :=
  (Route.split 6 28 30 31 40 40 40 41 40 43 0 part566 part602)
private theorem part604 : Route 6 14 30 20 20 60 20 :=
  (Route.ab (Route.bc (Route.split 14 30 3 3 10 10 30 30 10 10 20 (Route.bc (Route.ab part560)) (Route.bc (Route.ab part560)))))
private theorem part605 : Route 6 7 9 3 3 21 17 :=
  (Route.split 6 7 3 6 1 2 1 2 7 14 17 (Route.bc (Route.ab part428)) (Route.bc part429))
private theorem part606 : Route 6 7 15 5 5 35 15 :=
  (Route.split 6 7 6 9 2 3 2 3 14 21 15 (Route.bc part429) part605)
private theorem part607 : Route 6 7 30 10 10 70 10 :=
  (Route.split 6 7 15 15 5 5 5 5 35 35 10 part606 part606)
private theorem part608 : Route 3 6 8 2 2 10 6 :=
  (Route.split 3 6 4 4 1 1 1 1 5 5 6 (Route.bc part117) (Route.bc part117))
private theorem part609 : Route 3 8 14 3 7 15 9 :=
  (Route.split 3 8 6 8 2 1 2 5 6 9 9 (Route.bc part608) part493)
private theorem part610 : Route 3 8 16 2 10 18 10 :=
  (Route.split 3 8 8 8 1 1 5 5 9 9 10 part493 part493)
private theorem part611 : Route 3 8 30 5 17 33 7 :=
  (Route.split 3 8 14 16 3 2 7 10 15 18 7 part609 part610)
private theorem part612 : Route 3 7 8 1 6 10 8 :=
  (Route.split 3 7 4 4 0 1 2 4 6 4 8 (Route.bc part142) (Route.bc part307))
private theorem part613 : Route 3 8 8 2 2 9 10 :=
  (Route.bc (Route.split 3 8 4 4 1 1 1 1 5 5 9 (Route.bc part462) (Route.bc part462)))
private theorem part614 : Route 3 8 15 3 8 18 8 :=
  (Route.split 3 8 7 8 1 2 6 2 8 10 8 (Route.bc part612) (Route.bc part613))
private theorem part615 : Route 3 8 30 6 16 36 5 :=
  (Route.split 3 8 15 15 3 3 8 8 18 18 5 part614 part614)
private theorem part616 : Route 6 8 30 11 11 69 12 :=
  (Route.ab (Route.bc (Route.split 8 30 3 3 5 6 33 36 7 5 11 (Route.bc (Route.ab part611)) (Route.bc (Route.ab part615)))))
private theorem part617 : Route 6 15 30 21 21 59 22 :=
  (Route.bc (Route.split 6 30 7 8 10 11 10 11 10 12 59 (Route.bc part607) (Route.bc part616)))
private theorem part618 : Route 6 29 30 41 41 39 42 :=
  (Route.bc (Route.split 6 30 14 15 20 21 20 21 20 22 39 (Route.bc part604) (Route.bc part617)))
private theorem part619 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part7) part378)
private theorem part620 : Route 2 2 6 0 6 6 0 :=
  (Route.split 2 2 3 3 0 0 3 3 3 3 0 part56 part56)
private theorem part621 : Route 2 4 6 1 9 5 0 :=
  (Route.bc (Route.split 2 6 2 2 1 0 3 6 0 0 5 (Route.bc part619) (Route.bc part620)))
private theorem part622 : Route 2 4 6 0 10 4 2 :=
  (Route.split 2 4 3 3 0 0 5 5 2 2 2 (Route.bc part135) (Route.bc part135))
private theorem part623 : Route 4 4 6 1 9 9 2 :=
  (Route.bc (Route.split 4 6 2 2 1 0 5 4 0 2 9 (Route.bc (Route.ab part621)) (Route.bc (Route.ab part622))))
private theorem part624 : Route 4 6 7 1 18 3 9 :=
  (Route.split 4 6 3 4 0 1 9 9 1 2 9 (Route.bc (Route.ab part538)) (Route.bc part623))
private theorem part625 : Route 2 6 7 1 18 0 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 9 9 3 2 0 (Route.bc part141) (Route.bc part469)))
private theorem part626 : Route 4 6 7 2 17 0 10 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 0 0 5 5 17 (Route.bc (Route.ab part625)) (Route.bc (Route.ab part625)))))
private theorem part627 : Route 6 7 8 3 3 19 16 :=
  (Route.split 6 7 4 4 1 2 3 0 9 10 16 (Route.bc (Route.ab part624)) (Route.bc (Route.ab part626)))
private theorem part628 : Route 6 7 15 5 4 38 14 :=
  (Route.split 6 7 7 8 2 3 1 3 19 19 14 (Route.bc part511) part627)
private theorem part629 : Route 6 14 15 10 8 33 28 :=
  (Route.bc (Route.split 6 15 7 7 5 5 4 4 14 14 33 (Route.bc part628) (Route.bc part628)))
private theorem part630 : Route 3 4 9 2 3 11 3 :=
  (Route.split 3 4 4 5 1 1 1 2 5 6 3 (Route.bc part116) part149)
private theorem part631 : Route 3 4 15 2 5 20 3 :=
  (Route.split 3 4 6 9 0 2 2 3 9 11 3 part127 part630)
private theorem part632 : Route 3 10 15 5 10 17 8 :=
  (Route.bc (Route.split 3 15 4 6 2 3 5 5 3 5 17 (Route.bc part631) (Route.bc part478)))
private theorem part633 : Route 3 15 17 7 18 15 15 :=
  (Route.split 3 15 7 10 2 5 8 10 7 8 15 (Route.bc part479) (Route.bc part632))
private theorem part634 : Route 2 3 9 0 12 4 2 :=
  (Route.split 2 3 4 5 0 0 5 7 2 2 2 part135 part147)
private theorem part635 : Route 3 4 9 0 5 12 5 :=
  (Route.bc (Route.split 3 9 2 2 0 0 1 4 3 2 12 (Route.bc (Route.ab part555)) (Route.bc (Route.ab part634))))
private theorem part636 : Route 3 8 9 0 7 12 11 :=
  (Route.bc (Route.split 3 9 4 4 0 0 5 2 5 6 12 (Route.bc part635) (Route.bc part556)))
private theorem part637 : Route 3 9 15 3 11 18 9 :=
  (Route.split 3 9 7 8 3 0 4 7 7 11 9 (Route.bc part471) (Route.bc part636))
private theorem part638 : Route 3 15 17 6 19 17 15 :=
  (Route.split 3 15 8 9 3 3 8 11 8 9 15 (Route.bc part614) (Route.bc part637))
private theorem part639 : Route 6 15 17 13 12 32 30 :=
  (Route.ab (Route.bc (Route.split 15 17 3 3 7 6 15 17 15 15 12 (Route.bc (Route.ab part633)) (Route.bc (Route.ab part638)))))
private theorem part640 : Route 6 15 31 23 20 60 20 :=
  (Route.split 6 15 14 17 10 13 8 12 28 32 20 (Route.bc part629) part639)
private theorem part641 : Route 6 29 31 42 41 41 41 :=
  (Route.bc (Route.split 6 31 14 15 19 23 21 20 21 20 41 (Route.bc part601) (Route.bc part640)))
private theorem part642 : Route 6 29 61 83 82 80 0 :=
  (Route.split 6 29 30 31 41 42 41 41 39 41 0 part618 part641)
private theorem part643 : Route 6 57 61 163 163 0 0 :=
  (Route.bc (Route.split 6 61 28 29 80 83 81 82 0 0 0 (Route.bc part603) (Route.bc part642)))
private theorem part644 : Route 12 57 61 326 0 0 0 :=
  (Route.ab (Route.bc (Route.split 57 61 6 6 163 163 0 0 0 0 0 (Route.bc (Route.ab part643)) (Route.bc (Route.ab part643)))))
theorem route_12_57_61 : Route 12 57 61 326 0 0 0 := part644
private theorem part645 : Route 1 6 6 0 18 0 3 :=
  (Route.split 1 6 3 3 0 0 9 9 0 0 3 (Route.bc part298) (Route.bc part298))
private theorem part646 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part23) (Route.bc (Route.ab part199)))
private theorem part647 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part199)) part646)
private theorem part648 : Route 2 6 6 0 18 1 5 :=
  (Route.bc (Route.split 2 6 2 4 0 0 5 13 2 3 1 (Route.bc (Route.ab part22)) (Route.bc part647)))
private theorem part649 : Route 3 6 6 0 18 1 8 :=
  (Route.ab (Route.bc (Route.split 6 6 1 2 0 0 0 1 3 5 18 (Route.bc (Route.ab part645)) (Route.bc (Route.ab part648)))))
private theorem part650 : Route 3 6 10 1 29 1 7 :=
  (Route.split 3 6 4 6 1 0 11 18 0 1 7 (Route.bc part382) part649)
private theorem part651 : Route 3 6 17 2 48 2 6 :=
  (Route.split 3 6 7 10 1 1 19 29 1 1 6 part428 part650)
private theorem part652 : Route 3 6 31 4 86 4 4 :=
  (Route.split 3 6 14 17 2 2 38 48 2 2 4 part536 part651)
private theorem part653 : Route 6 6 31 8 8 82 8 :=
  (Route.bc (Route.split 6 31 3 3 4 4 4 4 4 4 82 (Route.bc (Route.ab part652)) (Route.bc (Route.ab part652))))
private theorem part654 : Route 6 12 31 16 16 74 16 :=
  (Route.bc (Route.split 6 31 6 6 8 8 8 8 8 8 74 (Route.bc part653) (Route.bc part653)))
private theorem part655 : Route 2 3 4 0 4 3 2 :=
  (Route.split 2 3 2 2 0 0 1 3 2 1 2 (Route.bc part8) (Route.bc (Route.ab part99)))
private theorem part656 : Route 3 4 4 0 3 4 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 3 4 2 4 (Route.bc (Route.ab part319)) (Route.bc (Route.ab part655))))
private theorem part657 : Route 3 4 7 0 3 12 4 :=
  (Route.split 3 4 3 4 0 0 0 3 6 6 4 (Route.bc part406) (Route.bc part656))
private theorem part658 : Route 4 6 7 1 18 2 10 :=
  (Route.bc (Route.split 4 7 3 3 1 0 6 12 6 4 2 (Route.bc (Route.ab part321)) (Route.bc (Route.ab part657))))
private theorem part659 : Route 3 5 6 0 15 9 0 :=
  (Route.bc (Route.split 3 6 2 3 0 0 6 9 0 0 9 (Route.bc (Route.ab part299)) (Route.bc part282)))
private theorem part660 : Route 4 5 6 1 14 9 1 :=
  (Route.split 4 5 3 3 0 1 6 8 6 3 1 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part346)))
private theorem part661 : Route 5 6 7 1 18 1 14 :=
  (Route.split 5 6 3 4 0 1 9 9 0 1 14 (Route.bc (Route.ab part659)) (Route.bc (Route.ab part660)))
private theorem part662 : Route 6 7 9 2 3 24 17 :=
  (Route.split 6 7 4 5 1 1 2 1 10 14 17 (Route.bc (Route.ab part658)) (Route.bc (Route.ab part661)))
private theorem part663 : Route 6 7 16 4 4 43 15 :=
  (Route.split 6 7 7 9 2 2 1 3 19 24 15 (Route.bc part511) part662)
private theorem part664 : Route 6 7 31 9 8 81 10 :=
  (Route.split 6 7 15 16 5 4 4 4 38 43 10 part628 part663)
private theorem part665 : Route 6 13 31 17 16 73 18 :=
  (Route.bc (Route.split 6 31 6 7 8 9 8 8 8 10 73 (Route.bc part653) (Route.bc part664)))
private theorem part666 : Route 6 25 31 33 32 57 34 :=
  (Route.bc (Route.split 6 31 12 13 16 17 16 16 16 18 57 (Route.bc part654) (Route.bc part665)))
private theorem part667 : Route 4 6 6 0 18 0 12 :=
  (Route.bc (Route.split 4 6 3 3 0 0 9 9 6 6 0 (Route.bc (Route.ab part448)) (Route.bc (Route.ab part448))))
private theorem part668 : Route 4 6 12 1 31 2 11 :=
  (Route.split 4 6 6 6 0 1 18 13 0 2 11 part667 part385)
private theorem part669 : Route 5 6 12 2 30 4 12 :=
  (Route.split 5 6 6 6 1 1 15 15 2 2 12 part287 part287)
private theorem part670 : Route 6 9 12 3 6 29 23 :=
  (Route.bc (Route.split 6 12 4 5 1 2 2 4 11 12 29 (Route.bc (Route.ab part668)) (Route.bc (Route.ab part669))))
private theorem part671 : Route 6 12 16 7 10 39 25 :=
  (Route.split 6 12 7 9 4 3 4 6 16 23 25 (Route.bc part430) (Route.bc part670))
private theorem part672 : Route 4 6 6 2 14 1 9 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 0 1 5 4 14 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part280)))))
private theorem part673 : Route 6 6 9 3 2 23 13 :=
  (Route.split 6 6 4 5 2 1 1 1 9 14 13 (Route.bc (Route.ab part672)) (Route.bc (Route.ab part302)))
private theorem part674 : Route 6 6 16 5 4 41 11 :=
  (Route.split 6 6 7 9 2 3 2 2 18 23 11 part429 part673)
private theorem part675 : Route 3 6 7 0 19 1 9 :=
  (Route.bc (Route.split 3 7 3 3 0 0 6 13 6 3 1 (Route.bc (Route.ab part349)) (Route.bc (Route.ab part528))))
private theorem part676 : Route 6 7 8 1 2 23 18 :=
  (Route.split 6 7 3 5 0 1 1 1 9 14 18 (Route.bc (Route.ab part675)) (Route.bc (Route.ab part661)))
private theorem part677 : Route 6 7 16 4 5 42 15 :=
  (Route.split 6 7 8 8 3 1 3 2 19 23 15 part627 part676)
private theorem part678 : Route 6 13 16 9 9 37 26 :=
  (Route.bc (Route.split 6 16 6 7 5 4 4 5 11 15 37 (Route.bc part674) (Route.bc part677)))
private theorem part679 : Route 6 16 25 16 19 51 30 :=
  (Route.split 6 16 12 13 7 9 10 9 25 26 30 (Route.bc part671) (Route.bc part678))
private theorem part680 : Route 3 8 11 2 6 12 10 :=
  (Route.bc (Route.split 3 11 4 4 1 1 3 3 5 5 12 (Route.bc part118) (Route.bc part118)))
private theorem part681 : Route 3 8 25 5 13 27 7 :=
  (Route.split 3 8 11 14 2 3 6 7 12 15 7 part680 part609)
private theorem part682 : Route 3 4 5 0 1 7 6 :=
  (Route.split 3 4 2 3 0 0 0 1 3 4 6 (Route.bc (Route.ab part115)) (Route.bc part154))
private theorem part683 : Route 3 5 8 1 3 10 6 :=
  (Route.split 3 5 4 4 0 1 1 2 6 4 6 (Route.bc part682) (Route.bc part149))
private theorem part684 : Route 3 8 13 2 8 16 9 :=
  (Route.split 3 8 5 8 1 1 3 5 6 10 9 (Route.bc part683) part597)
private theorem part685 : Route 3 8 25 4 14 31 7 :=
  (Route.split 3 8 12 13 2 2 6 8 15 16 7 part450 part684)
private theorem part686 : Route 6 8 25 9 9 58 14 :=
  (Route.ab (Route.bc (Route.split 8 25 3 3 5 4 27 31 7 7 9 (Route.bc (Route.ab part681)) (Route.bc (Route.ab part685)))))
private theorem part687 : Route 6 16 25 18 18 49 28 :=
  (Route.bc (Route.split 6 25 8 8 9 9 9 9 14 14 49 (Route.bc part686) (Route.bc part686)))
private theorem part688 : Route 6 25 32 34 37 58 33 :=
  (Route.split 6 25 16 16 16 18 19 18 30 28 33 (Route.bc part679) (Route.bc part687))
private theorem part689 : Route 6 25 63 67 69 115 0 :=
  (Route.split 6 25 31 32 33 34 32 37 57 58 0 part666 part688)
private theorem part690 : Route 3 7 12 1 8 16 8 :=
  (Route.split 3 7 6 6 0 1 3 5 9 7 8 (Route.bc part339) (Route.bc part308))
private theorem part691 : Route 3 8 12 2 2 15 10 :=
  (Route.bc (Route.split 3 12 4 4 1 1 1 1 5 5 15 (Route.bc part449) (Route.bc part449)))
private theorem part692 : Route 3 12 15 3 10 18 14 :=
  (Route.split 3 12 7 8 1 2 8 2 8 10 14 (Route.bc part690) (Route.bc part691))
private theorem part693 : Route 3 4 13 3 1 15 3 :=
  (Route.split 3 4 6 7 1 2 1 0 7 8 3 part117 part470)
private theorem part694 : Route 2 3 13 0 18 1 3 :=
  (Route.split 2 3 6 7 0 0 9 9 0 1 3 part123 part141)
private theorem part695 : Route 3 4 13 0 2 18 6 :=
  (Route.bc (Route.split 3 13 2 2 0 0 1 1 3 3 18 (Route.bc (Route.ab part694)) (Route.bc (Route.ab part694))))
private theorem part696 : Route 3 8 13 3 3 15 9 :=
  (Route.bc (Route.split 3 13 4 4 3 0 1 2 3 6 15 (Route.bc part693) (Route.bc part695)))
private theorem part697 : Route 3 13 15 6 12 15 12 :=
  (Route.split 3 13 7 8 3 3 9 3 6 9 12 (Route.bc part459) (Route.bc part696))
private theorem part698 : Route 3 15 25 9 22 26 12 :=
  (Route.split 3 15 12 13 3 6 10 12 14 12 12 (Route.bc part692) (Route.bc part697))
private theorem part699 : Route 3 12 16 4 12 18 13 :=
  (Route.split 3 12 8 8 2 2 6 6 9 9 13 (Route.bc part450) (Route.bc part450))
private theorem part700 : Route 3 6 8 0 2 11 9 :=
  (Route.split 3 6 4 4 0 0 0 2 6 5 9 (Route.bc part448) (Route.bc part127))
private theorem part701 : Route 3 8 13 1 8 17 10 :=
  (Route.split 3 8 6 7 0 1 2 6 9 8 10 (Route.bc part700) (Route.bc part612))
private theorem part702 : Route 3 13 16 5 15 17 13 :=
  (Route.split 3 13 8 8 1 4 8 7 10 7 13 (Route.bc part701) (Route.bc part465))
private theorem part703 : Route 3 16 25 9 27 26 13 :=
  (Route.split 3 16 12 13 4 5 12 15 13 13 13 (Route.bc part699) (Route.bc part702))
private theorem part704 : Route 3 25 31 18 49 25 17 :=
  (Route.split 3 25 15 16 9 9 22 27 12 13 17 (Route.bc part698) (Route.bc part703))
private theorem part705 : Route 3 3 7 0 5 9 3 :=
  (Route.split 3 3 3 4 0 0 2 3 4 5 3 (Route.bc part131) part306)
private theorem part706 : Route 3 7 7 0 7 9 9 :=
  (Route.split 3 7 3 4 0 0 5 2 3 6 9 (Route.bc part705) (Route.bc part142))
private theorem part707 : Route 3 7 13 1 12 16 8 :=
  (Route.split 3 7 6 7 1 0 5 7 7 9 8 (Route.bc part308) part706)
private theorem part708 : Route 3 4 13 1 3 16 5 :=
  (Route.split 3 4 6 7 1 0 1 2 7 9 5 part117 part142)
private theorem part709 : Route 3 8 13 2 6 15 10 :=
  (Route.bc (Route.split 3 13 4 4 1 1 3 3 5 5 15 (Route.bc part708) (Route.bc part708)))
private theorem part710 : Route 3 13 15 3 18 18 14 :=
  (Route.split 3 13 7 8 1 2 12 6 8 10 14 (Route.bc part707) (Route.bc part709))
private theorem part711 : Route 3 15 25 6 28 28 15 :=
  (Route.split 3 15 12 13 3 3 10 18 14 14 15 (Route.bc part692) (Route.bc part710))
private theorem part712 : Route 3 6 16 4 6 19 4 :=
  (Route.split 3 6 8 8 2 2 2 4 10 9 4 part608 part411)
private theorem part713 : Route 3 6 16 1 7 22 7 :=
  (Route.split 3 6 6 10 0 1 2 5 9 13 7 (Route.bc part128) part137)
private theorem part714 : Route 3 12 16 5 13 18 11 :=
  (Route.bc (Route.split 3 16 6 6 4 1 6 7 4 7 18 (Route.bc part712) (Route.bc part713)))
private theorem part715 : Route 3 13 16 4 11 19 14 :=
  (Route.split 3 13 8 8 1 3 8 3 10 9 14 (Route.bc part701) (Route.bc part696))
private theorem part716 : Route 3 16 25 9 24 25 14 :=
  (Route.split 3 16 12 13 5 4 13 11 11 14 14 (Route.bc part714) (Route.bc part715))
private theorem part717 : Route 3 25 31 15 52 29 19 :=
  (Route.split 3 25 15 16 6 9 28 24 15 14 19 (Route.bc part711) (Route.bc part716))
private theorem part718 : Route 6 25 31 33 34 54 36 :=
  (Route.ab (Route.bc (Route.split 25 31 3 3 18 15 25 29 17 19 34 (Route.bc (Route.ab part704)) (Route.bc (Route.ab part717)))))
private theorem part719 : Route 6 6 9 3 3 22 13 :=
  (Route.split 6 6 4 5 2 1 1 2 9 13 13 (Route.bc (Route.ab part672)) (Route.bc (Route.ab part287)))
private theorem part720 : Route 6 6 16 5 5 40 11 :=
  (Route.split 6 6 7 9 2 3 2 3 18 22 11 part429 part719)
private theorem part721 : Route 3 4 6 0 12 9 0 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 0 0 9 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part299))))
private theorem part722 : Route 4 6 6 1 16 0 11 :=
  (Route.split 4 6 3 3 0 1 9 7 0 0 11 (Route.bc (Route.ab part721)) (Route.bc (Route.ab part382)))
private theorem part723 : Route 6 6 8 2 1 21 15 :=
  (Route.split 6 6 4 4 1 1 1 0 10 11 15 (Route.bc (Route.ab part568)) (Route.bc (Route.ab part722)))
private theorem part724 : Route 6 6 16 4 3 41 13 :=
  (Route.split 6 6 8 8 2 2 1 2 21 20 13 part723 part569)
private theorem part725 : Route 6 12 16 9 8 36 24 :=
  (Route.bc (Route.split 6 16 6 6 5 4 5 3 11 13 36 (Route.bc part720) (Route.bc part724)))
private theorem part726 : Route 6 12 32 18 16 72 15 :=
  (Route.split 6 12 16 16 9 9 8 8 36 36 15 part725 part725)
private theorem part727 : Route 3 13 32 9 26 36 9 :=
  (Route.split 3 13 16 16 4 5 11 15 19 17 9 part715 part702)
private theorem part728 : Route 6 13 32 18 17 72 18 :=
  (Route.ab (Route.bc (Route.split 13 32 3 3 9 9 36 36 9 9 17 (Route.bc (Route.ab part727)) (Route.bc (Route.ab part727)))))
private theorem part729 : Route 6 25 32 36 33 54 33 :=
  (Route.bc (Route.split 6 32 12 13 18 18 16 17 15 18 54 (Route.bc part726) (Route.bc part728)))
private theorem part730 : Route 6 25 63 69 67 108 0 :=
  (Route.split 6 25 31 32 33 36 34 33 54 54 0 part718 part729)
private theorem part731 : Route 12 25 63 136 0 223 0 :=
  (Route.ab (Route.bc (Route.split 25 63 6 6 67 69 115 108 0 0 0 (Route.bc (Route.ab part689)) (Route.bc (Route.ab part730)))))
private theorem part732 : Route 5 5 12 2 26 26 0 :=
  (Route.split 5 5 6 6 1 1 14 12 12 14 0 (Route.ab part296) part296)
private theorem part733 : Route 1 5 6 0 15 3 0 :=
  (Route.bc (Route.split 1 6 2 3 0 0 6 9 0 0 3 (Route.bc part376) (Route.bc part298)))
private theorem part734 : Route 2 5 6 0 15 6 0 :=
  (Route.ab (Route.bc (Route.split 5 6 1 1 0 0 3 3 0 0 15 (Route.bc (Route.ab part733)) (Route.bc (Route.ab part733)))))
private theorem part735 : Route 2 5 12 0 30 12 0 :=
  (Route.split 2 5 6 6 0 0 15 15 6 6 0 part734 part734)
private theorem part736 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part35)
private theorem part737 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part736)) (Route.bc (Route.ab part736))))
private theorem part738 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part737) (Route.bc part343))
private theorem part739 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part198))))
private theorem part740 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part739) part56)
private theorem part741 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part8)) part283)
private theorem part742 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part740)) (Route.bc part741))
private theorem part743 : Route 3 5 5 0 15 1 5 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 2 3 15 (Route.bc (Route.ab part738)) (Route.bc (Route.ab part742)))))
private theorem part744 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part745 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part35 part744)
private theorem part746 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part745) (Route.bc part745)))
private theorem part747 : Route 1 3 7 0 9 4 0 :=
  (Route.split 1 3 3 4 0 0 3 6 2 2 0 (Route.bc part37) part44)
private theorem part748 : Route 1 5 7 0 15 4 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 6 9 0 0 4 (Route.bc part746) (Route.bc part747)))
private theorem part749 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part9))))
private theorem part750 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 3 4 0 1 6 8 3 3 0 (Route.bc part113) (Route.bc part749))
private theorem part751 : Route 3 5 7 1 14 10 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 4 6 0 0 14 (Route.bc (Route.ab part748)) (Route.bc (Route.ab part750)))))
private theorem part752 : Route 3 5 12 1 29 15 0 :=
  (Route.split 3 5 5 7 0 1 15 14 5 10 0 (Route.bc part743) part751)
private theorem part753 : Route 5 5 12 1 27 29 0 :=
  (Route.bc (Route.split 5 12 2 3 0 1 12 15 0 0 29 (Route.bc (Route.ab part735)) (Route.bc (Route.ab part752))))
private theorem part754 : Route 5 10 12 3 55 25 0 :=
  (Route.bc (Route.split 5 12 5 5 1 2 29 26 0 0 25 (Route.bc (Route.ab part753)) (Route.bc part732)))
private theorem part755 : Route 5 12 15 5 81 0 23 :=
  (Route.split 5 12 5 10 2 3 26 55 0 0 23 (Route.bc part732) (Route.bc part754))
private theorem part756 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part21) (Route.bc part56))
private theorem part757 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part756)) (Route.bc part348))
private theorem part758 : Route 3 5 8 1 4 6 8 :=
  (Route.split 3 5 4 4 0 1 3 1 3 3 8 (Route.bc part757) (Route.bc part346))
private theorem part759 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part15) part57)
private theorem part760 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part759)) (Route.bc part294)))
private theorem part761 : Route 3 5 8 1 4 14 3 :=
  (Route.split 3 5 3 5 0 1 1 3 6 8 3 (Route.bc part294) (Route.bc part760))
private theorem part762 : Route 5 6 8 2 20 3 11 :=
  (Route.bc (Route.split 5 8 3 3 1 1 6 14 8 3 3 (Route.bc (Route.ab part758)) (Route.bc (Route.ab part761))))
private theorem part763 : Route 5 6 15 4 39 4 9 :=
  (Route.split 5 6 7 8 2 2 19 20 1 3 9 part297 part762)
private theorem part764 : Route 5 12 15 8 78 0 18 :=
  (Route.bc (Route.split 5 15 6 6 4 4 39 39 9 9 0 (Route.bc part763) (Route.bc part763)))
private theorem part765 : Route 10 12 15 13 73 0 41 :=
  (Route.ab (Route.bc (Route.split 12 15 5 5 5 8 0 0 23 18 73 (Route.bc (Route.ab part755)) (Route.bc (Route.ab part764)))))
private theorem part766 : Route 2 5 8 1 16 7 0 :=
  (Route.split 2 5 4 4 1 0 8 8 3 4 0 (Route.bc part749) (Route.bc part42))
private theorem part767 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part57)) (Route.bc part151))
private theorem part768 : Route 3 3 5 1 5 7 0 :=
  (Route.split 3 3 2 3 1 0 2 3 2 5 0 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part151)))
private theorem part769 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part741)) (Route.bc part768))
private theorem part770 : Route 3 5 8 1 16 10 1 :=
  (Route.split 3 5 3 5 0 1 8 8 3 7 1 (Route.bc (Route.ab part767)) (Route.bc part769))
private theorem part771 : Route 5 5 8 2 15 17 1 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 1 1 7 10 0 1 15 (Route.bc (Route.ab part766)) (Route.bc (Route.ab part770)))))
private theorem part772 : Route 5 5 12 3 24 24 0 :=
  (Route.split 5 5 4 8 1 2 7 17 9 15 0 (Route.bc (Route.ab part51)) (Route.ab part771))
private theorem part773 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part45) part124)
private theorem part774 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part773)) (Route.bc (Route.ab part773)))))
private theorem part775 : Route 2 5 6 0 20 4 0 :=
  (Route.split 2 5 3 3 0 0 10 10 2 2 0 (Route.bc part774) (Route.bc part774))
private theorem part776 : Route 1 5 6 0 20 2 0 :=
  (Route.split 1 5 3 3 0 0 10 10 1 1 0 (Route.bc part773) (Route.bc part773))
private theorem part777 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part83))))
private theorem part778 : Route 1 3 5 0 12 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 4 8 0 0 1 (Route.bc (Route.ab part83)) (Route.bc part777)))
private theorem part779 : Route 2 3 5 0 12 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 1 1 0 0 12 (Route.bc (Route.ab part778)) (Route.bc (Route.ab part778)))))
private theorem part780 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part46)) part333)
private theorem part781 : Route 2 5 6 1 19 1 1 :=
  (Route.split 2 5 3 3 0 1 12 7 0 1 1 (Route.bc part779) (Route.bc part780))
private theorem part782 : Route 3 5 6 1 19 3 1 :=
  (Route.ab (Route.bc (Route.split 5 6 1 2 0 1 2 1 0 1 19 (Route.bc (Route.ab part776)) (Route.bc (Route.ab part781)))))
private theorem part783 : Route 5 5 6 1 7 19 1 :=
  (Route.bc (Route.split 5 6 2 3 0 1 4 3 0 1 19 (Route.bc (Route.ab part775)) (Route.bc (Route.ab part782))))
private theorem part784 : Route 1 5 6 1 20 0 0 :=
  (Route.split 1 5 3 3 1 0 8 12 0 0 0 (Route.bc part342) (Route.bc part778))
private theorem part785 : Route 2 2 3 0 0 6 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 3 3 0 0 0 (Route.bc (Route.ab part218)) (Route.bc (Route.ab part218)))))
private theorem part786 : Route 2 2 6 0 3 9 0 :=
  (Route.split 2 2 3 3 0 0 0 3 6 3 0 part785 part56)
private theorem part787 : Route 2 4 6 0 6 9 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 3 3 0 0 9 (Route.bc part786) (Route.bc part786)))
private theorem part788 : Route 3 4 6 0 6 12 1 :=
  (Route.split 3 4 3 3 0 0 3 3 6 6 1 (Route.bc (Route.ab part348)) (Route.bc (Route.ab part348)))
private theorem part789 : Route 4 5 6 0 21 6 1 :=
  (Route.bc (Route.split 4 6 2 3 0 0 9 12 0 1 6 (Route.bc (Route.ab part787)) (Route.bc (Route.ab part788))))
private theorem part790 : Route 5 5 6 1 6 20 1 :=
  (Route.bc (Route.split 5 6 1 4 1 0 0 6 0 1 20 (Route.bc (Route.ab part784)) (Route.bc (Route.ab part789))))
private theorem part791 : Route 5 5 12 2 25 27 0 :=
  (Route.split 5 5 6 6 1 1 19 6 7 20 0 (Route.ab part783) part790)
private theorem part792 : Route 5 10 12 4 54 23 0 :=
  (Route.bc (Route.split 5 12 5 5 2 2 27 27 0 0 23 (Route.bc (Route.ab part791)) (Route.bc (Route.ab part791))))
private theorem part793 : Route 5 12 15 7 78 0 20 :=
  (Route.split 5 12 5 10 3 4 24 54 0 0 20 (Route.bc part772) (Route.bc part792))
private theorem part794 : Route 10 12 15 14 71 0 40 :=
  (Route.ab (Route.bc (Route.split 12 15 5 5 7 7 0 0 20 20 71 (Route.bc (Route.ab part793)) (Route.bc (Route.ab part793)))))
private theorem part795 : Route 10 12 30 27 144 0 27 :=
  (Route.split 10 12 15 15 13 14 73 71 0 0 27 part765 part794)
private theorem part796 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 5 5 1 0 6 6 0 1 2 part148 part113)
private theorem part797 : Route 3 4 10 2 2 11 4 :=
  (Route.bc (Route.split 3 10 2 2 1 1 1 1 2 2 11 (Route.bc (Route.ab part796)) (Route.bc (Route.ab part796))))
private theorem part798 : Route 3 6 10 3 3 10 6 :=
  (Route.bc (Route.split 3 10 2 4 1 2 1 2 2 4 10 (Route.bc (Route.ab part796)) (Route.bc part797)))
private theorem part799 : Route 3 8 10 1 5 12 11 :=
  (Route.split 3 8 2 8 0 1 0 5 3 9 11 (Route.bc (Route.ab part489)) part493)
private theorem part800 : Route 3 10 14 4 8 17 9 :=
  (Route.split 3 10 6 8 3 1 3 5 6 11 9 (Route.bc part798) (Route.bc part799))
private theorem part801 : Route 3 10 16 2 10 22 11 :=
  (Route.split 3 10 8 8 1 1 5 5 11 11 11 (Route.bc part799) (Route.bc part799))
private theorem part802 : Route 3 10 30 6 18 39 7 :=
  (Route.split 3 10 14 16 4 2 8 10 17 22 7 part800 part801)
private theorem part803 : Route 3 7 10 1 7 13 8 :=
  (Route.split 3 7 4 6 0 1 2 5 6 7 8 (Route.bc part142) (Route.bc part308))
private theorem part804 : Route 3 4 10 1 1 13 5 :=
  (Route.split 3 4 4 6 0 1 0 1 6 7 5 part461 part117)
private theorem part805 : Route 3 8 10 2 2 12 10 :=
  (Route.bc (Route.split 3 10 4 4 1 1 1 1 5 5 12 (Route.bc part804) (Route.bc part804)))
private theorem part806 : Route 3 10 15 3 9 18 11 :=
  (Route.split 3 10 7 8 1 2 7 2 8 10 11 (Route.bc part803) (Route.bc part805))
private theorem part807 : Route 3 10 30 6 18 36 8 :=
  (Route.split 3 10 15 15 3 3 9 9 18 18 8 part806 part806)
private theorem part808 : Route 6 10 30 12 12 75 15 :=
  (Route.ab (Route.bc (Route.split 10 30 3 3 6 6 39 36 7 8 12 (Route.bc (Route.ab part802)) (Route.bc (Route.ab part807)))))
private theorem part809 : Route 6 10 30 12 12 72 16 :=
  (Route.ab (Route.bc (Route.split 10 30 3 3 6 6 36 36 8 8 12 (Route.bc (Route.ab part807)) (Route.bc (Route.ab part807)))))
private theorem part810 : Route 10 12 30 24 147 0 31 :=
  (Route.bc (Route.split 10 30 6 6 12 12 75 72 15 16 0 (Route.bc (Route.ab part808)) (Route.bc (Route.ab part809))))
private theorem part811 : Route 12 20 30 51 0 120 58 :=
  (Route.bc (Route.split 12 30 10 10 27 24 0 0 27 31 120 (Route.bc (Route.ab part795)) (Route.bc (Route.ab part810))))
private theorem part812 : Route 5 6 8 1 23 2 12 :=
  (Route.split 5 6 3 5 0 1 9 14 1 1 12 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part296)))
private theorem part813 : Route 5 6 15 3 42 3 10 :=
  (Route.split 5 6 7 8 2 1 19 23 1 2 10 part297 part812)
private theorem part814 : Route 6 6 8 1 2 23 15 :=
  (Route.split 6 6 3 5 0 1 1 1 9 14 15 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part302)))
private theorem part815 : Route 6 6 15 3 3 42 13 :=
  (Route.split 6 6 7 8 2 1 1 2 19 23 13 part303 part814)
private theorem part816 : Route 6 11 15 6 6 39 23 :=
  (Route.bc (Route.split 6 15 5 6 3 3 3 3 10 13 39 (Route.bc (Route.ab part813)) (Route.bc part815)))
private theorem part817 : Route 6 6 15 3 5 40 13 :=
  (Route.split 6 6 7 8 2 1 3 2 17 23 13 part530 part814)
private theorem part818 : Route 6 11 15 7 9 36 22 :=
  (Route.bc (Route.split 6 15 5 6 4 3 4 5 9 13 36 (Route.bc (Route.ab part763)) (Route.bc part817)))
private theorem part819 : Route 6 11 30 13 15 75 16 :=
  (Route.split 6 11 15 15 6 7 6 9 39 36 16 part816 part818)
private theorem part820 : Route 2 3 11 0 15 1 3 :=
  (Route.split 2 3 5 6 0 0 6 9 1 0 3 part113 part123)
private theorem part821 : Route 3 4 11 0 2 15 6 :=
  (Route.bc (Route.split 3 11 2 2 0 0 1 1 3 3 15 (Route.bc (Route.ab part820)) (Route.bc (Route.ab part820))))
private theorem part822 : Route 3 6 11 0 3 15 9 :=
  (Route.bc (Route.split 3 11 2 4 0 0 1 2 3 6 15 (Route.bc (Route.ab part820)) (Route.bc part821)))
private theorem part823 : Route 3 9 11 3 9 12 9 :=
  (Route.split 3 9 4 7 0 3 5 4 5 7 9 (Route.bc part635) (Route.bc part471))
private theorem part824 : Route 3 11 15 3 12 18 12 :=
  (Route.split 3 11 6 9 0 3 3 9 9 9 12 (Route.bc part822) (Route.bc part823))
private theorem part825 : Route 3 11 15 5 10 15 11 :=
  (Route.split 3 11 6 9 2 3 4 6 6 9 11 (Route.bc part159) (Route.bc part444))
private theorem part826 : Route 6 11 15 8 7 33 23 :=
  (Route.ab (Route.bc (Route.split 11 15 3 3 3 5 18 15 12 11 7 (Route.bc (Route.ab part824)) (Route.bc (Route.ab part825)))))
private theorem part827 : Route 3 5 9 0 3 9 9 :=
  (Route.split 3 5 3 6 0 0 1 2 3 6 9 (Route.bc part293) part331)
private theorem part828 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part36) part37)
private theorem part829 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part828)) (Route.bc (Route.ab part828)))))
private theorem part830 : Route 3 4 5 0 0 5 8 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 4 4 5 (Route.bc (Route.ab part829)) (Route.bc (Route.ab part829))))
private theorem part831 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part341)) part324)
private theorem part832 : Route 3 5 5 2 1 3 7 :=
  (Route.bc (Route.split 3 5 2 3 0 2 0 1 4 3 3 (Route.bc (Route.ab part829)) (Route.bc part831)))
private theorem part833 : Route 3 5 9 2 1 15 3 :=
  (Route.split 3 5 4 5 0 2 0 1 8 7 3 (Route.bc part830) (Route.bc part832))
private theorem part834 : Route 5 6 9 2 24 1 12 :=
  (Route.bc (Route.split 5 9 3 3 0 2 9 15 9 3 1 (Route.bc (Route.ab part827)) (Route.bc (Route.ab part833))))
private theorem part835 : Route 5 6 15 3 39 3 11 :=
  (Route.split 5 6 6 9 1 2 15 24 2 1 11 part287 part834)
private theorem part836 : Route 3 6 7 1 19 0 8 :=
  (Route.split 3 6 3 4 0 1 9 10 0 0 8 (Route.bc part282) (Route.bc part582))
private theorem part837 : Route 6 6 7 2 1 18 15 :=
  (Route.bc (Route.split 6 7 3 3 1 1 1 0 7 8 18 (Route.bc (Route.ab part428)) (Route.bc (Route.ab part836))))
private theorem part838 : Route 6 6 15 4 3 38 13 :=
  (Route.split 6 6 7 8 2 2 1 2 18 20 13 part837 part569)
private theorem part839 : Route 6 11 15 7 6 35 24 :=
  (Route.bc (Route.split 6 15 5 6 3 4 3 3 11 13 35 (Route.bc (Route.ab part835)) (Route.bc part838)))
private theorem part840 : Route 6 11 30 15 13 68 16 :=
  (Route.split 6 11 15 15 8 7 7 6 33 35 16 part826 part839)
private theorem part841 : Route 11 12 30 28 143 0 32 :=
  (Route.bc (Route.split 11 30 6 6 13 15 75 68 16 16 0 (Route.bc (Route.ab part819)) (Route.bc (Route.ab part840))))
private theorem part842 : Route 12 21 30 55 0 116 59 :=
  (Route.bc (Route.split 12 30 10 11 27 28 0 0 27 32 116 (Route.bc (Route.ab part795)) (Route.bc (Route.ab part841))))
private theorem part843 : Route 12 30 41 106 0 117 65 :=
  (Route.split 12 30 20 21 51 55 0 0 58 59 65 (Route.bc part811) (Route.bc part842))
private theorem part844 : Route 2 4 6 0 11 5 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 4 7 1 0 5 (Route.bc part24) (Route.bc (Route.ab part380))))
private theorem part845 : Route 4 4 6 0 10 11 2 :=
  (Route.bc (Route.split 4 6 2 2 0 0 5 5 1 1 11 (Route.bc (Route.ab part844)) (Route.bc (Route.ab part844))))
private theorem part846 : Route 4 6 8 1 21 2 10 :=
  (Route.split 4 6 4 4 0 1 10 11 2 0 10 (Route.bc part845) (Route.bc (Route.ab part589)))
private theorem part847 : Route 6 8 10 3 4 25 19 :=
  (Route.split 6 8 4 6 1 2 2 2 10 15 19 (Route.bc (Route.ab part846)) (Route.bc part569))
private theorem part848 : Route 6 8 20 6 8 50 16 :=
  (Route.split 6 8 10 10 3 3 4 4 25 25 16 part847 part847)
private theorem part849 : Route 6 8 12 4 2 30 19 :=
  (Route.split 6 8 6 6 2 2 1 1 15 15 19 (Route.bc part723) (Route.bc part723))
private theorem part850 : Route 6 8 20 7 4 49 16 :=
  (Route.split 6 8 8 12 3 4 2 2 19 30 16 part578 part849)
private theorem part851 : Route 6 16 20 13 12 43 32 :=
  (Route.bc (Route.split 6 20 8 8 6 7 8 4 16 16 43 (Route.bc part848) (Route.bc part850)))
private theorem part852 : Route 3 4 10 1 3 14 4 :=
  (Route.split 3 4 4 6 1 0 1 2 5 9 4 (Route.bc part116) part127)
private theorem part853 : Route 4 6 10 3 25 1 8 :=
  (Route.bc (Route.split 4 10 3 3 1 2 14 11 4 4 1 (Route.bc (Route.ab part852)) (Route.bc (Route.ab part797))))
private theorem part854 : Route 3 3 5 0 0 10 3 :=
  (Route.split 3 3 2 3 0 0 0 0 4 6 3 (Route.bc (Route.ab part292)) (Route.bc part281))
private theorem part855 : Route 3 5 5 0 0 5 10 :=
  (Route.split 3 5 2 3 0 0 0 0 2 3 10 (Route.bc (Route.ab part774)) (Route.bc part854))
private theorem part856 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part780)) (Route.bc part767))
private theorem part857 : Route 3 5 10 1 3 17 4 :=
  (Route.split 3 5 5 5 0 1 0 3 10 7 4 (Route.bc part855) (Route.bc part856))
private theorem part858 : Route 3 5 7 1 2 6 8 :=
  (Route.split 3 5 3 4 0 1 1 1 3 3 8 (Route.bc part293) (Route.bc part346))
private theorem part859 : Route 3 5 10 1 3 9 8 :=
  (Route.split 3 5 3 7 0 1 1 2 3 6 8 (Route.bc part293) part858)
private theorem part860 : Route 5 6 10 2 26 2 12 :=
  (Route.bc (Route.split 5 10 3 3 1 1 17 9 4 8 2 (Route.bc (Route.ab part857)) (Route.bc (Route.ab part859))))
private theorem part861 : Route 6 9 10 5 3 23 20 :=
  (Route.bc (Route.split 6 10 4 5 3 2 1 2 8 12 23 (Route.bc (Route.ab part853)) (Route.bc (Route.ab part860))))
private theorem part862 : Route 6 10 17 8 7 39 20 :=
  (Route.split 6 10 8 9 3 5 4 3 19 20 20 (Route.bc part847) (Route.bc part861))
private theorem part863 : Route 6 17 20 16 14 40 31 :=
  (Route.split 6 17 10 10 8 8 7 7 20 20 31 (Route.bc part862) (Route.bc part862))
private theorem part864 : Route 6 20 33 29 26 63 27 :=
  (Route.split 6 20 16 17 13 16 12 14 32 31 27 (Route.bc part851) (Route.bc part863))
private theorem part865 : Route 3 10 10 2 6 12 12 :=
  (Route.split 3 10 4 6 1 1 1 5 5 7 12 (Route.bc part804) (Route.bc part137))
private theorem part866 : Route 3 10 16 3 11 19 11 :=
  (Route.split 3 10 6 10 1 2 5 6 7 12 11 (Route.bc part137) part865)
private theorem part867 : Route 3 8 11 2 7 13 9 :=
  (Route.split 3 8 4 7 1 1 1 6 5 8 9 (Route.bc part462) (Route.bc part612))
private theorem part868 : Route 3 11 16 4 14 18 11 :=
  (Route.split 3 11 8 8 2 2 7 7 9 9 11 (Route.bc part867) (Route.bc part867))
private theorem part869 : Route 3 16 21 7 25 22 15 :=
  (Route.split 3 16 10 11 3 4 11 14 11 11 15 (Route.bc part866) (Route.bc part868))
private theorem part870 : Route 3 9 10 3 7 11 9 :=
  (Route.bc (Route.split 3 10 4 5 1 2 1 6 5 4 11 (Route.bc part804) (Route.bc part134)))
private theorem part871 : Route 3 10 17 5 9 19 9 :=
  (Route.split 3 10 8 9 2 3 2 7 10 9 9 (Route.bc part805) (Route.bc part870))
private theorem part872 : Route 3 3 5 0 4 6 3 :=
  (Route.split 3 3 2 3 0 0 2 2 2 4 3 (Route.bc (Route.ab part38)) (Route.bc part131))
private theorem part873 : Route 3 5 5 0 5 6 6 :=
  (Route.split 3 5 2 3 0 0 1 4 3 3 6 (Route.bc (Route.ab part113)) (Route.bc part872))
private theorem part874 : Route 3 5 11 0 8 15 6 :=
  (Route.split 3 5 5 6 0 0 5 3 6 9 6 part873 part163)
private theorem part875 : Route 3 4 5 2 0 5 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 0 0 2 2 5 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part148))))
private theorem part876 : Route 3 5 6 3 0 6 4 :=
  (Route.split 3 5 2 4 1 2 0 0 2 4 4 (Route.bc (Route.ab part148)) (Route.bc part875))
private theorem part877 : Route 3 6 11 3 2 12 6 :=
  (Route.split 3 6 5 6 3 0 0 2 4 8 6 (Route.bc part876) part128)
private theorem part878 : Route 3 11 11 3 10 12 12 :=
  (Route.split 3 11 5 6 0 3 8 2 6 6 12 (Route.bc part874) (Route.bc part877))
private theorem part879 : Route 3 11 17 3 13 21 12 :=
  (Route.split 3 11 6 11 0 3 3 10 9 12 12 (Route.bc part822) part878)
private theorem part880 : Route 3 17 21 8 22 21 16 :=
  (Route.split 3 17 10 11 5 3 9 13 9 12 16 (Route.bc part871) (Route.bc part879))
private theorem part881 : Route 3 21 33 15 47 31 14 :=
  (Route.split 3 21 16 17 7 8 25 22 15 16 14 (Route.bc part869) (Route.bc part880))
private theorem part882 : Route 6 21 33 30 32 62 28 :=
  (Route.ab (Route.bc (Route.split 21 33 3 3 15 15 31 31 14 14 32 (Route.bc (Route.ab part881)) (Route.bc (Route.ab part881)))))
private theorem part883 : Route 6 33 41 59 58 55 33 :=
  (Route.split 6 33 20 21 29 30 26 32 27 28 33 (Route.bc part864) (Route.bc part882))
private theorem part884 : Route 6 8 10 4 3 23 19 :=
  (Route.split 6 8 4 6 2 2 2 1 8 15 19 (Route.bc (Route.ab part544)) (Route.bc part723))
private theorem part885 : Route 4 5 6 1 13 11 0 :=
  (Route.bc (Route.split 4 6 2 3 0 1 6 7 0 0 11 (Route.bc (Route.ab part588)) (Route.bc (Route.ab part382))))
private theorem part886 : Route 4 5 6 0 12 12 2 :=
  (Route.split 4 5 3 3 0 0 6 6 6 6 2 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part114)))
private theorem part887 : Route 4 6 10 1 25 2 11 :=
  (Route.split 4 6 5 5 1 0 13 12 0 2 11 (Route.bc part885) (Route.bc part886))
private theorem part888 : Route 4 6 10 2 24 3 9 :=
  (Route.split 4 6 4 6 1 1 8 16 2 1 9 (Route.bc part587) part568)
private theorem part889 : Route 6 8 10 3 5 23 20 :=
  (Route.bc (Route.split 6 10 4 4 1 2 2 3 11 9 23 (Route.bc (Route.ab part887)) (Route.bc (Route.ab part888))))
private theorem part890 : Route 6 8 20 7 8 46 16 :=
  (Route.split 6 8 10 10 4 3 3 5 23 23 16 part884 part889)
private theorem part891 : Route 6 16 20 14 16 39 32 :=
  (Route.bc (Route.split 6 20 8 8 7 7 8 8 16 16 39 (Route.bc part890) (Route.bc part890)))
private theorem part892 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part95)) part1)
private theorem part893 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part892) (Route.bc part35)))
private theorem part894 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part893)) (Route.bc part56))
private theorem part895 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part894)) part151)
private theorem part896 : Route 3 5 6 0 15 8 1 :=
  (Route.split 3 5 3 3 0 0 9 6 3 5 1 (Route.bc (Route.ab part293)) (Route.bc (Route.ab part895)))
private theorem part897 : Route 5 5 6 0 14 15 1 :=
  (Route.bc (Route.split 5 6 2 3 0 0 6 8 0 1 15 (Route.bc (Route.ab part734)) (Route.bc (Route.ab part896))))
private theorem part898 : Route 5 6 9 1 26 1 13 :=
  (Route.split 5 6 4 5 1 0 11 15 0 1 13 (Route.bc (Route.ab part885)) (Route.bc (Route.ab part897)))
private theorem part899 : Route 4 5 6 2 11 10 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 5 5 0 0 11 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part291)))))
private theorem part900 : Route 5 6 9 3 24 1 10 :=
  (Route.split 5 6 4 5 2 1 10 14 0 1 10 (Route.bc (Route.ab part899)) (Route.bc (Route.ab part296)))
private theorem part901 : Route 6 9 10 4 2 23 23 :=
  (Route.split 6 9 5 5 1 3 1 1 13 10 23 (Route.bc (Route.ab part898)) (Route.bc (Route.ab part900)))
private theorem part902 : Route 5 6 10 2 24 2 13 :=
  (Route.split 5 6 5 5 1 1 12 12 1 1 13 (Route.bc part296) (Route.bc part296))
private theorem part903 : Route 6 9 10 3 4 23 24 :=
  (Route.bc (Route.split 6 10 4 5 1 2 2 2 11 13 23 (Route.bc (Route.ab part887)) (Route.bc (Route.ab part902))))
private theorem part904 : Route 6 9 20 7 6 46 20 :=
  (Route.split 6 9 10 10 4 3 2 4 23 23 20 part901 part903)
private theorem part905 : Route 6 17 20 14 14 39 36 :=
  (Route.bc (Route.split 6 20 8 9 7 7 8 6 16 20 39 (Route.bc part890) (Route.bc part904)))
private theorem part906 : Route 6 20 33 28 30 68 25 :=
  (Route.split 6 20 16 17 14 14 16 14 32 36 25 (Route.bc part891) (Route.bc part905))
private theorem part907 : Route 3 8 9 0 4 12 12 :=
  (Route.bc (Route.split 3 9 4 4 0 0 2 2 6 6 12 (Route.bc part556) (Route.bc part556)))
private theorem part908 : Route 3 9 16 3 10 20 9 :=
  (Route.split 3 9 8 8 3 0 6 4 8 12 9 (Route.bc part464) (Route.bc part907))
private theorem part909 : Route 3 16 21 8 23 20 15 :=
  (Route.split 3 16 9 12 3 5 10 13 9 11 15 (Route.bc part908) (Route.bc part714))
private theorem part910 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 part115 part148)
private theorem part911 : Route 3 4 9 2 0 11 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 0 0 2 2 11 (Route.bc (Route.ab part910)) (Route.bc (Route.ab part910))))
private theorem part912 : Route 3 9 9 3 5 9 10 :=
  (Route.split 3 9 4 5 2 1 0 5 4 5 10 (Route.bc part911) (Route.bc part140))
private theorem part913 : Route 3 9 17 3 9 22 9 :=
  (Route.split 3 9 8 9 0 3 4 5 12 10 9 (Route.bc part907) (Route.bc part912))
private theorem part914 : Route 3 6 17 2 6 23 6 :=
  (Route.split 3 6 6 11 0 2 2 4 9 14 6 (Route.bc part128) part159)
private theorem part915 : Route 3 12 17 4 12 21 12 :=
  (Route.bc (Route.split 3 17 6 6 2 2 6 6 6 6 21 (Route.bc part914) (Route.bc part914)))
private theorem part916 : Route 3 17 21 7 21 21 18 :=
  (Route.split 3 17 9 12 3 4 9 12 9 12 18 (Route.bc part913) (Route.bc part915))
private theorem part917 : Route 3 21 33 15 44 33 13 :=
  (Route.split 3 21 16 17 8 7 23 21 15 18 13 (Route.bc part909) (Route.bc part916))
private theorem part918 : Route 6 21 33 30 29 66 26 :=
  (Route.ab (Route.bc (Route.split 21 33 3 3 15 15 33 33 13 13 29 (Route.bc (Route.ab part917)) (Route.bc (Route.ab part917)))))
private theorem part919 : Route 6 33 41 58 59 51 38 :=
  (Route.split 6 33 20 21 28 30 30 29 25 26 38 (Route.bc part906) (Route.bc part918))
private theorem part920 : Route 12 33 41 117 0 106 71 :=
  (Route.ab (Route.bc (Route.split 33 41 6 6 59 58 55 51 33 38 0 (Route.bc (Route.ab part883)) (Route.bc (Route.ab part919)))))
private theorem part921 : Route 12 41 63 223 0 136 0 :=
  (Route.split 12 41 30 33 106 117 0 0 65 71 0 (Route.bc part843) (Route.bc part920))
private theorem part922 : Route 12 63 66 359 0 0 0 :=
  (Route.split 12 63 25 41 136 223 0 0 0 0 0 (Route.bc part731) (Route.bc part921))
theorem route_12_63_66 : Route 12 63 66 359 0 0 0 := part922
private theorem part923 : Route 3 8 16 3 7 20 8 :=
  (Route.split 3 8 8 8 2 1 2 5 10 10 8 (Route.bc part613) part597)
private theorem part924 : Route 3 16 17 6 17 17 17 :=
  (Route.split 3 16 8 9 3 3 7 10 8 9 17 (Route.bc part923) (Route.bc part908))
private theorem part925 : Route 2 3 17 0 24 1 3 :=
  (Route.split 2 3 8 9 0 0 12 12 0 1 3 part489 part555)
private theorem part926 : Route 3 4 17 0 2 24 6 :=
  (Route.bc (Route.split 3 17 2 2 0 0 1 1 3 3 24 (Route.bc (Route.ab part925)) (Route.bc (Route.ab part925))))
private theorem part927 : Route 3 4 17 3 1 21 3 :=
  (Route.split 3 4 8 9 1 2 1 0 10 11 3 part462 part911)
private theorem part928 : Route 3 8 17 3 3 21 9 :=
  (Route.bc (Route.split 3 17 4 4 0 3 2 1 6 3 21 (Route.bc part926) (Route.bc part927)))
private theorem part929 : Route 3 8 10 1 3 14 10 :=
  (Route.split 3 8 4 6 1 0 1 2 5 9 10 (Route.bc part462) (Route.bc part700))
private theorem part930 : Route 3 8 17 2 9 22 9 :=
  (Route.split 3 8 7 10 1 1 6 3 8 14 9 (Route.bc part612) part929)
private theorem part931 : Route 3 16 17 5 12 19 18 :=
  (Route.bc (Route.split 3 17 8 8 3 2 3 9 9 9 19 (Route.bc part928) (Route.bc part930)))
private theorem part932 : Route 3 16 34 11 29 36 12 :=
  (Route.split 3 16 17 17 6 5 17 12 17 19 12 part924 part931)
private theorem part933 : Route 3 9 17 3 12 21 9 :=
  (Route.split 3 9 8 9 0 3 7 5 11 10 9 (Route.bc part636) (Route.bc part912))
private theorem part934 : Route 3 17 17 5 21 18 19 :=
  (Route.split 3 17 8 9 2 3 9 12 9 9 19 (Route.bc part930) (Route.bc part933))
private theorem part935 : Route 3 17 17 6 15 18 18 :=
  (Route.split 3 17 8 9 3 3 3 12 9 9 18 (Route.bc part928) (Route.bc part933))
private theorem part936 : Route 3 17 34 11 36 36 13 :=
  (Route.split 3 17 17 17 5 6 21 15 18 18 13 part934 part935)
private theorem part937 : Route 3 33 34 22 65 25 25 :=
  (Route.bc (Route.split 3 34 16 17 11 11 29 36 12 13 25 (Route.bc part932) (Route.bc part936)))
private theorem part938 : Route 3 8 17 5 8 19 6 :=
  (Route.split 3 8 8 9 2 3 2 6 10 9 6 (Route.bc part613) part464)
private theorem part939 : Route 3 17 17 8 20 15 16 :=
  (Route.split 3 17 8 9 5 3 8 12 6 9 16 (Route.bc part938) (Route.bc part933))
private theorem part940 : Route 3 17 34 14 35 33 10 :=
  (Route.split 3 17 17 17 8 6 20 15 15 18 10 part939 part935)
private theorem part941 : Route 3 34 34 25 71 22 23 :=
  (Route.bc (Route.split 3 34 17 17 11 14 36 35 13 10 22 (Route.bc part936) (Route.bc part940)))
private theorem part942 : Route 3 34 67 47 136 48 0 :=
  (Route.split 3 34 33 34 22 25 65 71 25 23 0 (Route.bc part937) (Route.bc part941))
private theorem part943 : Route 3 4 4 0 3 5 5 :=
  (Route.split 3 4 2 2 0 0 1 2 3 2 5 (Route.bc (Route.ab part483)) (Route.bc (Route.ab part135)))
private theorem part944 : Route 3 4 10 0 5 14 5 :=
  (Route.split 3 4 4 6 0 0 3 2 5 9 5 part943 part127)
private theorem part945 : Route 3 8 10 1 6 13 10 :=
  (Route.bc (Route.split 3 10 4 4 0 1 5 1 5 5 13 (Route.bc part944) (Route.bc part804)))
private theorem part946 : Route 3 10 16 3 8 20 11 :=
  (Route.split 3 10 8 8 2 1 2 6 10 10 11 (Route.bc part805) (Route.bc part945))
private theorem part947 : Route 3 16 18 6 15 19 17 :=
  (Route.split 3 16 8 10 3 3 7 8 8 11 17 (Route.bc part923) (Route.bc part946))
private theorem part948 : Route 3 16 35 12 32 36 11 :=
  (Route.split 3 16 17 18 6 6 17 15 17 19 11 part924 part947)
private theorem part949 : Route 3 17 18 6 24 18 18 :=
  (Route.split 3 17 9 9 3 3 12 12 9 9 18 (Route.bc part933) (Route.bc part933))
private theorem part950 : Route 3 17 35 12 39 36 12 :=
  (Route.split 3 17 17 18 6 6 15 24 18 18 12 part935 part949)
private theorem part951 : Route 3 33 35 24 71 24 23 :=
  (Route.bc (Route.split 3 35 16 17 12 12 32 39 11 12 24 (Route.bc part948) (Route.bc part950)))
private theorem part952 : Route 3 34 35 24 78 24 24 :=
  (Route.bc (Route.split 3 35 17 17 12 12 39 39 12 12 24 (Route.bc part950) (Route.bc part950)))
private theorem part953 : Route 3 35 67 48 149 47 0 :=
  (Route.split 3 35 33 34 24 24 71 78 23 24 0 (Route.bc part951) (Route.bc part952))
private theorem part954 : Route 3 67 69 95 285 0 0 :=
  (Route.split 3 67 34 35 47 48 136 149 0 0 0 (Route.bc part942) (Route.bc part953))
private theorem part955 : Route 6 67 69 190 190 0 0 :=
  (Route.ab (Route.bc (Route.split 67 69 3 3 95 95 0 0 0 0 190 (Route.bc (Route.ab part954)) (Route.bc (Route.ab part954)))))
private theorem part956 : Route 12 67 69 380 0 0 0 :=
  (Route.ab (Route.bc (Route.split 67 69 6 6 190 190 0 0 0 0 0 (Route.bc (Route.ab part955)) (Route.bc (Route.ab part955)))))
theorem route_12_67_69 : Route 12 67 69 380 0 0 0 := part956
private theorem part957 : Route 3 17 18 6 18 18 19 :=
  (Route.split 3 17 9 9 3 3 9 9 9 9 19 (Route.bc part913) (Route.bc part913))
private theorem part958 : Route 3 17 36 12 36 36 13 :=
  (Route.split 3 17 18 18 6 6 18 18 18 18 13 part957 part957)
private theorem part959 : Route 3 17 39 13 39 39 12 :=
  (Route.split 3 17 18 21 6 7 18 21 18 21 12 part957 part916)
private theorem part960 : Route 3 17 75 25 75 75 0 :=
  (Route.split 3 17 36 39 12 13 36 39 36 39 0 part958 part959)
private theorem part961 : Route 3 34 75 50 150 50 0 :=
  (Route.bc (Route.split 3 75 17 17 25 25 75 75 0 0 50 (Route.bc part960) (Route.bc part960)))
private theorem part962 : Route 3 68 75 100 300 0 0 :=
  (Route.bc (Route.split 3 75 34 34 50 50 150 150 0 0 0 (Route.bc part961) (Route.bc part961)))
private theorem part963 : Route 6 68 75 200 200 0 0 :=
  (Route.ab (Route.bc (Route.split 68 75 3 3 100 100 0 0 0 0 200 (Route.bc (Route.ab part962)) (Route.bc (Route.ab part962)))))
private theorem part964 : Route 12 68 75 400 0 0 0 :=
  (Route.ab (Route.bc (Route.split 68 75 6 6 200 200 0 0 0 0 0 (Route.bc (Route.ab part963)) (Route.bc (Route.ab part963)))))
theorem route_12_68_75 : Route 12 68 75 400 0 0 0 := part964
private theorem part965 : Route 3 9 34 6 18 44 6 :=
  (Route.split 3 9 17 17 3 3 9 9 22 22 6 part913 part913)
private theorem part966 : Route 6 9 34 12 12 88 12 :=
  (Route.ab (Route.bc (Route.split 9 34 3 3 6 6 44 44 6 6 12 (Route.bc (Route.ab part965)) (Route.bc (Route.ab part965)))))
private theorem part967 : Route 6 18 34 24 24 76 24 :=
  (Route.bc (Route.split 6 34 9 9 12 12 12 12 12 12 76 (Route.bc part966) (Route.bc part966)))
private theorem part968 : Route 6 17 18 12 12 36 38 :=
  (Route.ab (Route.bc (Route.split 17 18 3 3 6 6 18 18 19 19 12 (Route.bc (Route.ab part957)) (Route.bc (Route.ab part957)))))
private theorem part969 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part541 part147)
private theorem part970 : Route 3 4 9 0 4 15 4 :=
  (Route.bc (Route.split 3 9 2 2 0 0 2 2 2 2 15 (Route.bc (Route.ab part969)) (Route.bc (Route.ab part969))))
private theorem part971 : Route 3 4 9 1 3 10 5 :=
  (Route.split 3 4 4 5 1 0 1 2 4 6 5 part116 part114)
private theorem part972 : Route 4 6 9 1 25 3 9 :=
  (Route.bc (Route.split 4 9 3 3 0 1 15 10 4 5 3 (Route.bc (Route.ab part970)) (Route.bc (Route.ab part971))))
private theorem part973 : Route 6 9 9 3 4 21 23 :=
  (Route.split 6 9 4 5 1 2 3 1 9 12 23 (Route.bc (Route.ab part972)) (Route.bc (Route.ab part834)))
private theorem part974 : Route 6 9 18 6 8 42 20 :=
  (Route.split 6 9 9 9 3 3 4 4 21 21 20 part973 part973)
private theorem part975 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part570 part9)
private theorem part976 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 0 1 0 1 4 3 1 part570 part30)
private theorem part977 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 1 1 2 1 7 (Route.bc part975) (Route.bc part976)))
private theorem part978 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part975) (Route.bc part975)))
private theorem part979 : Route 2 4 18 1 4 15 3 :=
  (Route.split 2 4 9 9 1 0 2 2 7 8 3 part977 part978)
private theorem part980 : Route 4 4 18 2 3 30 6 :=
  (Route.ab (Route.bc (Route.split 4 18 2 2 1 1 15 15 3 3 3 (Route.bc (Route.ab part979)) (Route.bc (Route.ab part979)))))
private theorem part981 : Route 4 6 18 3 45 2 9 :=
  (Route.bc (Route.split 4 18 2 4 1 2 15 30 3 6 2 (Route.bc (Route.ab part979)) (Route.bc (Route.ab part980))))
private theorem part982 : Route 4 5 6 0 15 12 0 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 0 6 6 0 0 15 (Route.bc (Route.ab part734)) (Route.bc (Route.ab part734)))))
private theorem part983 : Route 5 6 8 1 21 1 14 :=
  (Route.split 5 6 4 4 1 0 9 12 1 0 14 (Route.bc (Route.ab part660)) (Route.bc (Route.ab part982)))
private theorem part984 : Route 5 6 18 3 45 3 12 :=
  (Route.split 5 6 8 10 1 2 21 24 1 2 12 part983 part902)
private theorem part985 : Route 6 9 18 6 5 42 21 :=
  (Route.bc (Route.split 6 18 4 5 3 3 2 3 9 12 42 (Route.bc (Route.ab part981)) (Route.bc (Route.ab part984))))
private theorem part986 : Route 6 18 18 12 13 36 41 :=
  (Route.bc (Route.split 6 18 9 9 6 6 8 5 20 21 36 (Route.bc part974) (Route.bc part985)))
private theorem part987 : Route 6 18 35 24 25 79 24 :=
  (Route.split 6 18 17 18 12 12 12 13 38 41 24 (Route.bc part968) (Route.bc part986))
private theorem part988 : Route 6 18 69 48 49 155 0 :=
  (Route.split 6 18 34 35 24 24 24 25 76 79 0 part967 part987)
private theorem part989 : Route 6 36 69 96 98 107 0 :=
  (Route.bc (Route.split 6 69 18 18 48 48 49 49 0 0 107 (Route.bc part988) (Route.bc part988)))
private theorem part990 : Route 3 8 11 0 4 15 12 :=
  (Route.bc (Route.split 3 11 4 4 0 0 2 2 6 6 15 (Route.bc part821) (Route.bc part821)))
private theorem part991 : Route 3 9 11 4 5 11 9 :=
  (Route.split 3 9 4 7 2 2 0 5 4 7 9 (Route.bc part911) (Route.bc part145))
private theorem part992 : Route 3 11 17 4 9 21 11 :=
  (Route.split 3 11 8 9 0 4 4 5 12 9 11 (Route.bc part990) (Route.bc part991))
private theorem part993 : Route 3 11 34 7 22 42 8 :=
  (Route.split 3 11 17 17 4 3 9 13 21 21 8 part992 part879)
private theorem part994 : Route 3 5 11 2 4 13 5 :=
  (Route.split 3 5 5 6 1 1 3 1 5 8 5 part133 part311)
private theorem part995 : Route 3 9 11 2 6 13 11 :=
  (Route.bc (Route.split 3 11 4 5 0 2 2 4 6 5 13 (Route.bc part821) (Route.bc part994)))
private theorem part996 : Route 3 11 17 4 13 20 11 :=
  (Route.split 3 11 8 9 2 2 7 6 9 11 11 (Route.bc part867) (Route.bc part995))
private theorem part997 : Route 3 11 34 8 22 41 7 :=
  (Route.split 3 11 17 17 4 4 13 9 20 21 7 part996 part992)
private theorem part998 : Route 3 22 34 15 44 34 15 :=
  (Route.bc (Route.split 3 34 11 11 7 8 22 22 8 7 34 (Route.bc part993) (Route.bc part997)))
private theorem part999 : Route 3 17 22 8 18 22 17 :=
  (Route.split 3 17 11 11 4 4 9 9 11 11 17 (Route.bc part992) (Route.bc part992))
private theorem part1000 : Route 3 10 11 3 4 12 12 :=
  (Route.bc (Route.split 3 11 4 6 0 3 2 2 6 6 12 (Route.bc part821) (Route.bc part877)))
private theorem part1001 : Route 3 11 18 5 11 21 10 :=
  (Route.split 3 11 8 10 2 3 7 4 9 12 10 (Route.bc part867) (Route.bc part1000))
private theorem part1002 : Route 3 10 11 2 8 13 12 :=
  (Route.split 3 10 4 7 1 1 1 7 5 8 12 (Route.bc part804) (Route.bc part803))
private theorem part1003 : Route 3 11 18 2 12 24 13 :=
  (Route.split 3 11 8 10 0 2 4 8 12 12 13 (Route.bc part990) (Route.bc part1002))
private theorem part1004 : Route 3 18 22 7 23 23 19 :=
  (Route.split 3 18 11 11 5 2 11 12 10 13 19 (Route.bc part1001) (Route.bc part1003))
private theorem part1005 : Route 3 22 35 15 41 36 15 :=
  (Route.split 3 22 17 18 8 7 18 23 17 19 15 (Route.bc part999) (Route.bc part1004))
private theorem part1006 : Route 3 22 69 30 85 70 0 :=
  (Route.split 3 22 34 35 15 15 44 41 34 36 0 part998 part1005)
private theorem part1007 : Route 3 4 11 3 1 12 3 :=
  (Route.split 3 4 5 6 2 1 0 1 5 7 3 part875 part117)
private theorem part1008 : Route 3 8 11 3 3 12 9 :=
  (Route.bc (Route.split 3 11 4 4 0 3 2 1 6 3 12 (Route.bc part821) (Route.bc part1007)))
private theorem part1009 : Route 3 11 16 3 7 21 12 :=
  (Route.split 3 11 8 8 0 3 4 3 12 9 12 (Route.bc part990) (Route.bc part1008))
private theorem part1010 : Route 3 11 16 4 12 20 10 :=
  (Route.split 3 11 8 8 2 2 6 6 10 10 10 (Route.bc part680) (Route.bc part680))
private theorem part1011 : Route 3 16 22 7 19 22 17 :=
  (Route.split 3 16 11 11 3 4 7 12 12 10 17 (Route.bc part1009) (Route.bc part1010))
private theorem part1012 : Route 3 4 11 1 4 15 4 :=
  (Route.split 3 4 5 6 1 0 2 2 6 9 4 part149 part127)
private theorem part1013 : Route 3 4 17 1 6 24 4 :=
  (Route.split 3 4 6 11 0 1 2 4 9 15 4 part127 part1012)
private theorem part1014 : Route 3 10 17 3 12 22 10 :=
  (Route.bc (Route.split 3 17 4 6 1 2 6 6 4 6 22 (Route.bc part1013) (Route.bc part914)))
private theorem part1015 : Route 3 17 22 7 24 22 18 :=
  (Route.split 3 17 10 12 3 4 12 12 10 12 18 (Route.bc part1014) (Route.bc part915))
private theorem part1016 : Route 3 22 33 14 43 35 15 :=
  (Route.split 3 22 16 17 7 7 19 24 17 18 15 (Route.bc part1011) (Route.bc part1015))
private theorem part1017 : Route 3 6 10 1 3 14 7 :=
  (Route.split 3 6 4 6 1 0 1 2 5 9 7 (Route.bc part117) (Route.bc part128))
private theorem part1018 : Route 3 10 10 2 6 11 13 :=
  (Route.split 3 10 4 6 1 1 3 3 4 7 13 (Route.bc part852) (Route.bc part1017))
private theorem part1019 : Route 3 10 12 2 6 14 13 :=
  (Route.split 3 10 6 6 1 1 3 3 7 7 13 (Route.bc part1017) (Route.bc part1017))
private theorem part1020 : Route 3 10 22 4 12 25 11 :=
  (Route.split 3 10 10 12 2 2 6 6 11 14 11 part1018 part1019)
private theorem part1021 : Route 3 20 22 8 24 21 22 :=
  (Route.bc (Route.split 3 22 10 10 4 4 12 12 11 11 21 (Route.bc part1020) (Route.bc part1020)))
private theorem part1022 : Route 3 22 36 15 43 39 14 :=
  (Route.split 3 22 16 20 7 8 19 24 17 22 14 (Route.bc part1011) (Route.bc part1021))
private theorem part1023 : Route 3 22 69 29 86 74 0 :=
  (Route.split 3 22 33 36 14 15 43 43 35 39 0 part1016 part1022)
private theorem part1024 : Route 6 22 69 59 56 144 0 :=
  (Route.ab (Route.bc (Route.split 22 69 3 3 30 29 70 74 0 0 56 (Route.bc (Route.ab part1006)) (Route.bc (Route.ab part1023)))))
private theorem part1025 : Route 6 40 69 107 105 96 0 :=
  (Route.bc (Route.split 6 69 18 22 48 59 49 56 0 0 96 (Route.bc part988) (Route.bc part1024)))
private theorem part1026 : Route 6 69 76 203 203 0 0 :=
  (Route.split 6 69 36 40 96 107 98 105 0 0 0 (Route.bc part989) (Route.bc part1025))
private theorem part1027 : Route 12 69 76 406 0 0 0 :=
  (Route.ab (Route.bc (Route.split 69 76 6 6 203 203 0 0 0 0 0 (Route.bc (Route.ab part1026)) (Route.bc (Route.ab part1026)))))
theorem route_12_69_76 : Route 12 69 76 406 0 0 0 := part1027
private theorem part1028 : Route 6 8 9 2 3 24 20 :=
  (Route.split 6 8 4 5 1 1 2 1 10 14 20 (Route.bc (Route.ab part846)) (Route.bc (Route.ab part983)))
private theorem part1029 : Route 6 8 17 5 5 44 17 :=
  (Route.split 6 8 8 9 3 2 2 3 20 24 17 (Route.bc part578) part1028)
private theorem part1030 : Route 6 16 17 10 10 39 34 :=
  (Route.bc (Route.split 6 17 8 8 5 5 5 5 17 17 39 (Route.bc part1029) (Route.bc part1029)))
private theorem part1031 : Route 3 16 17 5 18 20 16 :=
  (Route.bc (Route.split 3 17 6 10 2 3 6 12 6 10 20 (Route.bc part914) (Route.bc part1014)))
private theorem part1032 : Route 6 16 17 11 12 37 33 :=
  (Route.ab (Route.bc (Route.split 16 17 3 3 5 6 20 17 16 17 12 (Route.bc (Route.ab part1031)) (Route.bc (Route.ab part924)))))
private theorem part1033 : Route 6 16 34 21 22 76 23 :=
  (Route.split 6 16 17 17 10 11 10 12 39 37 23 part1030 part1032)
private theorem part1034 : Route 3 14 16 4 14 19 15 :=
  (Route.bc (Route.split 3 16 6 8 1 3 7 7 7 8 19 (Route.bc part713) (Route.bc part923)))
private theorem part1035 : Route 3 10 14 3 7 17 11 :=
  (Route.split 3 10 6 8 1 2 5 2 7 10 11 (Route.bc part137) (Route.bc part805))
private theorem part1036 : Route 3 14 16 5 13 17 15 :=
  (Route.split 3 14 6 10 2 3 6 7 6 11 15 (Route.bc part412) (Route.bc part1035))
private theorem part1037 : Route 6 14 16 9 9 36 30 :=
  (Route.ab (Route.bc (Route.split 14 16 3 3 4 5 19 17 15 15 9 (Route.bc (Route.ab part1034)) (Route.bc (Route.ab part1036)))))
private theorem part1038 : Route 6 16 34 22 21 73 23 :=
  (Route.split 6 16 14 20 9 13 9 12 30 43 23 (Route.bc part1037) part851)
private theorem part1039 : Route 12 16 34 43 0 149 46 :=
  (Route.ab (Route.bc (Route.split 16 34 6 6 21 22 76 73 23 23 0 (Route.bc (Route.ab part1033)) (Route.bc (Route.ab part1038)))))
private theorem part1040 : Route 3 4 8 0 0 12 6 :=
  (Route.bc (Route.split 3 8 2 2 0 0 0 0 3 3 12 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part489))))
private theorem part1041 : Route 3 4 16 1 1 22 5 :=
  (Route.split 3 4 8 8 0 1 0 1 12 10 5 part1040 part462)
private theorem part1042 : Route 3 10 16 2 8 21 12 :=
  (Route.bc (Route.split 3 16 4 6 1 1 1 7 5 7 21 (Route.bc part1041) (Route.bc part713)))
private theorem part1043 : Route 3 16 19 5 18 21 18 :=
  (Route.split 3 16 9 10 3 2 10 8 9 12 18 (Route.bc part908) (Route.bc part1042))
private theorem part1044 : Route 3 16 36 11 35 38 12 :=
  (Route.split 3 16 17 19 6 5 17 18 17 21 12 part924 part1043)
private theorem part1045 : Route 6 16 36 22 24 76 24 :=
  (Route.ab (Route.bc (Route.split 16 36 3 3 11 11 38 38 12 12 24 (Route.bc (Route.ab part1044)) (Route.bc (Route.ab part1044)))))
private theorem part1046 : Route 4 6 10 2 27 1 9 :=
  (Route.split 4 6 4 6 1 1 11 16 0 1 9 (Route.bc (Route.ab part589)) part568)
private theorem part1047 : Route 6 8 10 4 2 25 18 :=
  (Route.bc (Route.split 6 10 4 4 2 2 1 1 9 9 25 (Route.bc (Route.ab part1046)) (Route.bc (Route.ab part1046))))
private theorem part1048 : Route 6 8 18 7 4 45 15 :=
  (Route.split 6 8 8 10 3 4 2 2 20 25 15 (Route.bc part578) part1047)
private theorem part1049 : Route 3 8 10 2 6 13 8 :=
  (Route.bc (Route.split 3 10 4 4 1 1 3 3 4 4 13 (Route.bc part852) (Route.bc part852)))
private theorem part1050 : Route 3 8 18 3 11 24 7 :=
  (Route.split 3 8 8 10 1 2 5 6 11 13 7 (Route.bc part493) part1049)
private theorem part1051 : Route 3 8 10 3 5 11 8 :=
  (Route.split 3 8 4 6 1 2 1 4 5 6 8 (Route.bc part462) (Route.bc part411))
private theorem part1052 : Route 3 8 18 4 10 21 7 :=
  (Route.split 3 8 8 10 1 3 5 5 10 11 7 part597 part1051)
private theorem part1053 : Route 6 8 18 7 7 45 14 :=
  (Route.ab (Route.bc (Route.split 8 18 3 3 3 4 24 21 7 7 7 (Route.bc (Route.ab part1050)) (Route.bc (Route.ab part1052)))))
private theorem part1054 : Route 6 16 18 14 11 38 29 :=
  (Route.bc (Route.split 6 18 8 8 7 7 4 7 15 14 38 (Route.bc part1048) (Route.bc part1053)))
private theorem part1055 : Route 5 6 10 2 28 2 11 :=
  (Route.split 5 6 5 5 1 1 14 14 1 1 11 (Route.bc (Route.ab part296)) (Route.bc (Route.ab part296)))
private theorem part1056 : Route 6 8 10 3 3 27 18 :=
  (Route.bc (Route.split 6 10 3 5 1 2 1 2 7 11 27 (Route.bc (Route.ab part650)) (Route.bc (Route.ab part1055))))
private theorem part1057 : Route 6 8 18 5 7 48 16 :=
  (Route.split 6 8 8 10 2 3 4 3 21 27 16 (Route.bc part598) part1056)
private theorem part1058 : Route 4 6 8 2 20 0 10 :=
  (Route.bc (Route.split 4 8 3 3 1 1 10 10 5 5 0 (Route.bc (Route.ab part462)) (Route.bc (Route.ab part462))))
private theorem part1059 : Route 6 8 9 3 1 24 19 :=
  (Route.split 6 8 4 5 2 1 0 1 10 14 19 (Route.bc (Route.ab part1058)) (Route.bc (Route.ab part983)))
private theorem part1060 : Route 6 8 18 5 4 48 17 :=
  (Route.split 6 8 9 9 3 2 1 3 24 24 17 part1059 part1028)
private theorem part1061 : Route 6 16 18 10 11 43 33 :=
  (Route.bc (Route.split 6 18 8 8 5 5 7 4 16 17 43 (Route.bc part1057) (Route.bc part1060)))
private theorem part1062 : Route 6 16 36 24 22 81 19 :=
  (Route.split 6 16 18 18 14 10 11 11 38 43 19 part1054 part1061)
private theorem part1063 : Route 12 16 36 46 0 157 43 :=
  (Route.ab (Route.bc (Route.split 16 36 6 6 22 24 76 81 24 19 0 (Route.bc (Route.ab part1045)) (Route.bc (Route.ab part1062)))))
private theorem part1064 : Route 12 16 70 89 0 306 0 :=
  (Route.split 12 16 34 36 43 46 0 0 149 157 0 part1039 part1063)
private theorem part1065 : Route 12 32 70 178 0 217 0 :=
  (Route.bc (Route.split 12 70 16 16 89 89 0 0 0 0 217 (Route.bc part1064) (Route.bc part1064)))
private theorem part1066 : Route 6 8 9 4 3 21 18 :=
  (Route.split 6 8 4 5 2 2 0 3 10 11 18 (Route.bc (Route.ab part1058)) (Route.bc (Route.ab part762)))
private theorem part1067 : Route 6 8 19 7 7 46 15 :=
  (Route.split 6 8 9 10 4 3 3 4 21 25 15 part1066 part847)
private theorem part1068 : Route 8 12 19 14 92 0 30 :=
  (Route.bc (Route.split 8 19 6 6 7 7 46 46 15 15 0 (Route.bc (Route.ab part1067)) (Route.bc (Route.ab part1067))))
private theorem part1069 : Route 4 6 9 2 23 3 8 :=
  (Route.split 4 6 4 5 1 1 9 14 2 1 8 (Route.bc part623) (Route.bc part660))
private theorem part1070 : Route 5 6 9 1 24 1 14 :=
  (Route.split 5 6 4 5 0 1 12 12 0 1 14 (Route.bc (Route.ab part982)) (Route.bc part296))
private theorem part1071 : Route 6 9 9 3 4 22 22 :=
  (Route.split 6 9 4 5 2 1 3 1 8 14 22 (Route.bc (Route.ab part1069)) (Route.bc (Route.ab part1070)))
private theorem part1072 : Route 6 9 10 2 2 28 23 :=
  (Route.split 6 9 5 5 1 1 1 1 14 14 23 (Route.bc (Route.ab part1070)) (Route.bc (Route.ab part1070)))
private theorem part1073 : Route 6 9 19 5 6 50 20 :=
  (Route.split 6 9 9 10 3 2 4 2 22 28 20 part1071 part1072)
private theorem part1074 : Route 2 4 19 1 4 16 3 :=
  (Route.split 2 4 9 10 0 1 2 2 8 8 3 part978 part18)
private theorem part1075 : Route 4 4 19 2 3 32 6 :=
  (Route.ab (Route.bc (Route.split 4 19 2 2 1 1 16 16 3 3 3 (Route.bc (Route.ab part1074)) (Route.bc (Route.ab part1074)))))
private theorem part1076 : Route 4 6 19 3 48 2 9 :=
  (Route.bc (Route.split 4 19 2 4 1 2 16 32 3 6 2 (Route.bc (Route.ab part1074)) (Route.bc (Route.ab part1075))))
private theorem part1077 : Route 5 6 19 3 48 3 12 :=
  (Route.split 5 6 9 10 1 2 24 24 1 2 12 part1070 part902)
private theorem part1078 : Route 6 9 19 6 5 45 21 :=
  (Route.bc (Route.split 6 19 4 5 3 3 2 3 9 12 45 (Route.bc (Route.ab part1076)) (Route.bc (Route.ab part1077))))
private theorem part1079 : Route 9 12 19 11 95 0 41 :=
  (Route.bc (Route.split 9 19 6 6 5 6 50 45 20 21 0 (Route.bc (Route.ab part1073)) (Route.bc (Route.ab part1078))))
private theorem part1080 : Route 12 17 19 25 0 81 71 :=
  (Route.bc (Route.split 12 19 8 9 14 11 0 0 30 41 81 (Route.bc (Route.ab part1068)) (Route.bc (Route.ab part1079))))
private theorem part1081 : Route 12 19 34 50 0 142 56 :=
  (Route.split 12 19 17 17 25 25 0 0 71 71 56 (Route.bc part1080) (Route.bc part1080))
private theorem part1082 : Route 6 10 10 4 4 24 24 :=
  (Route.ab (Route.bc (Route.split 10 10 3 3 2 2 12 12 12 12 4 (Route.bc (Route.ab part865)) (Route.bc (Route.ab part865)))))
private theorem part1083 : Route 6 10 18 7 8 43 21 :=
  (Route.split 6 10 8 10 3 4 4 4 19 24 21 (Route.bc part847) part1082)
private theorem part1084 : Route 6 18 20 14 16 42 36 :=
  (Route.split 6 18 10 10 7 7 8 8 21 21 36 (Route.bc part1083) (Route.bc part1083))
private theorem part1085 : Route 6 20 34 27 28 68 29 :=
  (Route.split 6 20 16 18 13 14 12 16 32 36 29 (Route.bc part851) (Route.bc part1084))
private theorem part1086 : Route 3 4 11 1 2 14 5 :=
  (Route.split 3 4 5 6 0 1 1 1 7 7 5 part682 part117)
private theorem part1087 : Route 3 8 11 2 4 13 10 :=
  (Route.bc (Route.split 3 11 4 4 1 1 2 2 5 5 13 (Route.bc part1086) (Route.bc part1086)))
private theorem part1088 : Route 3 11 17 4 10 21 11 :=
  (Route.split 3 11 8 9 2 2 4 6 10 11 11 (Route.bc part1087) (Route.bc part995))
private theorem part1089 : Route 3 17 20 7 19 20 18 :=
  (Route.split 3 17 9 11 3 4 9 10 9 11 18 (Route.bc part913) (Route.bc part1088))
private theorem part1090 : Route 3 6 10 0 2 14 9 :=
  (Route.split 3 6 4 6 0 0 0 2 6 8 9 (Route.bc part448) part128)
private theorem part1091 : Route 3 10 10 1 3 13 14 :=
  (Route.bc (Route.split 3 10 4 6 1 0 1 2 5 9 13 (Route.bc part804) (Route.bc part1090)))
private theorem part1092 : Route 3 10 17 2 10 22 12 :=
  (Route.split 3 10 7 10 1 1 7 3 8 14 12 (Route.bc part803) (Route.bc part1091))
private theorem part1093 : Route 3 17 20 7 19 21 17 :=
  (Route.split 3 17 10 10 5 2 9 10 9 12 17 (Route.bc part871) (Route.bc part1092))
private theorem part1094 : Route 6 17 20 14 12 41 35 :=
  (Route.ab (Route.bc (Route.split 17 20 3 3 7 7 20 21 18 17 12 (Route.bc (Route.ab part1089)) (Route.bc (Route.ab part1093)))))
private theorem part1095 : Route 4 6 7 1 19 0 11 :=
  (Route.split 4 6 3 4 0 1 9 10 0 0 11 (Route.bc (Route.ab part721)) (Route.bc part589))
private theorem part1096 : Route 6 7 10 3 2 25 17 :=
  (Route.split 6 7 4 6 1 2 0 2 11 14 17 (Route.bc (Route.ab part1095)) (Route.bc part429))
private theorem part1097 : Route 6 10 17 7 6 41 21 :=
  (Route.split 6 10 7 10 3 4 2 4 17 24 21 (Route.bc part1096) part1082)
private theorem part1098 : Route 3 5 10 1 5 12 6 :=
  (Route.split 3 5 4 6 0 1 1 4 6 6 6 (Route.bc part682) part150)
private theorem part1099 : Route 3 9 10 3 7 10 10 :=
  (Route.bc (Route.split 3 10 4 5 2 1 2 5 4 6 10 (Route.bc part797) (Route.bc part1098)))
private theorem part1100 : Route 3 10 17 4 12 21 9 :=
  (Route.split 3 10 8 9 1 3 5 7 11 10 9 (Route.bc part799) (Route.bc part1099))
private theorem part1101 : Route 3 10 17 3 13 20 11 :=
  (Route.split 3 10 6 11 1 2 5 8 7 13 11 (Route.bc part137) part1002)
private theorem part1102 : Route 6 10 17 7 9 41 20 :=
  (Route.ab (Route.bc (Route.split 10 17 3 3 4 3 21 20 9 11 9 (Route.bc (Route.ab part1100)) (Route.bc (Route.ab part1101)))))
private theorem part1103 : Route 6 17 20 14 15 41 34 :=
  (Route.split 6 17 10 10 7 7 6 9 21 20 34 (Route.bc part1097) (Route.bc part1102))
private theorem part1104 : Route 6 20 34 28 27 69 27 :=
  (Route.split 6 20 17 17 14 14 12 15 35 34 27 (Route.bc part1094) (Route.bc part1103))
private theorem part1105 : Route 12 20 34 55 0 137 56 :=
  (Route.ab (Route.bc (Route.split 20 34 6 6 27 28 68 69 29 27 0 (Route.bc (Route.ab part1085)) (Route.bc (Route.ab part1104)))))
private theorem part1106 : Route 12 34 39 105 0 112 87 :=
  (Route.split 12 34 19 20 50 55 0 0 56 56 87 (Route.bc part1081) (Route.bc part1105))
private theorem part1107 : Route 3 17 19 6 16 21 18 :=
  (Route.split 3 17 8 11 3 3 3 13 9 12 18 (Route.bc part928) (Route.bc part879))
private theorem part1108 : Route 3 9 19 3 13 24 9 :=
  (Route.split 3 9 8 11 0 3 7 6 11 13 9 (Route.bc part636) part444)
private theorem part1109 : Route 3 10 19 4 10 23 10 :=
  (Route.split 3 10 8 11 2 2 2 8 10 13 10 (Route.bc part805) part1002)
private theorem part1110 : Route 3 19 19 7 23 19 20 :=
  (Route.split 3 19 9 10 3 4 13 10 9 10 20 (Route.bc part1108) (Route.bc part1109))
private theorem part1111 : Route 3 19 36 13 39 37 14 :=
  (Route.split 3 19 17 19 6 7 16 23 18 19 14 (Route.bc part1107) part1110)
private theorem part1112 : Route 3 8 20 3 11 25 8 :=
  (Route.split 3 8 8 12 1 2 5 6 10 15 8 part597 part450)
private theorem part1113 : Route 3 10 20 4 12 24 10 :=
  (Route.split 3 10 10 10 2 2 6 6 12 12 10 part865 part865)
private theorem part1114 : Route 3 18 20 7 23 21 18 :=
  (Route.bc (Route.split 3 20 8 10 3 4 11 12 8 10 21 (Route.bc part1112) (Route.bc part1113)))
private theorem part1115 : Route 3 20 36 14 46 36 14 :=
  (Route.split 3 20 18 18 7 7 23 23 18 18 14 (Route.bc part1114) (Route.bc part1114))
private theorem part1116 : Route 3 36 39 27 85 28 23 :=
  (Route.split 3 36 19 20 13 14 39 46 14 14 23 (Route.bc part1111) (Route.bc part1115))
private theorem part1117 : Route 3 5 6 0 3 8 7 :=
  (Route.split 3 5 2 4 0 0 2 1 2 6 7 (Route.bc (Route.ab part147)) (Route.bc part682))
private theorem part1118 : Route 3 6 9 1 6 11 7 :=
  (Route.split 3 6 4 5 1 0 3 3 4 7 7 (Route.bc part136) (Route.bc part1117))
private theorem part1119 : Route 3 9 10 1 8 13 11 :=
  (Route.split 3 9 4 6 0 1 2 6 6 7 11 (Route.bc part556) (Route.bc part1118))
private theorem part1120 : Route 3 10 17 3 10 21 11 :=
  (Route.split 3 10 8 9 2 1 2 8 10 11 11 (Route.bc part805) (Route.bc part1119))
private theorem part1121 : Route 3 17 19 6 22 20 18 :=
  (Route.split 3 17 9 10 3 3 12 10 9 11 18 (Route.bc part933) (Route.bc part1120))
private theorem part1122 : Route 3 17 39 13 41 41 11 :=
  (Route.split 3 17 19 20 6 7 22 19 20 21 11 part1121 part1093)
private theorem part1123 : Route 3 19 20 8 20 20 19 :=
  (Route.split 3 19 10 10 4 4 10 10 10 10 19 (Route.bc part1109) (Route.bc part1109))
private theorem part1124 : Route 3 19 39 15 43 39 12 :=
  (Route.split 3 19 19 20 7 8 23 20 19 20 12 part1110 part1123)
private theorem part1125 : Route 3 36 39 28 84 26 23 :=
  (Route.bc (Route.split 3 39 17 19 13 15 41 43 11 12 26 (Route.bc part1122) (Route.bc part1124)))
private theorem part1126 : Route 6 36 39 55 57 54 46 :=
  (Route.ab (Route.bc (Route.split 36 39 3 3 27 28 28 26 23 23 57 (Route.bc (Route.ab part1116)) (Route.bc (Route.ab part1125)))))
private theorem part1127 : Route 3 9 18 3 11 23 9 :=
  (Route.split 3 9 8 10 0 3 4 7 12 11 9 (Route.bc part907) part870)
private theorem part1128 : Route 3 10 18 4 8 22 10 :=
  (Route.split 3 10 8 10 2 2 2 6 10 12 10 (Route.bc part805) part865)
private theorem part1129 : Route 3 18 19 7 19 19 19 :=
  (Route.split 3 18 9 10 3 4 11 8 9 10 19 (Route.bc part1127) (Route.bc part1128))
private theorem part1130 : Route 3 18 20 8 22 19 18 :=
  (Route.split 3 18 9 11 3 5 11 11 9 10 18 (Route.bc part1127) (Route.bc part1001))
private theorem part1131 : Route 3 18 39 15 41 38 11 :=
  (Route.split 3 18 19 20 7 8 19 22 19 19 11 part1129 part1130)
private theorem part1132 : Route 3 36 39 30 82 23 22 :=
  (Route.bc (Route.split 3 39 18 18 15 15 41 41 11 11 23 (Route.bc part1131) (Route.bc part1131)))
private theorem part1133 : Route 6 36 39 57 55 51 45 :=
  (Route.ab (Route.bc (Route.split 36 39 3 3 27 30 28 23 23 22 55 (Route.bc (Route.ab part1116)) (Route.bc (Route.ab part1132)))))
private theorem part1134 : Route 12 36 39 112 0 105 91 :=
  (Route.ab (Route.bc (Route.split 36 39 6 6 55 57 54 51 46 45 0 (Route.bc (Route.ab part1126)) (Route.bc (Route.ab part1133)))))
private theorem part1135 : Route 12 39 70 217 0 178 0 :=
  (Route.split 12 39 34 36 105 112 0 0 87 91 0 (Route.bc part1106) (Route.bc part1134))
private theorem part1136 : Route 12 70 71 395 0 0 0 :=
  (Route.split 12 70 32 39 178 217 0 0 0 0 0 (Route.bc part1065) (Route.bc part1135))
theorem route_12_70_71 : Route 12 70 71 395 0 0 0 := part1136
private theorem part1137 : Route 3 6 13 0 3 18 9 :=
  (Route.bc (Route.split 3 13 2 4 0 0 1 2 3 6 18 (Route.bc (Route.ab part694)) (Route.bc part695)))
private theorem part1138 : Route 3 6 13 3 2 15 6 :=
  (Route.bc (Route.split 3 13 2 4 0 3 1 1 3 3 15 (Route.bc (Route.ab part694)) (Route.bc part693)))
private theorem part1139 : Route 3 12 13 3 5 15 15 :=
  (Route.bc (Route.split 3 13 6 6 0 3 3 2 9 6 15 (Route.bc part1137) (Route.bc part1138)))
private theorem part1140 : Route 3 12 13 1 10 17 16 :=
  (Route.bc (Route.split 3 13 6 6 1 0 7 3 7 9 17 (Route.bc part457) (Route.bc part1137)))
private theorem part1141 : Route 3 13 24 4 15 31 14 :=
  (Route.split 3 13 12 12 3 1 5 10 15 16 14 (Route.bc part1139) (Route.bc part1140))
private theorem part1142 : Route 3 4 14 1 1 19 5 :=
  (Route.split 3 4 6 8 0 1 0 1 9 10 5 part448 part462)
private theorem part1143 : Route 3 8 14 2 2 18 10 :=
  (Route.bc (Route.split 3 14 4 4 1 1 1 1 5 5 18 (Route.bc part1142) (Route.bc part1142)))
private theorem part1144 : Route 3 12 14 3 3 17 15 :=
  (Route.bc (Route.split 3 14 4 8 1 2 1 2 5 10 17 (Route.bc part1142) (Route.bc part1143)))
private theorem part1145 : Route 3 6 6 0 0 9 9 :=
  (Route.split 3 6 2 4 0 0 0 0 3 6 9 (Route.bc (Route.ab part123)) (Route.bc part448))
private theorem part1146 : Route 3 6 14 0 2 20 9 :=
  (Route.split 3 6 6 8 0 0 0 2 9 11 9 part1145 part700)
private theorem part1147 : Route 3 12 14 2 8 18 15 :=
  (Route.bc (Route.split 3 14 6 6 0 2 2 6 9 6 18 (Route.bc part1146) (Route.bc part412)))
private theorem part1148 : Route 3 14 24 5 11 30 15 :=
  (Route.split 3 14 12 12 3 2 3 8 15 15 15 (Route.bc part1144) (Route.bc part1147))
private theorem part1149 : Route 3 24 27 9 26 29 26 :=
  (Route.split 3 24 13 14 4 5 15 11 14 15 26 (Route.bc part1141) (Route.bc part1148))
private theorem part1150 : Route 3 7 14 1 9 19 8 :=
  (Route.split 3 7 6 8 0 1 3 6 9 10 8 (Route.bc part339) part612)
private theorem part1151 : Route 3 14 15 3 11 18 17 :=
  (Route.split 3 14 7 8 1 2 9 2 8 10 17 (Route.bc part1150) (Route.bc part1143))
private theorem part1152 : Route 3 14 27 5 19 33 15 :=
  (Route.split 3 14 12 15 2 3 8 11 15 18 15 (Route.bc part1147) part1151)
private theorem part1153 : Route 3 6 12 0 2 17 9 :=
  (Route.split 3 6 6 6 0 0 0 2 9 8 9 part1145 part128)
private theorem part1154 : Route 3 12 14 2 4 19 15 :=
  (Route.split 3 12 6 8 0 2 2 2 9 10 15 (Route.bc part1153) (Route.bc part691))
private theorem part1155 : Route 2 3 15 0 21 1 3 :=
  (Route.split 2 3 7 8 0 0 9 12 1 0 3 part141 part489)
private theorem part1156 : Route 3 4 15 0 2 21 6 :=
  (Route.bc (Route.split 3 15 2 2 0 0 1 1 3 3 21 (Route.bc (Route.ab part1155)) (Route.bc (Route.ab part1155))))
private theorem part1157 : Route 3 6 15 0 3 21 9 :=
  (Route.bc (Route.split 3 15 2 4 0 0 1 2 3 6 21 (Route.bc (Route.ab part1155)) (Route.bc part1156)))
private theorem part1158 : Route 3 4 15 3 1 18 3 :=
  (Route.split 3 4 7 8 2 1 0 1 8 10 3 part470 part462)
private theorem part1159 : Route 3 8 15 3 3 18 9 :=
  (Route.bc (Route.split 3 15 4 4 0 3 2 1 6 3 18 (Route.bc part1156) (Route.bc part1158)))
private theorem part1160 : Route 3 14 15 3 6 18 18 :=
  (Route.bc (Route.split 3 15 6 8 0 3 3 3 9 9 18 (Route.bc part1157) (Route.bc part1159)))
private theorem part1161 : Route 3 14 27 5 10 33 16 :=
  (Route.split 3 14 12 15 2 3 4 6 15 18 16 (Route.bc part1154) part1160)
private theorem part1162 : Route 3 27 28 10 29 31 28 :=
  (Route.split 3 27 14 14 5 5 19 10 15 16 28 (Route.bc part1152) (Route.bc part1161))
private theorem part1163 : Route 3 27 52 19 55 57 19 :=
  (Route.split 3 27 24 28 9 10 26 29 26 31 19 (Route.bc part1149) part1162)
private theorem part1164 : Route 3 13 14 3 6 18 15 :=
  (Route.split 3 13 6 8 0 3 3 3 9 9 15 (Route.bc part1137) (Route.bc part696))
private theorem part1165 : Route 3 13 26 4 16 34 14 :=
  (Route.split 3 13 12 14 1 3 10 6 16 18 14 (Route.bc part1140) part1164)
private theorem part1166 : Route 3 15 26 6 16 32 15 :=
  (Route.split 3 15 12 14 3 3 10 6 14 18 15 (Route.bc part692) (Route.bc part1160))
private theorem part1167 : Route 3 26 28 10 32 29 28 :=
  (Route.split 3 26 13 15 4 6 16 16 14 15 28 (Route.bc part1165) (Route.bc part1166))
private theorem part1168 : Route 3 28 52 20 64 56 19 :=
  (Route.split 3 28 26 26 10 10 32 32 28 28 19 (Route.bc part1167) (Route.bc part1167))
private theorem part1169 : Route 3 52 55 39 119 38 37 :=
  (Route.split 3 52 27 28 19 20 55 64 19 19 37 (Route.bc part1163) (Route.bc part1168))
private theorem part1170 : Route 3 10 12 1 3 16 14 :=
  (Route.bc (Route.split 3 12 4 6 1 0 1 2 5 9 16 (Route.bc part449) (Route.bc part1153)))
private theorem part1171 : Route 3 6 8 0 0 12 9 :=
  (Route.split 3 6 4 4 0 0 0 0 6 6 9 (Route.bc part448) (Route.bc part448))
private theorem part1172 : Route 3 6 16 0 2 23 9 :=
  (Route.split 3 6 8 8 0 0 0 2 12 11 9 part1171 part700)
private theorem part1173 : Route 3 12 16 1 9 22 16 :=
  (Route.bc (Route.split 3 16 6 6 0 1 2 7 9 7 22 (Route.bc part1172) (Route.bc part713)))
private theorem part1174 : Route 3 12 26 2 12 36 15 :=
  (Route.split 3 12 10 16 1 1 3 9 14 22 15 (Route.bc part1170) part1173)
private theorem part1175 : Route 2 3 13 1 18 0 2 :=
  (Route.split 2 3 6 7 0 1 9 9 0 0 2 part123 part469)
private theorem part1176 : Route 2 3 14 0 21 0 3 :=
  (Route.split 2 3 6 8 0 0 9 12 0 0 3 part123 part489)
private theorem part1177 : Route 2 3 27 1 39 0 2 :=
  (Route.split 2 3 13 14 1 0 18 21 0 0 2 part1175 part1176)
private theorem part1178 : Route 3 4 27 2 0 38 4 :=
  (Route.bc (Route.split 3 27 2 2 1 1 0 0 2 2 38 (Route.bc (Route.ab part1177)) (Route.bc (Route.ab part1177))))
private theorem part1179 : Route 3 6 27 3 0 37 6 :=
  (Route.bc (Route.split 3 27 2 4 1 2 0 0 2 4 37 (Route.bc (Route.ab part1177)) (Route.bc part1178)))
private theorem part1180 : Route 3 6 27 3 9 37 5 :=
  (Route.split 3 6 10 17 1 2 3 6 14 23 5 part1017 part914)
private theorem part1181 : Route 3 12 27 6 9 34 11 :=
  (Route.bc (Route.split 3 27 6 6 3 3 0 9 6 5 34 (Route.bc part1179) (Route.bc part1180)))
private theorem part1182 : Route 3 12 53 8 21 70 9 :=
  (Route.split 3 12 26 27 2 6 12 9 36 34 9 part1174 part1181)
private theorem part1183 : Route 3 12 13 0 6 18 18 :=
  (Route.bc (Route.split 3 13 6 6 0 0 3 3 9 9 18 (Route.bc part1137) (Route.bc part1137)))
private theorem part1184 : Route 2 3 15 1 21 0 2 :=
  (Route.split 2 3 7 8 1 0 9 12 0 0 2 part469 part489)
private theorem part1185 : Route 3 4 15 2 0 20 4 :=
  (Route.bc (Route.split 3 15 2 2 1 1 0 0 2 2 20 (Route.bc (Route.ab part1184)) (Route.bc (Route.ab part1184))))
private theorem part1186 : Route 3 6 15 3 0 19 6 :=
  (Route.bc (Route.split 3 15 2 4 1 2 0 0 2 4 19 (Route.bc (Route.ab part1184)) (Route.bc part1185)))
private theorem part1187 : Route 3 13 15 5 8 17 13 :=
  (Route.bc (Route.split 3 15 6 7 3 2 0 8 6 7 17 (Route.bc part1186) (Route.bc part479)))
private theorem part1188 : Route 3 13 27 5 14 35 13 :=
  (Route.split 3 13 12 15 0 5 6 8 18 17 13 (Route.bc part1183) part1187)
private theorem part1189 : Route 3 13 53 9 30 69 9 :=
  (Route.split 3 13 26 27 4 5 16 14 34 35 9 part1165 part1188)
private theorem part1190 : Route 3 25 53 17 51 61 18 :=
  (Route.bc (Route.split 3 53 12 13 8 9 21 30 9 9 61 (Route.bc part1182) (Route.bc part1189)))
private theorem part1191 : Route 3 12 17 2 11 22 15 :=
  (Route.split 3 12 7 10 1 1 8 3 8 14 15 (Route.bc part690) (Route.bc part1170))
private theorem part1192 : Route 3 6 17 0 3 24 9 :=
  (Route.bc (Route.split 3 17 2 4 0 0 1 2 3 6 24 (Route.bc (Route.ab part925)) (Route.bc part926)))
private theorem part1193 : Route 3 14 17 3 6 21 18 :=
  (Route.bc (Route.split 3 17 6 8 0 3 3 3 9 9 21 (Route.bc part1192) (Route.bc part928)))
private theorem part1194 : Route 3 17 26 5 17 33 19 :=
  (Route.split 3 17 12 14 2 3 11 6 15 18 19 (Route.bc part1191) (Route.bc part1193))
private theorem part1195 : Route 3 8 27 4 0 36 8 :=
  (Route.bc (Route.split 3 27 4 4 2 2 0 0 4 4 36 (Route.bc part1178) (Route.bc part1178)))
private theorem part1196 : Route 3 9 12 0 6 18 12 :=
  (Route.split 3 9 6 6 0 0 3 3 9 9 12 (Route.bc part557) (Route.bc part557))
private theorem part1197 : Route 3 9 15 3 8 19 9 :=
  (Route.split 3 9 6 9 0 3 3 5 9 10 9 (Route.bc part557) (Route.bc part912))
private theorem part1198 : Route 3 9 27 3 14 37 9 :=
  (Route.split 3 9 12 15 0 3 6 8 18 19 9 part1196 part1197)
private theorem part1199 : Route 3 17 27 7 14 33 17 :=
  (Route.bc (Route.split 3 27 8 9 4 3 0 14 8 9 33 (Route.bc part1195) (Route.bc part1198)))
private theorem part1200 : Route 3 17 53 12 31 66 12 :=
  (Route.split 3 17 26 27 5 7 17 14 33 33 12 part1194 part1199)
private theorem part1201 : Route 3 30 53 21 61 57 21 :=
  (Route.bc (Route.split 3 53 13 17 9 12 30 31 9 12 57 (Route.bc part1189) (Route.bc part1200)))
private theorem part1202 : Route 3 53 55 38 112 39 40 :=
  (Route.split 3 53 25 30 17 21 51 61 18 21 40 (Route.bc part1190) (Route.bc part1201))
private theorem part1203 : Route 3 55 105 77 231 77 0 :=
  (Route.split 3 55 52 53 39 38 119 112 37 40 0 (Route.bc part1169) (Route.bc part1202))
private theorem part1204 : Route 6 55 105 154 154 154 0 :=
  (Route.ab (Route.bc (Route.split 55 105 3 3 77 77 77 77 0 0 154 (Route.bc (Route.ab part1203)) (Route.bc (Route.ab part1203)))))
private theorem part1205 : Route 12 55 105 308 0 308 0 :=
  (Route.ab (Route.bc (Route.split 55 105 6 6 154 154 154 154 0 0 0 (Route.bc (Route.ab part1204)) (Route.bc (Route.ab part1204)))))
private theorem part1206 : Route 12 105 110 616 0 0 0 :=
  (Route.split 12 105 55 55 308 308 0 0 0 0 0 (Route.bc part1205) (Route.bc part1205))
theorem route_12_105_110 : Route 12 105 110 616 0 0 0 := part1206
private theorem part1207 : Route 2 3 14 1 18 1 2 :=
  (Route.split 2 3 7 7 1 0 9 9 0 1 2 part469 part141)
private theorem part1208 : Route 3 4 14 2 2 17 4 :=
  (Route.bc (Route.split 3 14 2 2 1 1 1 1 2 2 17 (Route.bc (Route.ab part1207)) (Route.bc (Route.ab part1207))))
private theorem part1209 : Route 3 6 14 3 3 16 6 :=
  (Route.bc (Route.split 3 14 2 4 1 2 1 2 2 4 16 (Route.bc (Route.ab part1207)) (Route.bc part1208)))
private theorem part1210 : Route 3 6 27 3 6 34 6 :=
  (Route.split 3 6 13 14 0 3 3 3 18 16 6 part1137 part1209)
private theorem part1211 : Route 3 12 27 6 12 31 12 :=
  (Route.bc (Route.split 3 27 6 6 3 3 6 6 6 6 31 (Route.bc part1210) (Route.bc part1210)))
private theorem part1212 : Route 3 6 13 0 5 17 9 :=
  (Route.split 3 6 6 7 0 0 2 3 8 9 9 part128 part339)
private theorem part1213 : Route 3 13 14 2 11 19 15 :=
  (Route.split 3 13 6 8 0 2 5 6 9 10 15 (Route.bc part1212) (Route.bc part709))
private theorem part1214 : Route 3 14 14 2 4 18 19 :=
  (Route.bc (Route.split 3 14 6 8 0 2 2 2 9 10 18 (Route.bc part1146) (Route.bc part1143)))
private theorem part1215 : Route 3 14 27 4 15 33 17 :=
  (Route.split 3 14 13 14 2 2 11 4 15 18 17 (Route.bc part1213) part1214)
private theorem part1216 : Route 3 26 27 10 27 27 29 :=
  (Route.bc (Route.split 3 27 12 14 6 4 12 15 12 17 27 (Route.bc part1211) (Route.bc part1215)))
private theorem part1217 : Route 3 12 27 3 14 36 14 :=
  (Route.split 3 12 13 14 1 2 10 4 17 19 14 part1140 part1154)
private theorem part1218 : Route 3 14 27 6 14 33 14 :=
  (Route.split 3 14 12 15 3 3 3 11 15 18 14 (Route.bc part1144) part1151)
private theorem part1219 : Route 3 26 27 9 28 30 28 :=
  (Route.bc (Route.split 3 27 12 14 3 6 14 14 14 14 30 (Route.bc part1217) (Route.bc part1218)))
private theorem part1220 : Route 6 26 27 19 18 57 57 :=
  (Route.ab (Route.bc (Route.split 26 27 3 3 10 9 27 30 29 28 18 (Route.bc (Route.ab part1216)) (Route.bc (Route.ab part1219)))))
private theorem part1221 : Route 6 26 28 20 22 58 56 :=
  (Route.ab (Route.bc (Route.split 26 28 3 3 10 10 29 29 28 28 22 (Route.bc (Route.ab part1167)) (Route.bc (Route.ab part1167)))))
private theorem part1222 : Route 6 26 55 39 40 115 37 :=
  (Route.split 6 26 27 28 19 20 18 22 57 58 37 part1220 part1221)
private theorem part1223 : Route 3 6 13 1 37 2 7 :=
  (Route.split 3 6 6 7 0 1 18 19 1 1 7 part649 part428)
private theorem part1224 : Route 6 6 13 2 4 36 14 :=
  (Route.bc (Route.split 6 13 3 3 1 1 2 2 7 7 36 (Route.bc (Route.ab part1223)) (Route.bc (Route.ab part1223))))
private theorem part1225 : Route 6 6 7 0 1 20 18 :=
  (Route.split 6 6 3 4 0 0 1 0 8 12 18 (Route.bc (Route.ab part649)) (Route.bc (Route.ab part667)))
private theorem part1226 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 0 1 0 1 6 6 3 (Route.bc part406) (Route.bc part320))
private theorem part1227 : Route 3 7 7 1 2 6 12 :=
  (Route.split 3 7 3 4 0 1 1 1 3 3 12 (Route.bc part528) (Route.bc part1226))
private theorem part1228 : Route 6 7 7 2 1 18 18 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 1 1 6 12 12 6 1 (Route.bc (Route.ab part1227)) (Route.bc (Route.ab (Route.bc part1227))))))
private theorem part1229 : Route 6 7 13 2 2 36 18 :=
  (Route.split 6 7 6 7 0 2 1 1 18 18 18 (Route.bc part1225) part1228)
private theorem part1230 : Route 6 13 13 4 6 32 34 :=
  (Route.split 6 13 6 7 2 2 4 2 14 18 34 (Route.bc part1224) (Route.bc part1229))
private theorem part1231 : Route 6 13 14 4 4 36 34 :=
  (Route.split 6 13 7 7 2 2 2 2 18 18 34 (Route.bc part1229) (Route.bc part1229))
private theorem part1232 : Route 6 13 27 8 10 68 30 :=
  (Route.split 6 13 13 14 4 4 6 4 32 36 30 part1230 part1231)
private theorem part1233 : Route 3 6 14 1 4 18 8 :=
  (Route.split 3 6 7 7 0 1 3 1 9 9 8 part339 part312)
private theorem part1234 : Route 3 8 14 1 5 18 11 :=
  (Route.split 3 8 6 8 0 1 0 5 9 9 11 (Route.bc part1171) part493)
private theorem part1235 : Route 3 14 14 2 9 17 19 :=
  (Route.bc (Route.split 3 14 6 8 1 1 4 5 8 11 17 (Route.bc part1233) (Route.bc part1234)))
private theorem part1236 : Route 3 14 27 5 15 32 16 :=
  (Route.split 3 14 13 14 3 2 6 9 15 17 16 (Route.bc part1164) part1235)
private theorem part1237 : Route 6 14 27 11 9 65 30 :=
  (Route.ab (Route.bc (Route.split 14 27 3 3 6 5 33 32 14 16 9 (Route.bc (Route.ab part1218)) (Route.bc (Route.ab part1236)))))
private theorem part1238 : Route 6 27 27 19 19 57 60 :=
  (Route.bc (Route.split 6 27 13 14 8 11 10 9 30 30 57 (Route.bc part1232) (Route.bc part1237)))
private theorem part1239 : Route 2 6 8 1 21 0 5 :=
  (Route.split 2 6 4 4 1 0 9 12 0 0 5 (Route.bc part621) (Route.bc part588))
private theorem part1240 : Route 6 7 8 2 1 20 19 :=
  (Route.bc (Route.split 6 8 2 5 1 1 0 1 5 14 20 (Route.bc (Route.ab part1239)) (Route.bc (Route.ab part983))))
private theorem part1241 : Route 6 8 13 4 3 34 18 :=
  (Route.split 6 8 6 7 2 2 2 1 15 19 18 (Route.bc part569) (Route.bc part1240))
private theorem part1242 : Route 6 13 15 6 5 36 32 :=
  (Route.split 6 13 7 8 2 4 2 3 18 18 32 (Route.bc part1229) (Route.bc part1241))
private theorem part1243 : Route 6 13 28 10 11 68 28 :=
  (Route.split 6 13 13 15 4 6 6 5 32 36 28 part1230 part1242)
private theorem part1244 : Route 3 6 6 0 18 0 9 :=
  (Route.split 3 6 3 3 0 0 9 9 0 0 9 (Route.bc part282) (Route.bc part282))
private theorem part1245 : Route 6 6 6 0 1 17 18 :=
  (Route.split 6 6 3 3 0 0 1 0 8 9 18 (Route.bc (Route.ab part649)) (Route.bc (Route.ab part1244)))
private theorem part1246 : Route 6 6 14 2 2 39 15 :=
  (Route.split 6 6 6 8 0 2 1 1 18 21 15 (Route.bc part1245) part723)
private theorem part1247 : Route 6 8 14 3 4 38 19 :=
  (Route.split 6 8 5 9 1 2 1 3 14 24 19 (Route.bc (Route.ab part983)) part1028)
private theorem part1248 : Route 6 14 14 5 6 34 36 :=
  (Route.split 6 14 6 8 2 3 2 4 15 19 36 (Route.bc part1246) (Route.bc part1247))
private theorem part1249 : Route 6 14 28 10 12 68 31 :=
  (Route.split 6 14 14 14 5 5 6 6 34 34 31 part1248 part1248)
private theorem part1250 : Route 6 27 28 20 23 58 59 :=
  (Route.bc (Route.split 6 28 13 14 10 10 11 12 28 31 58 (Route.bc part1243) (Route.bc part1249)))
private theorem part1251 : Route 6 27 55 39 42 115 40 :=
  (Route.split 6 27 27 28 19 20 19 23 57 58 40 part1238 part1250)
private theorem part1252 : Route 6 53 55 78 82 76 77 :=
  (Route.bc (Route.split 6 55 26 27 39 39 40 42 37 40 76 (Route.bc part1222) (Route.bc part1251)))
private theorem part1253 : Route 6 53 55 76 74 78 80 :=
  (Route.ab (Route.bc (Route.split 53 55 3 3 38 38 39 39 40 40 74 (Route.bc (Route.ab part1202)) (Route.bc (Route.ab part1202)))))
private theorem part1254 : Route 6 55 106 154 156 157 0 :=
  (Route.split 6 55 53 53 78 76 82 74 77 80 0 (Route.bc part1252) (Route.bc part1253))
private theorem part1255 : Route 3 14 26 4 12 34 16 :=
  (Route.split 3 14 12 14 2 2 8 4 15 19 16 (Route.bc part1147) (Route.bc part1214))
private theorem part1256 : Route 3 26 28 8 24 32 30 :=
  (Route.split 3 26 14 14 4 4 12 12 16 16 30 (Route.bc part1255) (Route.bc part1255))
private theorem part1257 : Route 3 12 15 0 6 21 18 :=
  (Route.bc (Route.split 3 15 6 6 0 0 3 3 9 9 21 (Route.bc part1157) (Route.bc part1157)))
private theorem part1258 : Route 3 12 28 3 11 36 15 :=
  (Route.split 3 12 13 15 3 0 5 6 15 21 15 part1139 part1257)
private theorem part1259 : Route 3 14 28 6 12 33 15 :=
  (Route.split 3 14 13 15 3 3 6 6 15 18 15 (Route.bc part1164) part1160)
private theorem part1260 : Route 3 26 28 9 23 30 30 :=
  (Route.bc (Route.split 3 28 12 14 3 6 11 12 15 15 30 (Route.bc part1258) (Route.bc part1259)))
private theorem part1261 : Route 6 26 28 17 15 62 60 :=
  (Route.ab (Route.bc (Route.split 26 28 3 3 8 9 32 30 30 30 15 (Route.bc (Route.ab part1256)) (Route.bc (Route.ab part1260)))))
private theorem part1262 : Route 3 6 14 0 4 19 9 :=
  (Route.split 3 6 6 8 0 0 2 2 8 11 9 part128 part700)
private theorem part1263 : Route 3 12 14 3 7 16 15 :=
  (Route.bc (Route.split 3 14 6 6 3 0 3 4 6 9 16 (Route.bc part1209) (Route.bc part1262)))
private theorem part1264 : Route 6 12 14 5 5 34 30 :=
  (Route.ab (Route.bc (Route.split 12 14 3 3 2 3 18 16 15 15 5 (Route.bc (Route.ab part1147)) (Route.bc (Route.ab part1263)))))
private theorem part1265 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part21 part21)
private theorem part1266 : Route 2 2 12 0 1 11 2 :=
  (Route.split 2 2 6 6 0 0 0 1 6 5 2 part1265 part22)
private theorem part1267 : Route 2 2 6 1 0 5 1 :=
  (Route.split 2 2 3 3 1 0 0 0 2 3 1 part15 part21)
private theorem part1268 : Route 2 2 12 1 1 10 1 :=
  (Route.split 2 2 6 6 1 0 0 1 5 5 1 part1267 part22)
private theorem part1269 : Route 2 4 12 1 2 10 3 :=
  (Route.bc (Route.split 2 12 2 2 0 1 1 1 2 1 10 (Route.bc part1266) (Route.bc part1268)))
private theorem part1270 : Route 2 6 12 1 3 10 5 :=
  (Route.bc (Route.split 2 12 2 4 0 1 1 2 2 3 10 (Route.bc part1266) (Route.bc part1269)))
private theorem part1271 : Route 3 4 6 0 12 0 6 :=
  (Route.split 3 4 3 3 0 0 6 6 0 0 6 (Route.bc part223) (Route.bc part223))
private theorem part1272 : Route 4 6 6 1 1 10 11 :=
  (Route.split 4 6 3 3 0 1 0 1 6 4 11 (Route.bc (Route.ab part1271)) (Route.bc (Route.ab part204)))
private theorem part1273 : Route 4 6 12 2 2 22 9 :=
  (Route.split 4 6 6 6 1 1 1 1 11 11 9 (Route.bc part1272) (Route.bc part1272))
private theorem part1274 : Route 6 6 12 3 1 32 14 :=
  (Route.ab (Route.bc (Route.split 6 12 2 4 1 2 10 22 5 9 1 (Route.bc (Route.ab part1270)) (Route.bc (Route.ab part1273)))))
private theorem part1275 : Route 3 8 12 0 4 18 11 :=
  (Route.split 3 8 6 6 0 0 2 2 9 9 11 (Route.bc part700) (Route.bc part700))
private theorem part1276 : Route 6 8 12 2 2 33 21 :=
  (Route.ab (Route.bc (Route.split 8 12 3 3 0 2 18 15 11 10 2 (Route.bc (Route.ab part1275)) (Route.bc (Route.ab part691)))))
private theorem part1277 : Route 6 12 14 5 3 35 30 :=
  (Route.split 6 12 6 8 3 2 1 2 14 21 30 (Route.bc part1274) (Route.bc part1276))
private theorem part1278 : Route 6 12 28 10 8 69 25 :=
  (Route.split 6 12 14 14 5 5 5 3 34 35 25 part1264 part1277)
private theorem part1279 : Route 6 7 14 4 2 36 16 :=
  (Route.split 6 7 7 7 2 2 1 1 18 18 16 part1228 part1228)
private theorem part1280 : Route 3 3 4 0 0 8 3 :=
  (Route.split 3 3 2 2 0 0 0 0 4 4 3 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part292)))
private theorem part1281 : Route 3 3 7 0 0 14 3 :=
  (Route.split 3 3 3 4 0 0 0 0 6 8 3 (Route.bc part281) part1280)
private theorem part1282 : Route 1 3 4 0 8 0 1 :=
  (Route.split 1 3 2 2 0 0 4 4 0 0 1 (Route.bc part45) (Route.bc part45))
private theorem part1283 : Route 1 3 7 0 14 0 1 :=
  (Route.split 1 3 3 4 0 0 6 8 0 0 1 part124 part1282)
private theorem part1284 : Route 2 3 7 0 14 0 2 :=
  (Route.ab (Route.bc (Route.split 3 7 1 1 0 0 0 0 1 1 14 (Route.bc (Route.ab part1283)) (Route.bc (Route.ab part1283)))))
private theorem part1285 : Route 3 4 7 0 0 14 4 :=
  (Route.bc (Route.split 3 7 2 2 0 0 0 0 2 2 14 (Route.bc (Route.ab part1284)) (Route.bc (Route.ab part1284))))
private theorem part1286 : Route 3 7 7 0 0 7 14 :=
  (Route.split 3 7 3 4 0 0 0 0 3 4 14 (Route.bc part1281) (Route.bc part1285))
private theorem part1287 : Route 6 7 7 0 0 21 21 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 0 0 14 7 7 14 0 (Route.bc (Route.ab (Route.bc part1286))) (Route.bc (Route.ab part1286)))))
private theorem part1288 : Route 6 7 14 2 1 38 19 :=
  (Route.split 6 7 7 7 0 2 0 1 21 17 19 part1287 part511)
private theorem part1289 : Route 6 14 14 6 3 34 35 :=
  (Route.bc (Route.split 6 14 7 7 4 2 2 1 16 19 34 (Route.bc part1279) (Route.bc part1288)))
private theorem part1290 : Route 6 14 28 11 9 68 30 :=
  (Route.split 6 14 14 14 6 5 3 6 34 34 30 part1289 part1248)
private theorem part1291 : Route 6 26 28 21 17 58 55 :=
  (Route.bc (Route.split 6 28 12 14 10 11 8 9 25 30 58 (Route.bc part1278) (Route.bc part1290)))
private theorem part1292 : Route 6 28 52 38 32 115 41 :=
  (Route.split 6 28 26 26 17 21 15 17 60 55 41 (Route.bc part1261) (Route.bc part1291))
private theorem part1293 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part1294 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 part3 part1293)
private theorem part1295 : Route 2 2 7 0 0 7 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 0 0 1 1 7 (Route.bc (Route.ab part1294)) (Route.bc (Route.ab part1294))))
private theorem part1296 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part21 part19)
private theorem part1297 : Route 2 2 14 0 1 13 2 :=
  (Route.split 2 2 7 7 0 0 0 1 7 6 2 part1295 part1296)
private theorem part1298 : Route 2 4 14 0 2 13 4 :=
  (Route.bc (Route.split 2 14 2 2 0 0 1 1 2 2 13 (Route.bc part1297) (Route.bc part1297)))
private theorem part1299 : Route 2 6 14 0 3 13 6 :=
  (Route.bc (Route.split 2 14 2 4 0 0 1 2 2 4 13 (Route.bc part1297) (Route.bc part1298)))
private theorem part1300 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 part21 part573)
private theorem part1301 : Route 2 2 14 1 1 12 1 :=
  (Route.split 2 2 7 7 0 1 1 0 6 6 1 part1296 part1300)
private theorem part1302 : Route 2 4 14 1 2 12 3 :=
  (Route.bc (Route.split 2 14 2 2 1 0 1 1 1 2 12 (Route.bc part1301) (Route.bc part1297)))
private theorem part1303 : Route 2 6 14 1 3 12 5 :=
  (Route.bc (Route.split 2 14 2 4 0 1 1 2 2 3 12 (Route.bc part1297) (Route.bc part1302)))
private theorem part1304 : Route 2 6 28 1 6 25 5 :=
  (Route.split 2 6 14 14 0 1 3 3 13 12 5 part1299 part1303)
private theorem part1305 : Route 4 6 28 2 5 50 10 :=
  (Route.ab (Route.bc (Route.split 6 28 2 2 1 1 25 25 5 5 5 (Route.bc (Route.ab part1304)) (Route.bc (Route.ab part1304)))))
private theorem part1306 : Route 6 6 28 3 4 75 15 :=
  (Route.ab (Route.bc (Route.split 6 28 2 4 1 2 25 50 5 10 4 (Route.bc (Route.ab part1304)) (Route.bc (Route.ab part1305)))))
private theorem part1307 : Route 6 7 14 4 2 34 17 :=
  (Route.split 6 7 7 7 2 2 1 1 17 17 17 part511 part511)
private theorem part1308 : Route 6 7 28 6 3 72 15 :=
  (Route.split 6 7 14 14 2 4 1 2 38 34 15 part1288 part1307)
private theorem part1309 : Route 6 13 28 9 7 69 30 :=
  (Route.bc (Route.split 6 28 6 7 3 6 4 3 15 15 69 (Route.bc part1306) (Route.bc part1308)))
private theorem part1310 : Route 6 26 28 19 18 59 58 :=
  (Route.bc (Route.split 6 28 13 13 10 9 11 7 28 30 59 (Route.bc part1243) (Route.bc part1309)))
private theorem part1311 : Route 6 28 52 39 40 114 39 :=
  (Route.split 6 28 26 26 19 20 18 22 58 56 39 (Route.bc part1310) (Route.bc part1221))
private theorem part1312 : Route 6 52 56 77 72 80 76 :=
  (Route.split 6 52 28 28 38 39 32 40 41 39 76 (Route.bc part1292) (Route.bc part1311))
private theorem part1313 : Route 6 28 54 40 46 118 38 :=
  (Route.split 6 28 27 27 20 20 23 23 59 59 38 (Route.bc part1250) (Route.bc part1250))
private theorem part1314 : Route 2 8 14 0 4 13 8 :=
  (Route.bc (Route.split 2 14 4 4 0 0 2 2 4 4 13 (Route.bc part1298) (Route.bc part1298)))
private theorem part1315 : Route 4 4 6 0 0 12 8 :=
  (Route.bc (Route.split 4 6 2 2 0 0 0 0 4 4 12 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part197))))
private theorem part1316 : Route 4 4 6 1 1 11 6 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 2 4 11 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part197))))
private theorem part1317 : Route 4 6 8 1 1 14 11 :=
  (Route.split 4 6 4 4 0 1 0 1 8 6 11 (Route.bc part1315) (Route.bc part1316))
private theorem part1318 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part570))))
private theorem part1319 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part1318)) (Route.bc (Route.ab part646)))
private theorem part1320 : Route 4 4 4 0 0 8 8 :=
  (Route.split 4 4 2 2 0 0 0 0 4 4 8 (Route.bc (Route.ab part1318)) (Route.bc (Route.ab part1318)))
private theorem part1321 : Route 4 4 8 0 1 15 8 :=
  (Route.split 4 4 4 4 0 0 1 0 7 8 8 part1319 part1320)
private theorem part1322 : Route 4 8 8 0 2 15 16 :=
  (Route.bc (Route.split 4 8 4 4 0 0 1 1 8 8 15 (Route.bc part1321) (Route.bc part1321)))
private theorem part1323 : Route 4 8 14 1 3 27 14 :=
  (Route.split 4 8 6 8 1 0 1 2 11 16 14 (Route.bc part1317) (Route.bc part1322))
private theorem part1324 : Route 6 8 14 1 3 40 22 :=
  (Route.ab (Route.bc (Route.split 8 14 2 4 0 1 13 27 8 14 3 (Route.bc (Route.ab part1314)) (Route.bc (Route.ab part1323)))))
private theorem part1325 : Route 6 14 14 3 5 37 38 :=
  (Route.split 6 14 6 8 2 1 2 3 15 22 38 (Route.bc part1246) (Route.bc part1324))
private theorem part1326 : Route 6 14 28 8 11 71 33 :=
  (Route.split 6 14 14 14 5 3 6 5 34 37 33 part1248 part1325)
private theorem part1327 : Route 6 28 28 19 20 60 63 :=
  (Route.bc (Route.split 6 28 14 14 11 8 9 11 30 33 60 (Route.bc part1290) (Route.bc part1326)))
private theorem part1328 : Route 6 28 54 40 37 118 39 :=
  (Route.split 6 28 26 28 21 19 17 20 55 63 39 (Route.bc part1291) (Route.bc part1327))
private theorem part1329 : Route 6 54 56 80 83 77 78 :=
  (Route.split 6 54 28 28 40 40 46 37 38 39 78 (Route.bc part1313) (Route.bc part1328))
private theorem part1330 : Route 6 56 106 157 155 154 0 :=
  (Route.split 6 56 52 54 77 80 72 83 76 78 0 (Route.bc part1312) (Route.bc part1329))
private theorem part1331 : Route 6 106 111 311 311 0 0 :=
  (Route.split 6 106 55 56 154 157 156 155 0 0 0 (Route.bc part1254) (Route.bc part1330))
private theorem part1332 : Route 12 106 111 622 0 0 0 :=
  (Route.ab (Route.bc (Route.split 106 111 6 6 311 311 0 0 0 0 0 (Route.bc (Route.ab part1331)) (Route.bc (Route.ab part1331)))))
theorem route_12_106_111 : Route 12 106 111 622 0 0 0 := part1332
private theorem part1333 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part3) (Route.bc part37))
private theorem part1334 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part1333)) (Route.bc (Route.ab part1333)))))
private theorem part1335 : Route 3 3 5 0 6 9 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 0 3 6 0 0 6 (Route.bc (Route.ab part1333)) (Route.bc (Route.ab part1334)))))
private theorem part1336 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part8)) (Route.bc part119))
private theorem part1337 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part1336)) (Route.bc (Route.ab part1334))))
private theorem part1338 : Route 3 5 7 1 19 0 5 :=
  (Route.split 3 5 3 4 0 1 9 10 0 0 5 (Route.bc (Route.ab part1335)) (Route.bc part1337))
private theorem part1339 : Route 1 4 7 0 12 4 0 :=
  (Route.bc (Route.split 1 7 2 2 0 0 6 6 0 0 4 (Route.bc part746) (Route.bc part746)))
private theorem part1340 : Route 1 7 7 0 21 0 4 :=
  (Route.split 1 7 3 4 0 0 9 12 0 0 4 (Route.bc part747) (Route.bc part1339))
private theorem part1341 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part1296)) (Route.bc (Route.ab part1296))))
private theorem part1342 : Route 2 7 7 0 21 1 7 :=
  (Route.bc (Route.split 2 7 3 4 0 0 9 12 3 4 1 (Route.bc part141) (Route.bc part1341)))
private theorem part1343 : Route 3 7 7 0 21 1 11 :=
  (Route.ab (Route.bc (Route.split 7 7 1 2 0 0 0 1 4 7 21 (Route.bc (Route.ab part1340)) (Route.bc (Route.ab part1342)))))
private theorem part1344 : Route 3 7 12 1 40 16 0 :=
  (Route.split 3 7 5 7 1 0 19 21 5 11 0 (Route.bc part1338) (Route.bc part1343))
private theorem part1345 : Route 6 7 12 2 39 32 0 :=
  (Route.ab (Route.bc (Route.split 7 12 3 3 1 1 16 16 0 0 39 (Route.bc (Route.ab part1344)) (Route.bc (Route.ab part1344)))))
private theorem part1346 : Route 7 9 12 3 48 38 0 :=
  (Route.bc (Route.split 7 12 3 6 1 2 16 32 0 0 38 (Route.bc (Route.ab part1344)) (Route.bc (Route.ab part1345))))
private theorem part1347 : Route 7 12 15 5 80 0 36 :=
  (Route.split 7 12 6 9 2 3 32 48 0 0 36 (Route.bc (Route.ab part1345)) (Route.bc part1346))
private theorem part1348 : Route 12 14 15 10 0 75 72 :=
  (Route.bc (Route.split 12 15 7 7 5 5 0 0 36 36 75 (Route.bc (Route.ab part1347)) (Route.bc (Route.ab part1347))))
private theorem part1349 : Route 3 6 8 0 22 1 9 :=
  (Route.split 3 6 4 4 0 0 12 10 0 1 9 (Route.bc part721) (Route.bc part538))
private theorem part1350 : Route 6 7 8 1 3 21 19 :=
  (Route.bc (Route.split 6 8 3 4 0 1 1 2 9 10 21 (Route.bc (Route.ab part1349)) (Route.bc (Route.ab part846))))
private theorem part1351 : Route 6 7 15 3 4 39 17 :=
  (Route.split 6 7 7 8 2 1 1 3 18 21 17 part1228 part1350)
private theorem part1352 : Route 2 2 15 0 1 14 2 :=
  (Route.split 2 2 7 8 0 0 0 1 7 7 2 part1295 part571)
private theorem part1353 : Route 2 4 15 0 2 14 4 :=
  (Route.bc (Route.split 2 15 2 2 0 0 1 1 2 2 14 (Route.bc part1352) (Route.bc part1352)))
private theorem part1354 : Route 2 2 8 1 0 7 1 :=
  (Route.split 2 2 4 4 0 1 0 0 4 3 1 part570 part573)
private theorem part1355 : Route 2 2 15 1 1 13 1 :=
  (Route.split 2 2 7 8 0 1 1 0 6 7 1 part1296 part1354)
private theorem part1356 : Route 2 4 15 1 2 13 3 :=
  (Route.bc (Route.split 2 15 2 2 1 0 1 1 1 2 13 (Route.bc part1355) (Route.bc part1352)))
private theorem part1357 : Route 2 8 15 1 4 13 7 :=
  (Route.bc (Route.split 2 15 4 4 0 1 2 2 4 3 13 (Route.bc part1353) (Route.bc part1356)))
private theorem part1358 : Route 4 8 15 2 3 26 14 :=
  (Route.ab (Route.bc (Route.split 8 15 2 2 1 1 13 13 7 7 3 (Route.bc (Route.ab part1357)) (Route.bc (Route.ab part1357)))))
private theorem part1359 : Route 6 8 15 3 2 39 21 :=
  (Route.ab (Route.bc (Route.split 8 15 2 4 1 2 13 26 7 14 2 (Route.bc (Route.ab part1357)) (Route.bc (Route.ab part1358)))))
private theorem part1360 : Route 6 15 15 6 6 36 38 :=
  (Route.bc (Route.split 6 15 7 8 3 3 4 2 17 21 36 (Route.bc part1351) (Route.bc part1359)))
private theorem part1361 : Route 3 3 5 0 0 5 6 :=
  (Route.split 3 3 2 3 0 0 0 0 2 3 6 (Route.bc (Route.ab part125)) part281)
private theorem part1362 : Route 3 5 6 0 0 12 5 :=
  (Route.split 3 5 3 3 0 0 0 0 6 6 5 (Route.bc part1361) (Route.bc part1361))
private theorem part1363 : Route 2 3 9 1 15 1 1 :=
  (Route.split 2 3 4 5 0 1 8 7 0 1 1 part541 part780)
private theorem part1364 : Route 3 3 9 0 2 16 3 :=
  (Route.split 3 3 4 5 0 0 1 1 7 9 3 part315 part293)
private theorem part1365 : Route 3 5 9 1 3 15 4 :=
  (Route.bc (Route.split 3 9 2 3 1 0 1 2 1 3 15 (Route.bc (Route.ab part1363)) (Route.bc part1364)))
private theorem part1366 : Route 3 5 15 1 3 27 4 :=
  (Route.split 3 5 6 9 0 1 0 3 12 15 4 part1362 part1365)
private theorem part1367 : Route 3 10 15 2 6 26 8 :=
  (Route.bc (Route.split 3 15 5 5 1 1 3 3 4 4 26 (Route.bc part1366) (Route.bc part1366)))
private theorem part1368 : Route 3 15 15 3 9 12 25 :=
  (Route.split 3 15 5 10 1 2 3 6 4 8 25 (Route.bc part1366) (Route.bc part1367))
private theorem part1369 : Route 6 15 15 6 6 37 37 :=
  (Route.ab (Route.bc (Route.split 15 15 3 3 3 3 25 12 12 25 6 (Route.bc (Route.ab (Route.bc part1368))) (Route.bc (Route.ab part1368)))))
private theorem part1370 : Route 12 15 15 12 0 73 75 :=
  (Route.ab (Route.bc (Route.split 15 15 6 6 6 6 36 37 38 37 0 (Route.bc (Route.ab part1360)) (Route.bc (Route.ab part1369)))))
private theorem part1371 : Route 12 15 29 22 0 147 63 :=
  (Route.split 12 15 14 15 10 12 0 0 72 75 63 (Route.bc part1348) (Route.bc part1370))
private theorem part1372 : Route 2 6 15 1 42 0 5 :=
  (Route.split 2 6 7 8 0 1 21 21 0 0 5 part510 part1239)
private theorem part1373 : Route 2 6 15 0 42 1 6 :=
  (Route.bc (Route.split 2 15 3 3 0 0 21 21 3 3 1 (Route.bc part1155) (Route.bc part1155)))
private theorem part1374 : Route 2 12 15 1 84 0 11 :=
  (Route.bc (Route.split 2 15 6 6 1 0 42 42 5 6 0 (Route.bc part1372) (Route.bc part1373)))
private theorem part1375 : Route 4 12 15 2 83 0 22 :=
  (Route.ab (Route.bc (Route.split 12 15 2 2 1 1 0 0 11 11 83 (Route.bc (Route.ab part1374)) (Route.bc (Route.ab part1374)))))
private theorem part1376 : Route 5 6 15 2 39 2 13 :=
  (Route.split 5 6 7 8 1 1 18 21 1 1 13 part661 part983)
private theorem part1377 : Route 2 6 6 0 18 0 6 :=
  (Route.bc (Route.split 2 6 3 3 0 0 9 9 3 3 0 (Route.bc part123) (Route.bc part123)))
private theorem part1378 : Route 5 6 6 0 18 1 14 :=
  (Route.ab (Route.bc (Route.split 6 6 2 3 0 0 0 1 6 8 18 (Route.bc (Route.ab part1377)) (Route.bc (Route.ab part649)))))
private theorem part1379 : Route 5 6 15 2 42 2 12 :=
  (Route.split 5 6 6 9 0 2 18 24 1 1 12 part1378 part834)
private theorem part1380 : Route 5 12 15 4 81 0 25 :=
  (Route.bc (Route.split 5 15 6 6 2 2 39 42 13 12 0 (Route.bc part1376) (Route.bc part1379)))
private theorem part1381 : Route 9 12 15 6 79 0 47 :=
  (Route.ab (Route.bc (Route.split 12 15 4 5 2 4 0 0 22 25 79 (Route.bc (Route.ab part1375)) (Route.bc (Route.ab part1380)))))
private theorem part1382 : Route 12 15 16 11 0 83 74 :=
  (Route.split 12 15 7 9 5 6 0 0 36 47 74 (Route.bc (Route.ab part1347)) (Route.bc (Route.ab part1381)))
private theorem part1383 : Route 12 15 30 21 0 155 64 :=
  (Route.split 12 15 14 16 10 11 0 0 72 83 64 (Route.bc part1348) part1382)
private theorem part1384 : Route 12 15 59 43 0 302 42 :=
  (Route.split 12 15 29 30 22 21 0 0 147 155 42 part1371 part1383)
private theorem part1385 : Route 12 15 60 42 0 310 43 :=
  (Route.split 12 15 30 30 21 21 0 0 155 155 43 part1383 part1383)
private theorem part1386 : Route 12 15 119 85 0 612 0 :=
  (Route.split 12 15 59 60 43 42 0 0 302 310 0 part1384 part1385)
private theorem part1387 : Route 12 30 119 170 0 527 0 :=
  (Route.bc (Route.split 12 119 15 15 85 85 0 0 0 0 527 (Route.bc part1386) (Route.bc part1386)))
private theorem part1388 : Route 12 60 119 340 0 357 0 :=
  (Route.bc (Route.split 12 119 30 30 170 170 0 0 0 0 357 (Route.bc part1387) (Route.bc part1387)))
private theorem part1389 : Route 3 7 9 1 5 16 5 :=
  (Route.split 3 7 3 6 0 1 1 4 6 10 5 (Route.bc part349) (Route.bc part408))
private theorem part1390 : Route 3 7 9 1 5 7 12 :=
  (Route.split 3 7 3 6 0 1 1 4 3 4 12 (Route.bc part528) (Route.bc part529))
private theorem part1391 : Route 6 7 9 2 4 23 17 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 1 16 7 5 12 4 (Route.bc (Route.ab part1389)) (Route.bc (Route.ab part1390)))))
private theorem part1392 : Route 2 6 9 1 24 0 5 :=
  (Route.bc (Route.split 2 9 3 3 1 0 12 12 2 3 0 (Route.bc part910) (Route.bc part555)))
private theorem part1393 : Route 6 7 9 2 1 23 19 :=
  (Route.bc (Route.split 6 9 2 5 1 1 0 1 5 14 23 (Route.bc (Route.ab part1392)) (Route.bc (Route.ab part1070))))
private theorem part1394 : Route 6 9 14 4 5 36 21 :=
  (Route.split 6 9 7 7 2 2 4 1 17 19 21 (Route.bc part1391) (Route.bc part1393))
private theorem part1395 : Route 6 9 15 3 3 42 22 :=
  (Route.split 6 9 5 10 1 2 1 2 14 28 22 (Route.bc (Route.ab part1070)) part1072)
private theorem part1396 : Route 6 9 29 7 8 78 18 :=
  (Route.split 6 9 14 15 4 3 5 3 36 42 18 part1394 part1395)
private theorem part1397 : Route 6 9 30 6 6 84 19 :=
  (Route.split 6 9 15 15 3 3 3 3 42 42 19 part1395 part1395)
private theorem part1398 : Route 6 9 59 13 14 162 12 :=
  (Route.split 6 9 29 30 7 6 8 6 78 84 12 part1396 part1397)
private theorem part1399 : Route 6 9 60 12 12 168 13 :=
  (Route.split 6 9 30 30 6 6 6 6 84 84 13 part1397 part1397)
private theorem part1400 : Route 6 9 119 25 26 330 0 :=
  (Route.split 6 9 59 60 13 12 14 12 162 168 0 part1398 part1399)
private theorem part1401 : Route 3 6 7 0 2 13 6 :=
  (Route.bc (Route.split 3 7 3 3 0 0 1 1 3 3 13 (Route.bc part528) (Route.bc part528)))
private theorem part1402 : Route 3 7 9 0 3 9 13 :=
  (Route.split 3 7 3 6 0 0 1 2 3 6 13 (Route.bc part528) (Route.bc part1401))
private theorem part1403 : Route 3 3 9 0 1 17 3 :=
  (Route.split 3 3 4 5 0 0 0 1 8 9 3 part1280 part293)
private theorem part1404 : Route 3 4 4 0 0 4 8 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 0 4 4 4 (Route.bc (Route.ab part319)) (Route.bc (Route.ab part319))))
private theorem part1405 : Route 3 4 9 1 1 16 3 :=
  (Route.split 3 4 4 5 0 1 0 1 8 8 3 (Route.bc part1404) part346)
private theorem part1406 : Route 3 7 9 1 2 16 6 :=
  (Route.bc (Route.split 3 9 3 4 0 1 1 1 3 3 16 (Route.bc part1403) (Route.bc part1405)))
private theorem part1407 : Route 6 7 9 1 2 25 19 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 0 1 9 16 13 6 2 (Route.bc (Route.ab part1402)) (Route.bc (Route.ab part1406)))))
private theorem part1408 : Route 6 9 12 3 3 31 23 :=
  (Route.split 6 9 5 7 2 1 1 2 12 19 23 (Route.bc (Route.ab part834)) (Route.bc part1407))
private theorem part1409 : Route 4 6 9 1 25 0 11 :=
  (Route.split 4 6 4 5 1 0 10 15 0 0 11 (Route.bc part589) (Route.bc part982))
private theorem part1410 : Route 6 8 9 2 0 24 22 :=
  (Route.bc (Route.split 6 9 4 4 1 1 0 0 11 11 24 (Route.bc (Route.ab part1409)) (Route.bc (Route.ab part1409))))
private theorem part1411 : Route 6 9 16 4 3 42 22 :=
  (Route.split 6 9 8 8 2 2 3 0 20 22 22 (Route.bc part1028) (Route.bc part1410))
private theorem part1412 : Route 6 9 28 7 6 73 19 :=
  (Route.split 6 9 12 16 3 4 3 3 31 42 19 part1408 part1411)
private theorem part1413 : Route 6 6 9 0 1 26 18 :=
  (Route.split 6 6 4 5 0 0 0 1 12 14 18 (Route.bc (Route.ab part667)) (Route.bc (Route.ab part1378)))
private theorem part1414 : Route 6 9 11 2 2 30 24 :=
  (Route.split 6 9 5 6 2 0 1 1 12 18 24 (Route.bc (Route.ab part834)) (Route.bc part1413))
private theorem part1415 : Route 6 9 18 3 4 49 23 :=
  (Route.split 6 9 7 11 1 2 2 2 19 30 23 (Route.bc part1407) part1414)
private theorem part1416 : Route 6 9 29 5 6 79 21 :=
  (Route.split 6 9 11 18 2 3 2 4 30 49 21 part1414 part1415)
private theorem part1417 : Route 6 9 57 12 12 152 14 :=
  (Route.split 6 9 28 29 7 5 6 6 73 79 14 part1412 part1416)
private theorem part1418 : Route 6 9 34 7 7 91 19 :=
  (Route.split 6 9 16 18 4 3 3 4 42 49 19 part1411 part1415)
private theorem part1419 : Route 6 9 62 14 13 164 12 :=
  (Route.split 6 9 28 34 7 7 6 7 73 91 12 part1412 part1418)
private theorem part1420 : Route 6 9 119 26 25 316 0 :=
  (Route.split 6 9 57 62 12 14 12 13 152 164 0 part1417 part1419)
private theorem part1421 : Route 9 12 119 51 646 0 0 :=
  (Route.bc (Route.split 9 119 6 6 25 26 330 316 0 0 0 (Route.bc (Route.ab part1400)) (Route.bc (Route.ab part1420))))
private theorem part1422 : Route 12 18 119 102 0 595 0 :=
  (Route.bc (Route.split 12 119 9 9 51 51 0 0 0 0 595 (Route.bc (Route.ab part1421)) (Route.bc (Route.ab part1421))))
private theorem part1423 : Route 12 33 119 187 0 510 0 :=
  (Route.bc (Route.split 12 119 15 18 85 102 0 0 0 0 510 (Route.bc part1386) (Route.bc part1422)))
private theorem part1424 : Route 12 63 119 357 0 340 0 :=
  (Route.bc (Route.split 12 119 30 33 170 187 0 0 0 0 340 (Route.bc part1387) (Route.bc part1423)))
private theorem part1425 : Route 12 119 123 697 0 0 0 :=
  (Route.split 12 119 60 63 340 357 0 0 0 0 0 (Route.bc part1388) (Route.bc part1424))
theorem route_12_119_123 : Route 12 119 123 697 0 0 0 := part1425
private theorem part1426 : Route 3 8 16 2 2 21 10 :=
  (Route.bc (Route.split 3 16 4 4 1 1 1 1 5 5 21 (Route.bc part1041) (Route.bc part1041)))
private theorem part1427 : Route 3 16 16 4 4 19 20 :=
  (Route.bc (Route.split 3 16 8 8 2 2 2 2 10 10 19 (Route.bc part1426) (Route.bc part1426)))
private theorem part1428 : Route 3 8 10 0 6 14 11 :=
  (Route.split 3 8 4 6 0 0 4 2 5 9 11 (Route.bc part596) (Route.bc part700))
private theorem part1429 : Route 3 8 16 0 8 23 11 :=
  (Route.split 3 8 6 10 0 0 2 6 9 14 11 (Route.bc part700) part1428)
private theorem part1430 : Route 3 16 16 2 10 21 21 :=
  (Route.split 3 16 8 8 2 0 2 8 10 11 21 (Route.bc part1426) (Route.bc part1429))
private theorem part1431 : Route 3 16 32 6 14 41 17 :=
  (Route.split 3 16 16 16 4 2 4 10 20 21 17 (Route.bc part1427) part1430)
private theorem part1432 : Route 3 32 32 12 28 34 35 :=
  (Route.split 3 32 16 16 6 6 14 14 17 17 35 (Route.bc part1431) (Route.bc part1431))
private theorem part1433 : Route 3 8 17 0 4 24 12 :=
  (Route.bc (Route.split 3 17 4 4 0 0 2 2 6 6 24 (Route.bc part926) (Route.bc part926)))
private theorem part1434 : Route 3 16 17 3 7 21 21 :=
  (Route.bc (Route.split 3 17 8 8 0 3 4 3 12 9 21 (Route.bc part1433) (Route.bc part928)))
private theorem part1435 : Route 3 16 17 2 13 22 21 :=
  (Route.bc (Route.split 3 17 8 8 2 0 9 4 9 12 22 (Route.bc part930) (Route.bc part1433)))
private theorem part1436 : Route 3 17 32 5 20 42 19 :=
  (Route.split 3 17 16 16 3 2 7 13 21 21 19 (Route.bc part1434) (Route.bc part1435))
private theorem part1437 : Route 3 32 33 11 34 36 36 :=
  (Route.split 3 32 16 17 6 5 14 20 17 19 36 (Route.bc part1431) (Route.bc part1436))
private theorem part1438 : Route 3 32 65 23 62 70 24 :=
  (Route.split 3 32 32 33 12 11 28 34 34 36 24 part1432 part1437)
private theorem part1439 : Route 3 16 33 6 17 42 17 :=
  (Route.split 3 16 16 17 4 2 4 13 20 22 17 (Route.bc part1427) part1435)
private theorem part1440 : Route 3 32 33 12 34 36 34 :=
  (Route.bc (Route.split 3 33 16 16 6 6 17 17 17 17 36 (Route.bc part1439) (Route.bc part1439)))
private theorem part1441 : Route 3 17 17 3 16 21 21 :=
  (Route.split 3 17 8 9 0 3 4 12 12 9 21 (Route.bc part1433) (Route.bc part933))
private theorem part1442 : Route 3 17 33 6 23 42 18 :=
  (Route.split 3 17 16 17 3 3 7 16 21 21 18 (Route.bc part1434) part1441)
private theorem part1443 : Route 3 33 33 12 40 35 36 :=
  (Route.split 3 33 16 17 6 6 17 23 17 18 36 (Route.bc part1439) (Route.bc part1442))
private theorem part1444 : Route 3 33 65 24 74 69 24 :=
  (Route.split 3 33 32 33 12 12 34 40 34 35 24 (Route.bc part1440) part1443)
private theorem part1445 : Route 3 65 65 47 136 46 48 :=
  (Route.bc (Route.split 3 65 32 33 23 24 62 74 24 24 46 (Route.bc part1438) (Route.bc part1444)))
private theorem part1446 : Route 3 33 65 23 74 72 24 :=
  (Route.split 3 33 32 33 11 12 34 40 36 36 24 (Route.bc part1437) (Route.bc part1443))
private theorem part1447 : Route 3 8 19 1 10 26 10 :=
  (Route.split 3 8 9 10 0 1 7 3 12 14 10 part636 part929)
private theorem part1448 : Route 2 3 19 0 27 1 3 :=
  (Route.split 2 3 8 11 0 0 12 15 0 1 3 part489 part820)
private theorem part1449 : Route 3 4 19 0 2 27 6 :=
  (Route.bc (Route.split 3 19 2 2 0 0 1 1 3 3 27 (Route.bc (Route.ab part1448)) (Route.bc (Route.ab part1448))))
private theorem part1450 : Route 3 4 19 3 1 24 3 :=
  (Route.split 3 4 9 10 2 1 0 1 11 13 3 part911 part804)
private theorem part1451 : Route 3 8 19 3 3 24 9 :=
  (Route.bc (Route.split 3 19 4 4 0 3 2 1 6 3 24 (Route.bc part1449) (Route.bc part1450)))
private theorem part1452 : Route 3 16 19 4 13 23 19 :=
  (Route.bc (Route.split 3 19 8 8 1 3 10 3 10 9 23 (Route.bc part1447) (Route.bc part1451)))
private theorem part1453 : Route 3 8 19 0 4 27 12 :=
  (Route.bc (Route.split 3 19 4 4 0 0 2 2 6 6 27 (Route.bc part1449) (Route.bc part1449)))
private theorem part1454 : Route 3 16 19 3 7 24 21 :=
  (Route.bc (Route.split 3 19 8 8 3 0 3 4 9 12 24 (Route.bc part1451) (Route.bc part1453)))
private theorem part1455 : Route 3 19 32 7 20 40 20 :=
  (Route.split 3 19 16 16 4 3 13 7 19 21 20 (Route.bc part1452) (Route.bc part1454))
private theorem part1456 : Route 3 32 35 13 34 37 34 :=
  (Route.split 3 32 16 19 6 7 14 20 17 20 34 (Route.bc part1431) (Route.bc part1455))
private theorem part1457 : Route 3 7 8 0 4 12 9 :=
  (Route.split 3 7 4 4 0 0 2 2 6 6 9 (Route.bc part142) (Route.bc part142))
private theorem part1458 : Route 3 7 18 1 11 25 8 :=
  (Route.split 3 7 8 10 0 1 4 7 12 13 8 part1457 part803)
private theorem part1459 : Route 3 4 18 1 1 25 5 :=
  (Route.split 3 4 8 10 0 1 0 1 12 13 5 part1040 part804)
private theorem part1460 : Route 3 8 18 2 2 24 10 :=
  (Route.bc (Route.split 3 18 4 4 1 1 1 1 5 5 24 (Route.bc part1459) (Route.bc part1459)))
private theorem part1461 : Route 3 15 18 3 13 23 18 :=
  (Route.bc (Route.split 3 18 7 8 1 2 11 2 8 10 23 (Route.bc part1458) (Route.bc part1460)))
private theorem part1462 : Route 3 6 18 0 2 26 9 :=
  (Route.split 3 6 8 10 0 0 0 2 12 14 9 part1171 part1090)
private theorem part1463 : Route 3 10 18 1 3 25 14 :=
  (Route.bc (Route.split 3 18 4 6 1 0 1 2 5 9 25 (Route.bc part1459) (Route.bc part1462)))
private theorem part1464 : Route 3 18 18 3 5 23 24 :=
  (Route.bc (Route.split 3 18 8 10 2 1 2 3 10 14 23 (Route.bc part1460) (Route.bc part1463)))
private theorem part1465 : Route 3 18 33 6 18 42 20 :=
  (Route.split 3 18 15 18 3 3 13 5 18 24 20 (Route.bc part1461) (Route.bc part1464))
private theorem part1466 : Route 3 33 35 12 41 38 36 :=
  (Route.split 3 33 17 18 6 6 23 18 18 20 36 (Route.bc part1442) (Route.bc part1465))
private theorem part1467 : Route 3 35 65 25 75 70 25 :=
  (Route.split 3 35 32 33 13 12 34 41 34 36 25 (Route.bc part1456) (Route.bc part1466))
private theorem part1468 : Route 3 65 68 48 149 49 47 :=
  (Route.split 3 65 33 35 23 25 74 75 24 25 47 (Route.bc part1446) (Route.bc part1467))
private theorem part1469 : Route 3 65 133 95 285 95 0 :=
  (Route.split 3 65 65 68 47 48 136 149 46 49 0 part1445 part1468)
private theorem part1470 : Route 6 65 133 190 190 190 0 :=
  (Route.ab (Route.bc (Route.split 65 133 3 3 95 95 95 95 0 0 190 (Route.bc (Route.ab part1469)) (Route.bc (Route.ab part1469)))))
private theorem part1471 : Route 6 130 133 380 380 0 0 :=
  (Route.bc (Route.split 6 133 65 65 190 190 190 190 0 0 0 (Route.bc part1470) (Route.bc part1470)))
private theorem part1472 : Route 12 130 133 760 0 0 0 :=
  (Route.ab (Route.bc (Route.split 130 133 6 6 380 380 0 0 0 0 0 (Route.bc (Route.ab part1471)) (Route.bc (Route.ab part1471)))))
theorem route_12_130_133 : Route 12 130 133 760 0 0 0 := part1472
private theorem part1473 : Route 6 33 65 46 51 144 48 :=
  (Route.ab (Route.bc (Route.split 33 65 3 3 23 23 72 72 24 24 51 (Route.bc (Route.ab part1446)) (Route.bc (Route.ab part1446)))))
private theorem part1474 : Route 3 8 18 2 8 24 9 :=
  (Route.split 3 8 8 10 1 1 5 3 10 14 9 part597 part929)
private theorem part1475 : Route 3 16 18 4 10 22 19 :=
  (Route.bc (Route.split 3 18 8 8 2 2 8 2 9 10 22 (Route.bc part1474) (Route.bc part1460)))
private theorem part1476 : Route 3 16 34 6 20 43 17 :=
  (Route.split 3 16 16 18 2 4 10 10 21 22 17 part1430 part1475)
private theorem part1477 : Route 3 32 34 12 40 37 34 :=
  (Route.bc (Route.split 3 34 16 16 6 6 20 20 17 17 37 (Route.bc part1476) (Route.bc part1476)))
private theorem part1478 : Route 3 33 34 12 35 37 36 :=
  (Route.split 3 33 16 18 6 6 17 18 17 20 36 (Route.bc part1439) (Route.bc part1465))
private theorem part1479 : Route 3 34 65 24 75 70 25 :=
  (Route.split 3 34 32 33 12 12 40 35 34 36 25 (Route.bc part1477) (Route.bc part1478))
private theorem part1480 : Route 3 16 17 0 8 24 24 :=
  (Route.bc (Route.split 3 17 8 8 0 0 4 4 12 12 24 (Route.bc part1433) (Route.bc part1433)))
private theorem part1481 : Route 2 3 17 1 24 0 2 :=
  (Route.split 2 3 8 9 0 1 12 12 0 0 2 part489 part910)
private theorem part1482 : Route 3 4 17 2 0 23 4 :=
  (Route.bc (Route.split 3 17 2 2 1 1 0 0 2 2 23 (Route.bc (Route.ab part1481)) (Route.bc (Route.ab part1481))))
private theorem part1483 : Route 3 8 17 4 0 21 8 :=
  (Route.bc (Route.split 3 17 4 4 2 2 0 0 4 4 21 (Route.bc part1482) (Route.bc part1482)))
private theorem part1484 : Route 3 17 17 7 9 17 18 :=
  (Route.split 3 17 8 9 4 3 0 9 8 9 18 (Route.bc part1483) (Route.bc part913))
private theorem part1485 : Route 3 17 33 7 17 42 17 :=
  (Route.split 3 17 16 17 0 7 8 9 24 18 17 (Route.bc part1480) (Route.bc part1484))
private theorem part1486 : Route 3 17 65 12 37 84 12 :=
  (Route.split 3 17 32 33 5 7 20 17 42 42 12 part1436 part1485)
private theorem part1487 : Route 2 3 8 0 11 1 3 :=
  (Route.split 2 3 4 4 0 0 6 5 0 1 3 part115 part483)
private theorem part1488 : Route 2 3 17 1 23 1 2 :=
  (Route.split 2 3 8 9 0 1 11 12 1 0 2 part1487 part910)
private theorem part1489 : Route 3 4 17 1 2 23 5 :=
  (Route.bc (Route.split 3 17 2 2 1 0 1 1 2 3 23 (Route.bc (Route.ab part1488)) (Route.bc (Route.ab part925))))
private theorem part1490 : Route 3 8 17 1 4 23 11 :=
  (Route.bc (Route.split 3 17 4 4 0 1 2 2 6 5 23 (Route.bc part926) (Route.bc part1489)))
private theorem part1491 : Route 3 16 17 3 13 21 20 :=
  (Route.bc (Route.split 3 17 8 8 1 2 4 9 11 9 21 (Route.bc part1490) (Route.bc part930)))
private theorem part1492 : Route 3 17 32 6 20 41 18 :=
  (Route.split 3 17 16 16 3 3 13 7 20 21 18 (Route.bc part1491) (Route.bc part1434))
private theorem part1493 : Route 3 17 65 13 37 83 11 :=
  (Route.split 3 17 32 33 6 7 20 17 41 42 11 part1492 part1485)
private theorem part1494 : Route 3 34 65 25 74 71 23 :=
  (Route.bc (Route.split 3 65 17 17 12 13 37 37 12 11 71 (Route.bc part1486) (Route.bc part1493)))
private theorem part1495 : Route 6 34 65 49 50 141 48 :=
  (Route.ab (Route.bc (Route.split 34 65 3 3 24 25 70 71 25 23 50 (Route.bc (Route.ab part1479)) (Route.bc (Route.ab part1494)))))
private theorem part1496 : Route 6 65 67 95 101 96 95 :=
  (Route.split 6 65 33 34 46 49 51 50 48 48 95 (Route.bc part1473) (Route.bc part1495))
private theorem part1497 : Route 3 17 32 6 14 42 18 :=
  (Route.split 3 17 16 16 3 3 7 7 21 21 18 (Route.bc part1434) (Route.bc part1434))
private theorem part1498 : Route 3 17 65 13 31 84 11 :=
  (Route.split 3 17 32 33 6 7 14 17 42 42 11 part1497 part1485)
private theorem part1499 : Route 3 34 65 26 62 71 22 :=
  (Route.bc (Route.split 3 65 17 17 13 13 31 31 11 11 71 (Route.bc part1498) (Route.bc part1498)))
private theorem part1500 : Route 3 8 14 1 7 19 10 :=
  (Route.split 3 8 6 8 0 1 2 5 9 10 10 (Route.bc part700) part597)
private theorem part1501 : Route 3 14 16 3 9 20 17 :=
  (Route.split 3 14 8 8 2 1 2 7 10 10 17 (Route.bc part1143) (Route.bc part1500))
private theorem part1502 : Route 3 10 14 1 3 19 14 :=
  (Route.bc (Route.split 3 14 4 6 1 0 1 2 5 9 19 (Route.bc part1142) (Route.bc part1146)))
private theorem part1503 : Route 3 14 18 3 5 24 17 :=
  (Route.split 3 14 8 10 2 1 2 3 10 14 17 (Route.bc part1143) (Route.bc part1502))
private theorem part1504 : Route 3 14 34 6 14 44 14 :=
  (Route.split 3 14 16 18 3 3 9 5 20 24 14 part1501 part1503)
private theorem part1505 : Route 3 10 16 1 3 22 14 :=
  (Route.bc (Route.split 3 16 4 6 1 0 1 2 5 9 22 (Route.bc part1041) (Route.bc part1172)))
private theorem part1506 : Route 3 16 18 3 5 24 20 :=
  (Route.split 3 16 8 10 2 1 2 3 10 14 20 (Route.bc part1426) (Route.bc part1505))
private theorem part1507 : Route 3 16 34 5 15 45 18 :=
  (Route.split 3 16 16 18 2 3 10 5 21 24 18 part1430 part1506)
private theorem part1508 : Route 3 30 34 11 29 39 32 :=
  (Route.bc (Route.split 3 34 14 16 6 5 14 15 14 18 39 (Route.bc part1504) (Route.bc part1507)))
private theorem part1509 : Route 3 18 19 4 14 23 22 :=
  (Route.split 3 18 8 11 2 2 2 12 10 13 22 (Route.bc part1460) (Route.bc part1003))
private theorem part1510 : Route 3 19 34 7 21 43 20 :=
  (Route.split 3 19 16 18 3 4 7 14 21 22 20 (Route.bc part1454) (Route.bc part1509))
private theorem part1511 : Route 3 34 35 12 36 38 38 :=
  (Route.split 3 34 16 19 5 7 15 21 18 20 38 (Route.bc part1507) (Route.bc part1510))
private theorem part1512 : Route 3 34 65 23 65 70 27 :=
  (Route.split 3 34 30 35 11 12 29 36 32 38 27 (Route.bc part1508) part1511)
private theorem part1513 : Route 6 34 65 49 39 141 49 :=
  (Route.ab (Route.bc (Route.split 34 65 3 3 26 23 71 70 22 27 39 (Route.bc (Route.ab part1499)) (Route.bc (Route.ab part1512)))))
private theorem part1514 : Route 6 65 67 95 90 97 95 :=
  (Route.split 6 65 33 34 46 49 51 39 48 49 95 (Route.bc part1473) (Route.bc part1513))
private theorem part1515 : Route 6 65 134 190 191 193 0 :=
  (Route.split 6 65 67 67 95 95 101 90 96 97 0 part1496 part1514)
private theorem part1516 : Route 3 33 66 24 69 71 24 :=
  (Route.split 3 33 32 34 12 12 34 35 34 37 24 (Route.bc part1440) part1478)
private theorem part1517 : Route 3 66 66 48 138 47 48 :=
  (Route.bc (Route.split 3 66 33 33 24 24 69 69 24 24 47 (Route.bc part1516) (Route.bc part1516)))
private theorem part1518 : Route 3 33 34 13 35 37 34 :=
  (Route.bc (Route.split 3 34 14 19 6 7 14 21 14 20 37 (Route.bc part1504) (Route.bc part1510)))
private theorem part1519 : Route 3 33 66 24 69 73 23 :=
  (Route.split 3 33 32 34 11 13 34 35 36 37 23 (Route.bc part1437) part1518)
private theorem part1520 : Route 3 66 66 48 138 46 49 :=
  (Route.split 3 66 33 33 24 24 69 69 23 23 49 (Route.bc part1519) (Route.bc part1519))
private theorem part1521 : Route 6 66 66 96 90 93 97 :=
  (Route.ab (Route.bc (Route.split 66 66 3 3 48 48 47 46 48 49 90 (Route.bc (Route.ab part1517)) (Route.bc (Route.ab part1520)))))
private theorem part1522 : Route 2 2 8 0 0 8 2 :=
  (Route.split 2 2 4 4 0 0 0 0 4 4 2 part570 part570)
private theorem part1523 : Route 2 2 16 0 1 15 2 :=
  (Route.split 2 2 8 8 0 0 1 0 7 8 2 part571 part1522)
private theorem part1524 : Route 2 4 16 0 2 15 4 :=
  (Route.bc (Route.split 2 16 2 2 0 0 1 1 2 2 15 (Route.bc part1523) (Route.bc part1523)))
private theorem part1525 : Route 2 2 16 1 1 14 1 :=
  (Route.split 2 2 8 8 0 1 1 0 7 7 1 part571 part1354)
private theorem part1526 : Route 2 4 16 1 2 14 3 :=
  (Route.bc (Route.split 2 16 2 2 1 0 1 1 1 2 14 (Route.bc part1525) (Route.bc part1523)))
private theorem part1527 : Route 2 8 16 1 4 14 7 :=
  (Route.bc (Route.split 2 16 4 4 0 1 2 2 4 3 14 (Route.bc part1524) (Route.bc part1526)))
private theorem part1528 : Route 4 8 10 1 2 19 14 :=
  (Route.split 4 8 4 6 0 1 1 1 8 11 14 (Route.bc part1321) (Route.bc part1317))
private theorem part1529 : Route 4 8 16 2 3 30 13 :=
  (Route.split 4 8 6 10 1 1 1 2 11 19 13 (Route.bc part1317) part1528)
private theorem part1530 : Route 6 8 16 3 2 44 20 :=
  (Route.ab (Route.bc (Route.split 8 16 2 4 1 2 14 30 7 13 2 (Route.bc (Route.ab part1527)) (Route.bc (Route.ab part1529)))))
private theorem part1531 : Route 6 16 16 6 4 40 41 :=
  (Route.split 6 16 8 8 3 3 2 2 20 20 41 (Route.bc part1530) (Route.bc part1530))
private theorem part1532 : Route 2 4 10 0 2 9 4 :=
  (Route.bc (Route.split 2 10 2 2 0 0 1 1 2 2 9 (Route.bc part10) (Route.bc part10)))
private theorem part1533 : Route 2 8 10 1 4 8 7 :=
  (Route.bc (Route.split 2 10 4 4 1 0 2 2 3 4 8 (Route.bc part18) (Route.bc part1532)))
private theorem part1534 : Route 2 6 8 0 3 7 6 :=
  (Route.bc (Route.split 2 8 2 4 0 0 1 2 2 4 7 (Route.bc part571) (Route.bc part572)))
private theorem part1535 : Route 2 8 10 0 5 10 7 :=
  (Route.split 2 8 4 6 0 0 2 3 4 6 7 (Route.bc part572) (Route.bc part1534))
private theorem part1536 : Route 4 8 10 1 4 18 14 :=
  (Route.ab (Route.bc (Route.split 8 10 2 2 0 1 10 8 7 7 4 (Route.bc (Route.ab part1535)) (Route.bc (Route.ab part1533)))))
private theorem part1537 : Route 6 8 10 2 3 26 21 :=
  (Route.ab (Route.bc (Route.split 8 10 2 4 1 1 8 18 7 14 3 (Route.bc (Route.ab part1533)) (Route.bc (Route.ab part1536)))))
private theorem part1538 : Route 3 6 10 0 28 1 9 :=
  (Route.split 3 6 5 5 0 0 13 15 1 0 9 (Route.bc part295) (Route.bc part659))
private theorem part1539 : Route 5 6 10 1 27 1 14 :=
  (Route.split 5 6 4 6 0 1 12 15 0 1 14 (Route.bc (Route.ab part982)) part302)
private theorem part1540 : Route 6 8 10 1 2 27 23 :=
  (Route.bc (Route.split 6 10 3 5 0 1 1 1 9 14 27 (Route.bc (Route.ab part1538)) (Route.bc (Route.ab part1539))))
private theorem part1541 : Route 6 10 16 3 5 44 25 :=
  (Route.split 6 10 8 8 2 1 3 2 21 23 25 (Route.bc part1537) (Route.bc part1540))
private theorem part1542 : Route 6 16 18 6 7 45 41 :=
  (Route.split 6 16 8 10 3 3 2 5 20 25 41 (Route.bc part1530) (Route.bc part1541))
private theorem part1543 : Route 6 16 34 12 11 85 35 :=
  (Route.split 6 16 16 18 6 6 4 7 40 45 35 part1531 part1542)
private theorem part1544 : Route 4 4 8 0 2 16 7 :=
  (Route.split 4 4 4 4 0 0 1 1 8 8 7 (Route.bc part1319) (Route.bc part1319))
private theorem part1545 : Route 4 6 8 0 23 2 11 :=
  (Route.bc (Route.split 4 8 2 4 0 0 7 16 4 7 2 (Route.bc (Route.ab part572)) (Route.bc (Route.ab part1544))))
private theorem part1546 : Route 4 4 6 0 12 12 0 :=
  (Route.bc (Route.split 4 6 2 2 0 0 6 6 0 0 12 (Route.bc (Route.ab part588)) (Route.bc (Route.ab part588))))
private theorem part1547 : Route 4 6 8 1 22 0 11 :=
  (Route.split 4 6 4 4 0 1 12 10 0 0 11 (Route.bc part1546) (Route.bc part589))
private theorem part1548 : Route 6 8 8 1 2 22 22 :=
  (Route.split 6 8 4 4 0 1 2 0 11 11 22 (Route.bc (Route.ab part1545)) (Route.bc (Route.ab part1547)))
private theorem part1549 : Route 6 8 16 2 4 44 21 :=
  (Route.split 6 8 8 8 1 1 2 2 22 22 21 part1548 part1548)
private theorem part1550 : Route 3 8 8 0 0 12 12 :=
  (Route.split 3 8 4 4 0 0 0 0 6 6 12 (Route.bc part1040) (Route.bc part1040))
private theorem part1551 : Route 6 8 8 0 0 24 24 :=
  (Route.ab (Route.bc (Route.split 8 8 3 3 0 0 12 12 12 12 0 (Route.bc (Route.ab part1550)) (Route.bc (Route.ab part1550)))))
private theorem part1552 : Route 6 8 8 1 2 21 23 :=
  (Route.bc (Route.split 6 8 3 5 0 1 1 1 9 14 21 (Route.bc (Route.ab part1349)) (Route.bc (Route.ab part983))))
private theorem part1553 : Route 6 8 16 1 2 45 23 :=
  (Route.split 6 8 8 8 0 1 0 2 24 21 23 part1551 part1552)
private theorem part1554 : Route 6 16 16 3 6 43 44 :=
  (Route.bc (Route.split 6 16 8 8 2 1 4 2 21 23 43 (Route.bc part1549) (Route.bc part1553)))
private theorem part1555 : Route 6 16 34 9 13 88 38 :=
  (Route.split 6 16 16 18 3 6 6 7 43 45 38 part1554 part1542)
private theorem part1556 : Route 6 32 34 21 24 76 73 :=
  (Route.bc (Route.split 6 34 16 16 12 9 11 13 35 38 76 (Route.bc part1543) (Route.bc part1555)))
private theorem part1557 : Route 3 8 15 0 4 21 12 :=
  (Route.bc (Route.split 3 15 4 4 0 0 2 2 6 6 21 (Route.bc part1156) (Route.bc part1156)))
private theorem part1558 : Route 3 15 16 3 7 21 18 :=
  (Route.split 3 15 8 8 3 0 3 4 9 12 18 (Route.bc part1159) (Route.bc part1557))
private theorem part1559 : Route 3 15 34 6 20 44 15 :=
  (Route.split 3 15 16 18 3 3 7 13 21 23 15 part1558 part1461)
private theorem part1560 : Route 3 34 34 13 41 35 37 :=
  (Route.split 3 34 15 19 6 7 20 21 15 20 37 (Route.bc part1559) (Route.bc part1510))
private theorem part1561 : Route 3 10 12 1 7 16 13 :=
  (Route.split 3 10 6 6 0 1 2 5 9 7 13 (Route.bc part1090) (Route.bc part137))
private theorem part1562 : Route 3 10 18 1 9 25 13 :=
  (Route.split 3 10 6 12 0 1 2 7 9 16 13 (Route.bc part1090) part1561)
private theorem part1563 : Route 3 18 18 3 11 23 23 :=
  (Route.split 3 18 8 10 2 1 2 9 10 13 23 (Route.bc part1460) (Route.bc part1562))
private theorem part1564 : Route 3 18 34 7 21 42 19 :=
  (Route.split 3 18 16 18 4 3 10 11 19 23 19 (Route.bc part1475) part1563)
private theorem part1565 : Route 3 34 34 13 41 36 36 :=
  (Route.split 3 34 16 18 6 7 20 21 17 19 36 (Route.bc part1476) (Route.bc part1564))
private theorem part1566 : Route 6 34 34 26 28 71 73 :=
  (Route.ab (Route.bc (Route.split 34 34 3 3 13 13 35 36 37 36 28 (Route.bc (Route.ab part1560)) (Route.bc (Route.ab part1565)))))
private theorem part1567 : Route 6 34 66 47 52 146 50 :=
  (Route.split 6 34 32 34 21 26 24 28 73 73 50 (Route.bc part1556) (Route.bc part1566))
private theorem part1568 : Route 6 32 34 24 22 73 70 :=
  (Route.bc (Route.split 6 34 16 16 12 12 11 11 35 35 73 (Route.bc part1543) (Route.bc part1543)))
private theorem part1569 : Route 6 34 66 50 50 143 47 :=
  (Route.split 6 34 32 34 24 26 22 28 70 73 47 (Route.bc part1568) (Route.bc part1566))
private theorem part1570 : Route 6 66 68 97 102 97 96 :=
  (Route.split 6 66 34 34 47 50 52 50 50 47 96 (Route.bc part1567) (Route.bc part1569))
private theorem part1571 : Route 6 66 134 193 192 190 0 :=
  (Route.split 6 66 66 68 96 97 90 102 93 97 0 part1521 part1570)
private theorem part1572 : Route 6 131 134 383 383 0 0 :=
  (Route.bc (Route.split 6 134 65 66 190 193 191 192 0 0 0 (Route.bc part1515) (Route.bc part1571)))
private theorem part1573 : Route 12 131 134 766 0 0 0 :=
  (Route.ab (Route.bc (Route.split 131 134 6 6 383 383 0 0 0 0 0 (Route.bc (Route.ab part1572)) (Route.bc (Route.ab part1572)))))
theorem route_12_131_134 : Route 12 131 134 766 0 0 0 := part1573
private theorem part1574 : Route 3 34 66 24 70 72 25 :=
  (Route.split 3 34 33 33 12 12 35 35 36 36 25 (Route.bc part1478) (Route.bc part1478))
private theorem part1575 : Route 6 34 66 48 46 144 50 :=
  (Route.ab (Route.bc (Route.split 34 66 3 3 24 24 72 72 25 25 46 (Route.bc (Route.ab part1574)) (Route.bc (Route.ab part1574)))))
private theorem part1576 : Route 6 33 34 24 23 74 72 :=
  (Route.ab (Route.bc (Route.split 33 34 3 3 12 12 37 37 36 36 23 (Route.bc (Route.ab part1478)) (Route.bc (Route.ab part1478)))))
private theorem part1577 : Route 6 16 17 6 7 43 40 :=
  (Route.split 6 16 8 9 2 4 4 3 21 22 40 (Route.bc part1549) (Route.bc part1411))
private theorem part1578 : Route 6 16 33 9 13 87 37 :=
  (Route.split 6 16 16 17 3 6 6 7 44 43 37 (Route.bc part1554) part1577)
private theorem part1579 : Route 6 18 33 12 12 84 40 :=
  (Route.ab (Route.bc (Route.split 18 33 3 3 6 6 42 42 20 20 12 (Route.bc (Route.ab part1465)) (Route.bc (Route.ab part1465)))))
private theorem part1580 : Route 6 33 34 21 25 77 75 :=
  (Route.split 6 33 16 18 9 12 13 12 37 40 75 (Route.bc part1578) (Route.bc part1579))
private theorem part1581 : Route 6 34 66 45 48 147 53 :=
  (Route.split 6 34 33 33 24 21 23 25 72 75 53 (Route.bc part1576) (Route.bc part1580))
private theorem part1582 : Route 6 66 68 93 94 103 99 :=
  (Route.split 6 66 34 34 48 45 46 48 50 53 99 (Route.bc part1575) (Route.bc part1581))
private theorem part1583 : Route 3 16 34 6 14 42 18 :=
  (Route.split 3 16 17 17 3 3 7 7 21 21 18 part1434 part1434)
private theorem part1584 : Route 6 16 34 11 9 87 36 :=
  (Route.ab (Route.bc (Route.split 16 34 3 3 6 5 42 45 18 18 9 (Route.bc (Route.ab part1583)) (Route.bc (Route.ab part1507)))))
private theorem part1585 : Route 6 16 17 5 5 45 41 :=
  (Route.split 6 16 8 9 1 4 2 3 23 22 41 (Route.bc part1553) (Route.bc part1411))
private theorem part1586 : Route 3 6 10 0 30 0 9 :=
  (Route.split 3 6 5 5 0 0 15 15 0 0 9 (Route.bc part659) (Route.bc part659))
private theorem part1587 : Route 2 3 10 0 17 2 2 :=
  (Route.split 2 3 5 5 0 0 7 10 2 0 2 part147 part774)
private theorem part1588 : Route 2 6 10 1 29 1 4 :=
  (Route.bc (Route.split 2 10 3 3 0 1 17 12 2 2 1 (Route.bc part1587) (Route.bc part796)))
private theorem part1589 : Route 2 3 10 0 15 0 3 :=
  (Route.split 2 3 4 6 0 0 6 9 0 0 3 part115 part123)
private theorem part1590 : Route 2 6 10 0 30 0 6 :=
  (Route.bc (Route.split 2 10 3 3 0 0 15 15 3 3 0 (Route.bc part1589) (Route.bc part1589)))
private theorem part1591 : Route 4 6 10 1 29 1 10 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 1 0 1 0 4 6 29 (Route.bc (Route.ab part1588)) (Route.bc (Route.ab part1590)))))
private theorem part1592 : Route 6 7 10 1 1 29 19 :=
  (Route.bc (Route.split 6 10 3 4 0 1 0 1 9 10 29 (Route.bc (Route.ab part1586)) (Route.bc (Route.ab part1591))))
private theorem part1593 : Route 6 7 17 3 2 47 17 :=
  (Route.split 6 7 7 10 2 1 1 1 18 29 17 part1228 part1592)
private theorem part1594 : Route 4 6 11 1 31 0 11 :=
  (Route.split 4 6 5 6 0 1 15 16 0 0 11 (Route.bc part982) part722)
private theorem part1595 : Route 6 8 11 2 0 30 22 :=
  (Route.bc (Route.split 6 11 4 4 1 1 0 0 11 11 30 (Route.bc (Route.ab part1594)) (Route.bc (Route.ab part1594))))
private theorem part1596 : Route 6 11 17 4 2 46 28 :=
  (Route.split 6 11 8 9 2 2 0 2 22 24 28 (Route.bc part1595) (Route.bc part1414))
private theorem part1597 : Route 6 17 18 7 4 45 43 :=
  (Route.split 6 17 7 11 3 4 2 2 17 28 43 (Route.bc part1593) (Route.bc part1596))
private theorem part1598 : Route 6 17 34 12 9 86 38 :=
  (Route.split 6 17 16 18 5 7 5 4 41 45 38 (Route.bc part1585) part1597)
private theorem part1599 : Route 6 33 34 23 18 75 74 :=
  (Route.bc (Route.split 6 34 16 17 11 12 9 9 36 38 75 (Route.bc part1584) (Route.bc part1598)))
private theorem part1600 : Route 6 34 66 47 41 146 51 :=
  (Route.split 6 34 33 33 23 24 18 23 74 72 51 (Route.bc part1599) (Route.bc part1576))
private theorem part1601 : Route 6 66 68 94 93 101 99 :=
  (Route.split 6 66 34 34 47 47 41 52 51 50 99 (Route.bc part1600) (Route.bc part1567))
private theorem part1602 : Route 12 66 68 187 0 204 198 :=
  (Route.ab (Route.bc (Route.split 66 68 6 6 93 94 103 101 99 99 0 (Route.bc (Route.ab part1582)) (Route.bc (Route.ab part1601)))))
private theorem part1603 : Route 2 2 9 1 0 8 1 :=
  (Route.split 2 2 4 5 0 1 0 0 4 4 1 part570 part16)
private theorem part1604 : Route 2 2 18 1 1 16 1 :=
  (Route.split 2 2 9 9 0 1 1 0 8 8 1 part975 part1603)
private theorem part1605 : Route 2 2 18 0 1 17 2 :=
  (Route.split 2 2 8 10 0 0 0 1 8 9 2 part1522 part10)
private theorem part1606 : Route 2 4 18 1 2 16 3 :=
  (Route.bc (Route.split 2 18 2 2 1 0 1 1 1 2 16 (Route.bc part1604) (Route.bc part1605)))
private theorem part1607 : Route 2 4 18 0 2 17 4 :=
  (Route.bc (Route.split 2 18 2 2 0 0 1 1 2 2 17 (Route.bc part1605) (Route.bc part1605)))
private theorem part1608 : Route 2 8 18 1 4 16 7 :=
  (Route.bc (Route.split 2 18 4 4 1 0 2 2 3 4 16 (Route.bc part1606) (Route.bc part1607)))
private theorem part1609 : Route 4 8 18 2 3 32 14 :=
  (Route.ab (Route.bc (Route.split 8 18 2 2 1 1 16 16 7 7 3 (Route.bc (Route.ab part1608)) (Route.bc (Route.ab part1608)))))
private theorem part1610 : Route 6 8 18 3 2 48 21 :=
  (Route.ab (Route.bc (Route.split 8 18 2 4 1 2 16 32 7 14 2 (Route.bc (Route.ab part1608)) (Route.bc (Route.ab part1609)))))
private theorem part1611 : Route 4 6 10 0 30 0 12 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 0 0 0 0 6 6 30 (Route.bc (Route.ab part1590)) (Route.bc (Route.ab part1590)))))
private theorem part1612 : Route 5 6 10 1 29 1 13 :=
  (Route.ab (Route.bc (Route.split 6 10 2 3 0 1 0 1 6 7 29 (Route.bc (Route.ab part1590)) (Route.bc (Route.ab part650)))))
private theorem part1613 : Route 6 9 10 1 1 29 25 :=
  (Route.bc (Route.split 6 10 4 5 0 1 0 1 12 13 29 (Route.bc (Route.ab part1611)) (Route.bc (Route.ab part1612))))
private theorem part1614 : Route 6 10 18 3 3 48 27 :=
  (Route.split 6 10 9 9 1 2 1 2 25 23 27 (Route.bc part1613) (Route.bc part1072))
private theorem part1615 : Route 6 18 18 6 5 45 48 :=
  (Route.bc (Route.split 6 18 8 10 3 3 2 3 21 27 45 (Route.bc part1610) (Route.bc part1614)))
private theorem part1616 : Route 6 18 34 12 12 89 39 :=
  (Route.split 6 18 16 18 6 6 7 5 41 48 39 (Route.bc part1542) (Route.bc part1615))
private theorem part1617 : Route 3 8 18 1 5 24 11 :=
  (Route.split 3 8 8 10 0 1 0 5 12 12 11 part1550 part799)
private theorem part1618 : Route 3 10 18 2 6 23 13 :=
  (Route.split 3 10 8 10 1 1 3 3 10 13 13 (Route.bc part929) part1091)
private theorem part1619 : Route 3 18 18 3 11 22 24 :=
  (Route.bc (Route.split 3 18 8 10 1 2 5 6 11 13 22 (Route.bc part1617) (Route.bc part1618)))
private theorem part1620 : Route 6 18 18 6 8 45 47 :=
  (Route.ab (Route.bc (Route.split 18 18 3 3 3 3 22 23 24 23 8 (Route.bc (Route.ab part1619)) (Route.bc (Route.ab part1563)))))
private theorem part1621 : Route 6 18 34 12 15 88 39 :=
  (Route.split 6 18 16 18 6 6 7 8 41 47 39 (Route.bc part1542) (Route.bc part1620))
private theorem part1622 : Route 6 18 68 24 27 177 27 :=
  (Route.split 6 18 34 34 12 12 12 15 89 88 27 part1616 part1621)
private theorem part1623 : Route 4 8 16 2 3 28 14 :=
  (Route.ab (Route.bc (Route.split 8 16 2 2 1 1 14 14 7 7 3 (Route.bc (Route.ab part1527)) (Route.bc (Route.ab part1527)))))
private theorem part1624 : Route 6 8 16 3 2 42 21 :=
  (Route.ab (Route.bc (Route.split 8 16 2 4 1 2 14 28 7 14 2 (Route.bc (Route.ab part1527)) (Route.bc (Route.ab part1623)))))
private theorem part1625 : Route 6 10 16 3 3 42 27 :=
  (Route.split 6 10 7 9 1 2 1 2 19 23 27 (Route.bc part1592) (Route.bc part1072))
private theorem part1626 : Route 6 16 18 6 5 48 39 :=
  (Route.split 6 16 8 10 3 3 2 3 21 27 39 (Route.bc part1624) (Route.bc part1625))
private theorem part1627 : Route 4 6 9 2 23 0 10 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 0 0 5 5 23 (Route.bc (Route.ab part1392)) (Route.bc (Route.ab part1392)))))
private theorem part1628 : Route 6 9 9 3 1 22 24 :=
  (Route.bc (Route.split 6 9 4 5 2 1 0 1 10 14 22 (Route.bc (Route.ab part1627)) (Route.bc (Route.ab part1070))))
private theorem part1629 : Route 6 9 18 6 2 44 21 :=
  (Route.split 6 9 9 9 3 3 1 1 22 22 21 part1628 part1628)
private theorem part1630 : Route 4 6 9 0 24 2 12 :=
  (Route.bc (Route.split 4 9 3 3 0 0 12 12 6 6 2 (Route.bc (Route.ab part556)) (Route.bc (Route.ab part556))))
private theorem part1631 : Route 4 6 18 1 49 2 11 :=
  (Route.split 4 6 9 9 1 0 25 24 0 2 11 part1409 part1630)
private theorem part1632 : Route 5 6 18 2 48 2 13 :=
  (Route.split 5 6 9 9 1 1 24 24 1 1 13 part1070 part1070)
private theorem part1633 : Route 6 9 18 3 4 47 24 :=
  (Route.bc (Route.split 6 18 4 5 1 2 2 2 11 13 47 (Route.bc (Route.ab part1631)) (Route.bc (Route.ab part1632))))
private theorem part1634 : Route 6 18 18 9 6 41 45 :=
  (Route.bc (Route.split 6 18 9 9 6 3 2 4 21 24 41 (Route.bc part1629) (Route.bc part1633)))
private theorem part1635 : Route 6 18 34 15 11 80 39 :=
  (Route.split 6 18 16 18 6 9 5 6 39 41 39 (Route.bc part1626) part1634)
private theorem part1636 : Route 6 18 18 6 8 44 48 :=
  (Route.bc (Route.split 6 18 9 9 3 3 4 4 24 24 44 (Route.bc part1633) (Route.bc part1633)))
private theorem part1637 : Route 6 18 34 12 13 83 42 :=
  (Route.split 6 18 16 18 6 6 5 8 39 44 42 (Route.bc part1626) part1636)
private theorem part1638 : Route 6 18 68 27 24 163 27 :=
  (Route.split 6 18 34 34 15 12 11 13 80 83 27 part1635 part1637)
private theorem part1639 : Route 12 18 68 51 0 340 54 :=
  (Route.ab (Route.bc (Route.split 18 68 6 6 24 27 177 163 27 27 0 (Route.bc (Route.ab part1622)) (Route.bc (Route.ab part1638)))))
private theorem part1640 : Route 12 36 68 102 0 289 108 :=
  (Route.bc (Route.split 12 68 18 18 51 51 0 0 54 54 289 (Route.bc part1639) (Route.bc part1639)))
private theorem part1641 : Route 12 68 72 204 0 216 187 :=
  (Route.split 12 68 36 36 102 102 0 0 108 108 187 (Route.bc part1640) (Route.bc part1640))
private theorem part1642 : Route 12 68 138 391 0 414 0 :=
  (Route.split 12 68 66 72 187 204 0 0 198 216 0 (Route.bc part1602) part1641)
private theorem part1643 : Route 5 6 6 0 18 0 15 :=
  (Route.split 5 6 3 3 0 0 9 9 0 0 15 (Route.bc (Route.ab part659)) (Route.bc (Route.ab part659)))
private theorem part1644 : Route 5 6 14 1 39 1 14 :=
  (Route.split 5 6 6 8 0 1 18 21 0 1 14 part1643 part983)
private theorem part1645 : Route 6 6 14 2 3 38 15 :=
  (Route.split 6 6 6 8 0 2 1 2 18 20 15 (Route.bc part1245) part569)
private theorem part1646 : Route 6 11 14 3 4 37 29 :=
  (Route.bc (Route.split 6 14 5 6 1 2 1 3 14 15 37 (Route.bc (Route.ab part1644)) (Route.bc part1645)))
private theorem part1647 : Route 6 14 18 5 5 48 35 :=
  (Route.split 6 14 7 11 2 3 1 4 19 29 35 (Route.bc part1288) (Route.bc part1646))
private theorem part1648 : Route 6 18 32 11 13 80 42 :=
  (Route.split 6 18 14 18 5 6 5 8 35 45 42 (Route.bc part1647) part1620)
private theorem part1649 : Route 3 8 16 1 5 21 11 :=
  (Route.split 3 8 8 8 0 1 0 5 12 9 11 part1550 part493)
private theorem part1650 : Route 3 10 16 2 6 20 13 :=
  (Route.split 3 10 8 8 1 1 3 3 10 10 13 (Route.bc part929) (Route.bc part929))
private theorem part1651 : Route 3 16 18 3 11 24 19 :=
  (Route.split 3 16 8 10 1 2 5 6 11 13 19 (Route.bc part1649) (Route.bc part1650))
private theorem part1652 : Route 6 16 18 7 7 46 38 :=
  (Route.ab (Route.bc (Route.split 16 18 3 3 4 3 22 24 19 19 7 (Route.bc (Route.ab part1475)) (Route.bc (Route.ab part1651)))))
private theorem part1653 : Route 4 6 16 2 44 0 10 :=
  (Route.split 4 6 8 8 1 1 22 22 0 0 10 part1547 part1547)
private theorem part1654 : Route 5 6 8 0 24 0 15 :=
  (Route.split 5 6 4 4 0 0 12 12 0 0 15 (Route.bc (Route.ab part982)) (Route.bc (Route.ab part982)))
private theorem part1655 : Route 5 6 16 1 45 1 14 :=
  (Route.split 5 6 8 8 1 0 21 24 1 0 14 part983 part1654)
private theorem part1656 : Route 6 9 16 3 1 43 24 :=
  (Route.bc (Route.split 6 16 4 5 2 1 0 1 10 14 43 (Route.bc (Route.ab part1653)) (Route.bc (Route.ab part1655))))
private theorem part1657 : Route 6 16 18 7 4 46 39 :=
  (Route.split 6 16 9 9 3 4 1 3 24 22 39 (Route.bc part1656) (Route.bc part1411))
private theorem part1658 : Route 6 18 32 14 11 77 39 :=
  (Route.split 6 18 16 16 7 7 7 4 38 39 39 (Route.bc part1652) (Route.bc part1657))
private theorem part1659 : Route 6 32 36 25 24 81 66 :=
  (Route.split 6 32 18 18 11 14 13 11 42 39 66 (Route.bc part1648) (Route.bc part1658))
private theorem part1660 : Route 6 18 34 13 12 84 40 :=
  (Route.split 6 18 16 18 7 6 4 8 39 45 40 (Route.bc part1657) part1620)
private theorem part1661 : Route 6 34 36 26 24 80 71 :=
  (Route.split 6 34 18 18 13 13 12 12 40 40 71 (Route.bc part1660) (Route.bc part1660))
private theorem part1662 : Route 6 36 66 51 48 137 55 :=
  (Route.split 6 36 32 34 25 26 24 24 66 71 55 (Route.bc part1659) (Route.bc part1661))
private theorem part1663 : Route 6 8 18 2 4 48 22 :=
  (Route.bc (Route.split 6 18 4 4 1 1 2 2 11 11 48 (Route.bc (Route.ab part1631)) (Route.bc (Route.ab part1631))))
private theorem part1664 : Route 6 8 36 5 6 96 19 :=
  (Route.split 6 8 18 18 2 3 4 2 48 48 19 part1663 part1610)
private theorem part1665 : Route 6 16 36 10 12 91 38 :=
  (Route.bc (Route.split 6 36 8 8 5 5 6 6 19 19 91 (Route.bc part1664) (Route.bc part1664)))
private theorem part1666 : Route 6 16 17 6 4 42 42 :=
  (Route.ab (Route.bc (Route.split 16 17 3 3 3 3 21 21 21 21 4 (Route.bc (Route.ab part1434)) (Route.bc (Route.ab part1434)))))
private theorem part1667 : Route 3 4 5 0 10 0 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 5 3 3 0 (Route.bc (Route.ab part242)) (Route.bc (Route.ab part242))))
private theorem part1668 : Route 3 4 10 1 17 1 5 :=
  (Route.split 3 4 5 5 1 0 7 10 1 0 5 part50 part1667)
private theorem part1669 : Route 4 6 10 2 2 16 10 :=
  (Route.bc (Route.split 4 10 3 3 1 1 1 1 5 5 16 (Route.bc (Route.ab part1668)) (Route.bc (Route.ab part1668))))
private theorem part1670 : Route 6 6 10 3 1 24 15 :=
  (Route.ab (Route.bc (Route.split 6 10 2 4 1 2 8 16 5 10 1 (Route.bc (Route.ab part231)) (Route.bc (Route.ab part1669)))))
private theorem part1671 : Route 6 6 19 3 2 50 15 :=
  (Route.split 6 6 9 10 0 3 1 1 26 24 15 part1413 part1670)
private theorem part1672 : Route 5 6 19 2 51 2 13 :=
  (Route.split 5 6 9 10 1 1 24 27 1 1 13 part1070 part1539)
private theorem part1673 : Route 6 10 19 4 4 49 26 :=
  (Route.bc (Route.split 6 19 5 5 2 2 2 2 13 13 49 (Route.bc (Route.ab part1672)) (Route.bc (Route.ab part1672))))
private theorem part1674 : Route 6 16 19 7 6 46 41 :=
  (Route.bc (Route.split 6 19 6 10 3 4 2 4 15 26 46 (Route.bc part1671) (Route.bc part1673)))
private theorem part1675 : Route 6 16 36 13 10 88 35 :=
  (Route.split 6 16 17 19 6 7 4 6 42 46 35 part1666 part1674)
private theorem part1676 : Route 6 32 36 23 22 78 73 :=
  (Route.bc (Route.split 6 36 16 16 10 13 12 10 38 35 78 (Route.bc part1665) (Route.bc part1675)))
private theorem part1677 : Route 4 6 16 2 45 2 9 :=
  (Route.split 4 6 6 10 1 1 16 29 1 1 9 part568 part1591)
private theorem part1678 : Route 6 8 16 4 4 43 18 :=
  (Route.bc (Route.split 6 16 4 4 2 2 2 2 9 9 43 (Route.bc (Route.ab part1677)) (Route.bc (Route.ab part1677))))
private theorem part1679 : Route 6 16 18 7 9 43 40 :=
  (Route.split 6 16 8 10 4 3 4 5 18 25 40 (Route.bc part1678) (Route.bc part1541))
private theorem part1680 : Route 6 18 34 13 17 88 37 :=
  (Route.split 6 18 16 18 7 6 9 8 40 48 37 (Route.bc part1679) (Route.bc part1636))
private theorem part1681 : Route 6 34 36 25 29 76 76 :=
  (Route.split 6 34 18 18 12 13 12 17 39 37 76 (Route.bc part1616) (Route.bc part1680))
private theorem part1682 : Route 6 36 66 48 51 149 53 :=
  (Route.split 6 36 32 34 23 25 22 29 73 76 53 (Route.bc part1676) (Route.bc part1681))
private theorem part1683 : Route 12 36 66 99 0 286 108 :=
  (Route.ab (Route.bc (Route.split 36 66 6 6 51 48 137 149 55 53 0 (Route.bc (Route.ab part1662)) (Route.bc (Route.ab part1682)))))
private theorem part1684 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part6)) part56)
private theorem part1685 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part1684) (Route.bc part1684)))
private theorem part1686 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part1685) (Route.bc part1685))
private theorem part1687 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part737)) (Route.bc (Route.ab part737))))
private theorem part1688 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part1687)) (Route.bc (Route.ab part1687))))
private theorem part1689 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 4 3 1 2 1 (Route.bc (Route.ab part201)) (Route.bc part317))
private theorem part1690 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 0 1 12 7 0 1 3 (Route.bc part1688) (Route.bc part1689))
private theorem part1691 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part1686)) (Route.bc (Route.ab part1690)))))
private theorem part1692 : Route 4 4 8 0 2 14 8 :=
  (Route.split 4 4 4 4 0 0 1 1 7 7 8 part1319 part1319)
private theorem part1693 : Route 4 7 8 1 24 1 13 :=
  (Route.bc (Route.split 4 8 3 4 1 0 10 14 5 8 1 (Route.bc (Route.ab part462)) (Route.bc (Route.ab part1692))))
private theorem part1694 : Route 4 8 12 2 43 21 0 :=
  (Route.split 4 8 5 7 1 1 19 24 8 13 0 (Route.bc part1691) (Route.bc part1693))
private theorem part1695 : Route 2 10 12 0 60 12 0 :=
  (Route.split 2 10 6 6 0 0 30 30 6 6 0 (Route.bc part1590) (Route.bc part1590))
private theorem part1696 : Route 2 4 6 0 14 5 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 7 7 0 0 5 (Route.bc (Route.ab part380)) (Route.bc (Route.ab part380))))
private theorem part1697 : Route 2 6 10 0 32 1 5 :=
  (Route.split 2 6 4 6 0 0 14 18 0 1 5 (Route.bc part1696) part648)
private theorem part1698 : Route 2 6 10 1 27 0 5 :=
  (Route.split 2 6 5 5 0 1 15 12 0 0 5 (Route.bc part734) (Route.bc part291))
private theorem part1699 : Route 2 10 12 1 59 10 0 :=
  (Route.split 2 10 6 6 0 1 32 27 5 5 0 (Route.bc part1697) (Route.bc part1698))
private theorem part1700 : Route 4 10 12 1 59 22 0 :=
  (Route.ab (Route.bc (Route.split 10 12 2 2 0 1 12 10 0 0 59 (Route.bc (Route.ab part1695)) (Route.bc (Route.ab part1699)))))
private theorem part1701 : Route 4 12 18 3 102 0 20 :=
  (Route.split 4 12 8 10 2 1 43 59 0 0 20 (Route.bc part1694) (Route.bc part1700))
private theorem part1702 : Route 8 12 18 6 99 0 40 :=
  (Route.ab (Route.bc (Route.split 12 18 4 4 3 3 0 0 20 20 99 (Route.bc (Route.ab part1701)) (Route.bc (Route.ab part1701)))))
private theorem part1703 : Route 12 16 18 12 0 93 80 :=
  (Route.bc (Route.split 12 18 8 8 6 6 0 0 40 40 93 (Route.bc (Route.ab part1702)) (Route.bc (Route.ab part1702))))
private theorem part1704 : Route 6 11 18 4 4 48 28 :=
  (Route.split 6 11 9 9 2 2 2 2 24 24 28 (Route.bc part1414) (Route.bc part1414))
private theorem part1705 : Route 6 18 20 7 8 51 45 :=
  (Route.split 6 18 9 11 3 4 4 4 23 28 45 (Route.bc part1415) (Route.bc part1704))
private theorem part1706 : Route 6 10 10 3 3 25 26 :=
  (Route.bc (Route.split 6 10 5 5 1 2 1 2 14 12 25 (Route.bc (Route.ab part1539)) (Route.bc (Route.ab part860))))
private theorem part1707 : Route 6 10 18 4 5 49 24 :=
  (Route.split 6 10 8 10 1 3 2 3 23 26 24 (Route.bc part1540) (Route.bc part1706))
private theorem part1708 : Route 2 6 18 1 3 16 5 :=
  (Route.bc (Route.split 2 18 2 4 0 1 1 2 2 3 16 (Route.bc part1605) (Route.bc part1606)))
private theorem part1709 : Route 2 10 18 1 5 16 9 :=
  (Route.bc (Route.split 2 18 4 6 0 1 2 3 4 5 16 (Route.bc part1607) (Route.bc part1708)))
private theorem part1710 : Route 4 6 10 1 1 18 11 :=
  (Route.split 4 6 4 6 0 1 0 1 8 10 11 (Route.bc part1315) part1272)
private theorem part1711 : Route 4 10 12 2 2 22 17 :=
  (Route.split 4 10 6 6 1 1 1 1 11 11 17 (Route.bc part1710) (Route.bc part1710))
private theorem part1712 : Route 4 10 18 3 3 33 16 :=
  (Route.split 4 10 6 12 1 2 1 2 11 22 16 (Route.bc part1710) part1711)
private theorem part1713 : Route 6 10 18 4 2 49 25 :=
  (Route.ab (Route.bc (Route.split 10 18 2 4 1 3 16 33 9 16 2 (Route.bc (Route.ab part1709)) (Route.bc (Route.ab part1712)))))
private theorem part1714 : Route 6 18 20 8 7 49 45 :=
  (Route.split 6 18 10 10 4 4 5 2 24 25 45 (Route.bc part1707) (Route.bc part1713))
private theorem part1715 : Route 12 18 20 15 0 100 90 :=
  (Route.ab (Route.bc (Route.split 18 20 6 6 7 8 51 49 45 45 0 (Route.bc (Route.ab part1705)) (Route.bc (Route.ab part1714)))))
private theorem part1716 : Route 12 18 36 27 0 180 78 :=
  (Route.split 12 18 16 20 12 15 0 0 80 100 78 (Route.bc part1703) part1715)
private theorem part1717 : Route 12 36 36 54 0 153 156 :=
  (Route.bc (Route.split 12 36 18 18 27 27 0 0 78 78 153 (Route.bc part1716) (Route.bc part1716)))
private theorem part1718 : Route 12 36 72 108 0 312 99 :=
  (Route.split 12 36 36 36 54 54 0 0 156 156 99 (Route.bc part1717) (Route.bc part1717))
private theorem part1719 : Route 12 36 138 207 0 598 0 :=
  (Route.split 12 36 66 72 99 108 0 0 286 312 0 part1683 part1718)
private theorem part1720 : Route 12 72 138 414 0 391 0 :=
  (Route.bc (Route.split 12 138 36 36 207 207 0 0 0 0 391 (Route.bc part1719) (Route.bc part1719)))
private theorem part1721 : Route 12 138 140 805 0 0 0 :=
  (Route.split 12 138 68 72 391 414 0 0 0 0 0 (Route.bc part1642) (Route.bc part1720))
theorem route_12_138_140 : Route 12 138 140 805 0 0 0 := part1721
private theorem part1722 : Route 6 9 9 3 1 23 23 :=
  (Route.split 6 9 4 5 1 2 0 1 11 12 23 (Route.bc (Route.ab part1409)) (Route.bc (Route.ab part834)))
private theorem part1723 : Route 6 9 19 4 2 52 22 :=
  (Route.split 6 9 9 10 3 1 1 1 23 29 22 part1722 part1613)
private theorem part1724 : Route 6 9 37 7 6 101 19 :=
  (Route.split 6 9 18 19 3 4 4 2 49 52 19 part1415 part1723)
private theorem part1725 : Route 6 9 71 14 13 192 12 :=
  (Route.split 6 9 34 37 7 7 7 6 91 101 12 part1418 part1724)
private theorem part1726 : Route 6 9 17 2 3 48 24 :=
  (Route.split 6 9 7 10 1 1 2 1 19 29 24 (Route.bc part1407) part1613)
private theorem part1727 : Route 6 9 35 5 7 97 21 :=
  (Route.split 6 9 17 18 2 3 3 4 48 49 21 part1726 part1415)
private theorem part1728 : Route 6 9 72 12 13 198 14 :=
  (Route.split 6 9 35 37 5 7 7 6 97 101 14 part1727 part1724)
private theorem part1729 : Route 6 9 143 26 26 390 0 :=
  (Route.split 6 9 71 72 14 12 13 13 192 198 0 part1725 part1728)
private theorem part1730 : Route 6 18 143 52 52 364 0 :=
  (Route.bc (Route.split 6 143 9 9 26 26 26 26 0 0 364 (Route.bc part1729) (Route.bc part1729)))
private theorem part1731 : Route 6 36 143 104 104 312 0 :=
  (Route.bc (Route.split 6 143 18 18 52 52 52 52 0 0 312 (Route.bc part1730) (Route.bc part1730)))
private theorem part1732 : Route 6 72 143 208 208 208 0 :=
  (Route.bc (Route.split 6 143 36 36 104 104 104 104 0 0 208 (Route.bc part1731) (Route.bc part1731)))
private theorem part1733 : Route 6 143 144 416 416 0 0 :=
  (Route.split 6 143 72 72 208 208 208 208 0 0 0 (Route.bc part1732) (Route.bc part1732))
private theorem part1734 : Route 12 143 144 832 0 0 0 :=
  (Route.ab (Route.bc (Route.split 143 144 6 6 416 416 0 0 0 0 0 (Route.bc (Route.ab part1733)) (Route.bc (Route.ab part1733)))))
theorem route_12_143_144 : Route 12 143 144 832 0 0 0 := part1734
private theorem part1735 : Route 2 6 16 0 3 15 6 :=
  (Route.bc (Route.split 2 16 2 4 0 0 1 2 2 4 15 (Route.bc part1523) (Route.bc part1524)))
private theorem part1736 : Route 2 10 16 0 5 15 10 :=
  (Route.bc (Route.split 2 16 4 6 0 0 2 3 4 6 15 (Route.bc part1524) (Route.bc part1735)))
private theorem part1737 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part2) (Route.bc part2))
private theorem part1738 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part1737) (Route.bc part1737))
private theorem part1739 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part1738)) (Route.bc (Route.ab part646)))))
private theorem part1740 : Route 4 4 5 0 1 9 8 :=
  (Route.split 4 4 2 3 0 0 0 1 4 5 8 (Route.bc (Route.ab part1318)) (Route.bc (Route.ab part1739)))
private theorem part1741 : Route 2 4 5 0 10 0 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 2 2 0 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part1742 : Route 4 4 5 0 0 10 8 :=
  (Route.bc (Route.split 4 5 2 2 0 0 0 0 4 4 10 (Route.bc (Route.ab part1741)) (Route.bc (Route.ab part1741))))
private theorem part1743 : Route 4 4 10 0 1 19 8 :=
  (Route.split 4 4 5 5 0 0 1 0 9 10 8 part1740 part1742)
private theorem part1744 : Route 4 10 10 1 2 18 19 :=
  (Route.bc (Route.split 4 10 4 6 0 1 1 1 8 11 18 (Route.bc part1743) (Route.bc part1710)))
private theorem part1745 : Route 4 10 16 2 3 30 17 :=
  (Route.split 4 10 6 10 1 1 1 2 11 19 17 (Route.bc part1710) (Route.bc part1744))
private theorem part1746 : Route 6 10 16 2 3 45 27 :=
  (Route.ab (Route.bc (Route.split 10 16 2 4 0 2 15 30 10 17 3 (Route.bc (Route.ab part1736)) (Route.bc (Route.ab part1745)))))
private theorem part1747 : Route 6 16 18 5 5 47 42 :=
  (Route.split 6 16 8 10 3 2 2 3 20 27 42 (Route.bc part1530) (Route.bc part1746))
private theorem part1748 : Route 6 18 36 12 13 93 40 :=
  (Route.split 6 18 16 20 5 7 5 8 42 51 40 (Route.bc part1747) part1705)
private theorem part1749 : Route 3 10 18 3 5 24 11 :=
  (Route.split 3 10 8 10 2 1 2 3 10 14 11 (Route.bc part805) (Route.bc part1091))
private theorem part1750 : Route 6 10 18 5 3 47 24 :=
  (Route.ab (Route.bc (Route.split 10 18 3 3 2 3 23 24 13 11 3 (Route.bc (Route.ab part1618)) (Route.bc (Route.ab part1749)))))
private theorem part1751 : Route 6 18 19 8 7 47 44 :=
  (Route.split 6 18 9 10 3 5 4 3 23 24 44 (Route.bc part1415) (Route.bc part1750))
private theorem part1752 : Route 6 18 36 15 11 90 37 :=
  (Route.split 6 18 17 19 7 8 4 7 43 47 37 (Route.bc part1597) part1751)
private theorem part1753 : Route 6 36 36 27 24 77 78 :=
  (Route.split 6 36 18 18 12 15 13 11 40 37 78 (Route.bc part1748) (Route.bc part1752))
private theorem part1754 : Route 6 36 72 54 48 154 51 :=
  (Route.split 6 36 36 36 27 27 24 24 77 77 51 part1753 part1753)
private theorem part1755 : Route 6 36 36 24 26 80 81 :=
  (Route.split 6 36 18 18 12 12 13 13 40 40 81 (Route.bc part1748) (Route.bc part1748))
private theorem part1756 : Route 6 36 72 51 50 157 54 :=
  (Route.split 6 36 36 36 27 24 24 26 77 80 54 part1753 part1755)
private theorem part1757 : Route 6 72 72 105 98 103 105 :=
  (Route.bc (Route.split 6 72 36 36 54 51 48 50 51 54 103 (Route.bc part1754) (Route.bc part1756)))
private theorem part1758 : Route 6 36 72 51 50 159 53 :=
  (Route.split 6 36 36 36 24 27 26 24 81 78 53 (Route.bc part1755) (Route.bc part1753))
private theorem part1759 : Route 6 18 72 27 24 183 25 :=
  (Route.split 6 18 36 36 12 15 13 11 93 90 25 part1748 part1752)
private theorem part1760 : Route 6 10 34 7 6 92 22 :=
  (Route.split 6 10 16 18 2 5 3 3 45 47 22 part1746 part1750)
private theorem part1761 : Route 6 10 10 2 2 27 27 :=
  (Route.ab (Route.bc (Route.split 10 10 3 3 1 1 13 14 14 13 2 (Route.bc (Route.ab part1091)) (Route.bc (Route.ab (Route.bc part1091))))))
private theorem part1762 : Route 6 10 20 4 4 54 25 :=
  (Route.split 6 10 10 10 2 2 2 2 27 27 25 part1761 part1761)
private theorem part1763 : Route 6 10 38 8 6 103 21 :=
  (Route.split 6 10 18 20 4 4 2 4 49 54 21 part1713 part1762)
private theorem part1764 : Route 6 10 72 15 12 195 14 :=
  (Route.split 6 10 34 38 7 8 6 6 92 103 14 part1760 part1763)
private theorem part1765 : Route 6 19 72 27 25 183 28 :=
  (Route.bc (Route.split 6 72 9 10 12 15 13 12 14 14 183 (Route.bc part1728) (Route.bc part1764)))
private theorem part1766 : Route 6 37 72 54 49 156 53 :=
  (Route.bc (Route.split 6 72 18 19 27 27 24 25 25 28 156 (Route.bc part1759) (Route.bc part1765)))
private theorem part1767 : Route 6 72 73 105 99 106 105 :=
  (Route.split 6 72 36 37 51 54 50 49 53 53 105 (Route.bc part1758) (Route.bc part1766))
private theorem part1768 : Route 6 72 145 210 197 209 0 :=
  (Route.split 6 72 72 73 105 105 98 99 103 106 0 part1757 part1767)
private theorem part1769 : Route 3 18 36 6 22 46 20 :=
  (Route.split 3 18 18 18 3 3 11 11 23 23 20 part1563 part1563)
private theorem part1770 : Route 3 36 36 12 44 40 40 :=
  (Route.split 3 36 18 18 6 6 22 22 20 20 40 (Route.bc part1769) (Route.bc part1769))
private theorem part1771 : Route 3 12 18 3 9 23 14 :=
  (Route.split 3 12 8 10 2 1 2 7 10 13 14 (Route.bc part691) (Route.bc part1561))
private theorem part1772 : Route 3 18 20 5 11 24 21 :=
  (Route.split 3 18 8 12 2 3 2 9 10 14 21 (Route.bc part1460) (Route.bc part1771))
private theorem part1773 : Route 3 18 36 9 21 43 17 :=
  (Route.split 3 18 16 20 4 5 10 11 19 24 17 (Route.bc part1475) part1772)
private theorem part1774 : Route 3 36 36 15 43 37 37 :=
  (Route.split 3 36 18 18 9 6 21 22 17 20 37 (Route.bc part1773) (Route.bc part1769))
private theorem part1775 : Route 3 36 72 27 87 77 25 :=
  (Route.split 3 36 36 36 12 15 44 43 40 37 25 part1770 part1774)
private theorem part1776 : Route 6 36 72 54 60 154 50 :=
  (Route.ab (Route.bc (Route.split 36 72 3 3 27 27 77 77 25 25 60 (Route.bc (Route.ab part1775)) (Route.bc (Route.ab part1775)))))
private theorem part1777 : Route 6 72 72 105 110 103 104 :=
  (Route.bc (Route.split 6 72 36 36 54 51 60 50 50 54 103 (Route.bc part1776) (Route.bc part1756)))
private theorem part1778 : Route 3 18 37 7 19 47 19 :=
  (Route.split 3 18 18 19 3 4 5 14 24 23 19 (Route.bc part1464) part1509)
private theorem part1779 : Route 3 18 73 13 41 93 13 :=
  (Route.split 3 18 36 37 6 7 22 19 46 47 13 part1769 part1778)
private theorem part1780 : Route 3 36 73 26 82 80 26 :=
  (Route.bc (Route.split 3 73 18 18 13 13 41 41 13 13 80 (Route.bc part1779) (Route.bc part1779)))
private theorem part1781 : Route 3 72 73 52 164 54 52 :=
  (Route.bc (Route.split 3 73 36 36 26 26 82 82 26 26 54 (Route.bc part1780) (Route.bc part1780)))
private theorem part1782 : Route 3 16 18 4 4 22 20 :=
  (Route.bc (Route.split 3 18 8 8 2 2 2 2 10 10 22 (Route.bc part1460) (Route.bc part1460)))
private theorem part1783 : Route 3 18 35 8 18 43 18 :=
  (Route.split 3 18 16 19 4 4 4 14 20 23 18 (Route.bc part1782) part1509)
private theorem part1784 : Route 3 17 18 2 14 24 22 :=
  (Route.split 3 17 8 10 0 2 4 10 12 12 22 (Route.bc part1433) (Route.bc part1092))
private theorem part1785 : Route 3 18 35 5 19 46 21 :=
  (Route.split 3 18 17 18 2 3 14 5 22 24 21 (Route.bc part1784) (Route.bc part1464))
private theorem part1786 : Route 3 35 36 13 37 39 38 :=
  (Route.split 3 35 18 18 8 5 18 19 18 21 38 (Route.bc part1783) (Route.bc part1785))
private theorem part1787 : Route 3 5 9 1 4 11 6 :=
  (Route.split 3 5 4 5 0 1 1 3 6 5 6 (Route.bc part682) part133)
private theorem part1788 : Route 3 9 9 1 6 11 12 :=
  (Route.bc (Route.split 3 9 4 5 0 1 2 4 6 6 11 (Route.bc part556) (Route.bc part1787)))
private theorem part1789 : Route 3 6 9 0 6 12 8 :=
  (Route.bc (Route.split 3 9 2 4 0 0 1 5 3 5 12 (Route.bc (Route.ab part555)) (Route.bc part635)))
private theorem part1790 : Route 3 9 10 0 8 14 12 :=
  (Route.split 3 9 4 6 0 0 2 6 6 8 12 (Route.bc part556) (Route.bc part1789))
private theorem part1791 : Route 3 9 19 1 14 26 11 :=
  (Route.split 3 9 9 10 1 0 6 8 12 14 11 (Route.bc part1788) part1790)
private theorem part1792 : Route 3 6 9 3 0 10 6 :=
  (Route.bc (Route.split 3 9 2 4 1 2 0 0 2 4 10 (Route.bc (Route.ab part910)) (Route.bc part911)))
private theorem part1793 : Route 3 6 19 3 2 24 6 :=
  (Route.split 3 6 9 10 3 0 0 2 10 14 6 part1792 part1090)
private theorem part1794 : Route 3 10 19 3 4 24 12 :=
  (Route.bc (Route.split 3 19 4 6 0 3 2 2 6 6 24 (Route.bc part1449) (Route.bc part1793)))
private theorem part1795 : Route 3 19 19 4 18 23 23 :=
  (Route.split 3 19 9 10 1 3 14 4 11 12 23 (Route.bc part1791) (Route.bc part1794))
private theorem part1796 : Route 3 19 35 7 25 44 20 :=
  (Route.split 3 19 16 19 3 4 7 18 21 23 20 (Route.bc part1454) part1795)
private theorem part1797 : Route 3 35 37 12 44 41 39 :=
  (Route.split 3 35 18 19 5 7 19 25 21 20 39 (Route.bc part1785) (Route.bc part1796))
private theorem part1798 : Route 3 35 73 25 81 80 26 :=
  (Route.split 3 35 36 37 13 12 37 44 39 41 26 part1786 part1797)
private theorem part1799 : Route 3 36 37 14 38 40 38 :=
  (Route.bc (Route.split 3 37 18 18 7 7 19 19 19 19 40 (Route.bc part1778) (Route.bc part1778)))
private theorem part1800 : Route 3 18 19 3 8 24 24 :=
  (Route.bc (Route.split 3 19 8 10 0 3 4 4 12 12 24 (Route.bc part1453) (Route.bc part1794)))
private theorem part1801 : Route 3 5 9 0 7 12 6 :=
  (Route.split 3 5 4 5 0 0 2 5 6 6 6 (Route.bc part114) part873)
private theorem part1802 : Route 3 9 9 0 9 12 12 :=
  (Route.split 3 9 4 5 0 0 2 7 6 6 12 (Route.bc part556) (Route.bc part1801))
private theorem part1803 : Route 3 9 10 0 5 15 12 :=
  (Route.split 3 9 4 6 0 0 2 3 6 9 12 (Route.bc part556) (Route.bc part557))
private theorem part1804 : Route 3 9 19 0 14 27 12 :=
  (Route.split 3 9 9 10 0 0 9 5 12 15 12 part1802 part1803)
private theorem part1805 : Route 3 19 19 3 18 24 24 :=
  (Route.split 3 19 9 10 0 3 14 4 12 12 24 (Route.bc part1804) (Route.bc part1794))
private theorem part1806 : Route 3 19 37 6 26 48 21 :=
  (Route.split 3 19 18 19 3 3 8 18 24 24 21 (Route.bc part1800) part1805)
private theorem part1807 : Route 3 37 37 13 45 40 41 :=
  (Route.split 3 37 18 19 7 6 19 26 19 21 41 (Route.bc part1778) (Route.bc part1806))
private theorem part1808 : Route 3 37 73 27 83 78 27 :=
  (Route.split 3 37 36 37 14 13 38 45 38 40 27 (Route.bc part1799) part1807)
private theorem part1809 : Route 3 72 73 52 164 53 53 :=
  (Route.bc (Route.split 3 73 35 37 25 27 81 83 26 27 53 (Route.bc part1798) (Route.bc part1808)))
private theorem part1810 : Route 6 72 73 104 112 107 105 :=
  (Route.ab (Route.bc (Route.split 72 73 3 3 52 52 54 53 52 53 112 (Route.bc (Route.ab part1781)) (Route.bc (Route.ab part1809)))))
private theorem part1811 : Route 6 72 145 209 222 210 0 :=
  (Route.split 6 72 72 73 105 104 110 112 103 107 0 part1777 part1810)
private theorem part1812 : Route 6 144 145 419 419 0 0 :=
  (Route.bc (Route.split 6 145 72 72 210 209 197 222 0 0 0 (Route.bc part1768) (Route.bc part1811)))
private theorem part1813 : Route 12 144 145 838 0 0 0 :=
  (Route.ab (Route.bc (Route.split 144 145 6 6 419 419 0 0 0 0 0 (Route.bc (Route.ab part1812)) (Route.bc (Route.ab part1812)))))
theorem route_12_144_145 : Route 12 144 145 838 0 0 0 := part1813

end RectangularH3.SplitRoute26
