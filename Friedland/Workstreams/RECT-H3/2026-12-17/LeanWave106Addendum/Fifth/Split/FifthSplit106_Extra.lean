import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 0 (Route.ab (Route.bc part0)) (Route.bc part0))
private theorem part2 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part3 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part4 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part3))
private theorem part5 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part6 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part5)
private theorem part7 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part8 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part6)) (Route.bc part7))
private theorem part9 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part8))))
private theorem part10 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part3) (Route.bc part3))
private theorem part11 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part12 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part11)
private theorem part13 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part12) (Route.bc part1))
private theorem part14 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 0 1 0 0 1 0 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part13)))
private theorem part15 : Route 2 2 3 1 0 2 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 1 1 (Route.bc (Route.ab part5)) part14)
private theorem part16 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part7) (Route.bc part15))
private theorem part17 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part16))))
private theorem part18 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part9 part17)
private theorem part19 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part20 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part21 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 0 1 part19 part20)
private theorem part22 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 0 0 1 1 (Route.bc (Route.ab part2)) (Route.bc part21)))
private theorem part23 : Route 2 2 3 0 2 3 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 1 2 1 0 2 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part3)))))
private theorem part24 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part23)))
private theorem part25 : Route 3 3 4 0 2 4 5 :=
  (Route.split 3 3 2 2 0 0 1 1 2 2 5 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24)))
private theorem part26 : Route 3 3 7 0 3 7 5 :=
  (Route.split 3 3 3 4 0 0 1 2 3 4 5 part9 part25)
private theorem part27 : Route 3 6 7 1 5 6 9 :=
  (Route.bc (Route.split 3 7 3 3 1 0 2 3 4 5 6 (Route.bc part18) (Route.bc part26)))
private theorem part28 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4)))))
private theorem part29 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part8)))
private theorem part30 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 2 4 0 0 0 1 4 7 3 (Route.bc (Route.ab part28)) part29)
private theorem part31 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part32 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part31))
private theorem part33 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part32)))))
private theorem part34 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))
private theorem part35 : Route 3 4 6 1 1 10 3 :=
  (Route.split 3 4 3 3 0 1 0 1 6 4 3 (Route.bc part34) (Route.bc part17))
private theorem part36 : Route 3 6 7 1 2 6 10 :=
  (Route.split 3 6 3 4 0 1 1 1 3 3 10 (Route.bc part30) (Route.bc part35))
private theorem part37 : Route 3 7 12 2 7 19 5 :=
  (Route.split 3 7 6 6 1 1 5 2 9 10 5 (Route.bc part27) (Route.bc part36))
private theorem part38 : Route 3 6 8 2 2 6 9 :=
  (Route.split 3 6 4 4 1 1 1 1 3 3 9 (Route.bc part35) (Route.bc part35))
private theorem part39 : Route 3 3 6 0 2 10 3 :=
  (Route.split 3 3 3 3 0 0 1 1 5 5 3 (Route.bc part9) (Route.bc part9))
private theorem part40 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part5)) (Route.ab part14))
private theorem part41 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part3)) (Route.bc part40))
private theorem part42 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 1 0 3 6 1 0 1 part41 part33)
private theorem part43 : Route 3 5 6 1 3 9 4 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 2 1 3 9 (Route.bc (Route.ab part42)) (Route.bc part39)))
private theorem part44 : Route 3 6 8 1 5 7 9 :=
  (Route.split 3 6 3 5 0 1 2 3 3 4 9 (Route.bc part39) (Route.bc part43))
private theorem part45 : Route 3 8 12 3 7 18 5 :=
  (Route.split 3 8 6 6 2 1 2 5 9 9 5 (Route.bc part38) (Route.bc part44))
private theorem part46 : Route 3 12 15 5 14 10 16 :=
  (Route.split 3 12 7 8 2 3 7 7 5 5 16 (Route.bc part37) (Route.bc part45))
private theorem part47 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part7) (Route.bc part7))
private theorem part48 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part8 part47)
private theorem part49 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab (Route.bc part4))))))
private theorem part50 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part8)))
private theorem part51 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31))))
private theorem part52 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part51)) (Route.bc part40))
private theorem part53 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 1 0 1 0 1 3 5 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part47)))
private theorem part54 : Route 3 4 7 1 4 8 4 :=
  (Route.split 3 4 3 4 0 1 3 1 3 5 4 (Route.bc part50) (Route.bc part53))
private theorem part55 : Route 3 6 7 1 5 8 7 :=
  (Route.bc (Route.split 3 7 2 4 0 1 1 4 3 4 8 (Route.bc (Route.ab part48)) (Route.bc part54)))
private theorem part56 : Route 3 7 12 2 10 14 7 :=
  (Route.split 3 7 6 6 1 1 5 5 7 7 7 (Route.bc part55) (Route.bc part55))
private theorem part57 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part19)) part1)
private theorem part58 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part57) (Route.bc part2)))
private theorem part59 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part58)) (Route.bc part7))
private theorem part60 : Route 2 3 6 0 8 1 3 :=
  (Route.split 2 3 3 3 0 0 3 5 1 0 3 part8 part59)
private theorem part61 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part7) part47)
private theorem part62 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part49 part33)
private theorem part63 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 0 2 3 9 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part61))))
private theorem part64 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part61)) (Route.bc part63))
private theorem part65 : Route 3 6 8 0 3 12 8 :=
  (Route.split 3 6 2 6 0 0 1 2 3 9 8 (Route.bc (Route.ab part60)) (Route.bc part64))
private theorem part66 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part47)) part53)
private theorem part67 : Route 3 6 8 2 2 10 6 :=
  (Route.split 3 6 4 4 1 1 1 1 5 5 6 (Route.bc part66) (Route.bc part66))
private theorem part68 : Route 3 8 12 2 5 14 10 :=
  (Route.split 3 8 6 6 0 2 3 2 8 6 10 (Route.bc part65) (Route.bc part67))
private theorem part69 : Route 3 12 15 4 15 17 12 :=
  (Route.split 3 12 7 8 2 2 10 5 7 10 12 (Route.bc part56) (Route.bc part68))
private theorem part70 : Route 6 12 15 9 10 27 28 :=
  (Route.ab (Route.bc (Route.split 12 15 3 3 5 4 10 17 16 12 10 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part69)))))
private theorem part71 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part0 part12)
private theorem part72 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part71)))
private theorem part73 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part72)) (Route.bc part7))
private theorem part74 : Route 2 3 6 1 8 0 2 :=
  (Route.split 2 3 3 3 1 0 3 5 0 0 2 part73 part59)
private theorem part75 : Route 3 4 6 1 2 8 4 :=
  (Route.bc (Route.split 3 6 2 2 1 0 0 2 2 2 8 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part62))))
private theorem part76 : Route 3 6 8 1 4 9 8 :=
  (Route.split 3 6 4 4 0 1 2 2 5 4 8 (Route.bc part63) (Route.bc part75))
private theorem part77 : Route 6 6 8 2 3 18 16 :=
  (Route.ab (Route.bc (Route.split 6 8 3 3 1 1 9 9 8 8 3 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part76)))))
private theorem part78 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 1 0 0 1 2 (Route.bc (Route.ab (Route.bc part5))) (Route.bc (Route.ab part5)))
private theorem part79 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part5)) part78)
private theorem part80 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 4 1 0 2 2 (Route.bc (Route.ab part51)) (Route.bc part79))
private theorem part81 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part80)) (Route.bc part53))
private theorem part82 : Route 3 6 8 2 4 9 6 :=
  (Route.split 3 6 4 4 1 1 1 3 5 4 6 (Route.bc part66) (Route.bc part81))
private theorem part83 : Route 6 6 8 3 3 16 15 :=
  (Route.ab (Route.bc (Route.split 6 8 3 3 2 1 9 7 6 9 3 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part44)))))
private theorem part84 : Route 6 6 16 5 6 34 13 :=
  (Route.split 6 6 8 8 2 3 3 3 18 16 13 part77 part83)
private theorem part85 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6))))
private theorem part86 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part79 part85)
private theorem part87 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part86) (Route.bc part86)))
private theorem part88 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part79 part15)
private theorem part89 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part86) (Route.bc part88)))
private theorem part90 : Route 2 6 8 1 4 7 4 :=
  (Route.split 2 6 4 4 0 1 2 2 4 3 4 (Route.bc part87) (Route.bc part89))
private theorem part91 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part79)))
private theorem part92 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part93 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 1 0 1 2 0 part1 part92)
private theorem part94 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part93))))
private theorem part95 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part5 part13)
private theorem part96 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 0 1 6 3 0 0 0 (Route.bc part94) (Route.bc part95))
private theorem part97 : Route 1 2 2 0 0 0 2 :=
  (Route.bc (Route.split 1 2 1 1 0 0 0 0 1 1 0 (Route.bc part20) (Route.bc part20)))
private theorem part98 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part97)) part7)
private theorem part99 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part98)))
private theorem part100 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part99)))))
private theorem part101 : Route 3 4 6 1 13 1 3 :=
  (Route.split 3 4 2 4 0 1 4 9 1 0 3 (Route.bc (Route.ab part91)) part100)
private theorem part102 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part78) (Route.bc (Route.ab part14)))
private theorem part103 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part102)))
private theorem part104 : Route 2 4 6 1 13 0 2 :=
  (Route.split 2 4 2 4 0 1 5 8 0 0 2 (Route.bc (Route.ab part98)) part103)
private theorem part105 : Route 4 5 6 2 1 12 5 :=
  (Route.bc (Route.split 4 6 2 3 1 1 0 1 2 3 12 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part101))))
private theorem part106 : Route 4 6 8 3 2 8 11 :=
  (Route.split 4 6 3 5 1 2 1 1 3 5 11 (Route.bc (Route.ab part101)) (Route.bc part105))
private theorem part107 : Route 6 6 8 4 1 15 15 :=
  (Route.ab (Route.bc (Route.split 6 8 2 4 1 3 7 8 4 11 1 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part106)))))
private theorem part108 : Route 2 2 6 0 5 7 0 :=
  (Route.split 2 2 3 3 0 0 2 3 4 3 0 part51 part7)
private theorem part109 : Route 2 4 6 0 10 7 0 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 0 0 7 (Route.bc part108) (Route.bc part108)))
private theorem part110 : Route 2 6 8 0 20 0 7 :=
  (Route.split 2 6 4 4 0 0 10 10 0 0 7 (Route.bc part109) (Route.bc part109))
private theorem part111 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part78) (Route.bc part78))
private theorem part112 : Route 2 2 6 0 3 6 1 :=
  (Route.split 2 2 2 4 0 0 1 2 2 4 1 (Route.bc part78) part111)
private theorem part113 : Route 1 1 6 0 3 3 0 :=
  (Route.split 1 1 3 3 0 0 2 1 1 2 0 (Route.ab part2) part2)
private theorem part114 : Route 1 2 6 0 6 3 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 3 3 0 0 3 (Route.bc part113) (Route.bc part113)))
private theorem part115 : Route 2 2 6 0 6 6 0 :=
  (Route.bc (Route.split 2 6 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part114))))
private theorem part116 : Route 2 4 6 0 9 6 1 :=
  (Route.bc (Route.split 2 6 2 2 0 0 3 6 1 0 6 (Route.bc part112) (Route.bc part115)))
private theorem part117 : Route 4 4 6 0 9 12 2 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 0 6 6 1 1 9 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part116)))))
private theorem part118 : Route 2 4 6 0 12 6 0 :=
  (Route.split 2 4 3 3 0 0 6 6 3 3 0 (Route.bc part47) (Route.bc part47))
private theorem part119 : Route 2 2 6 1 4 4 0 :=
  (Route.split 2 2 2 4 0 1 1 3 2 2 0 (Route.bc part78) (Route.ab part102))
private theorem part120 : Route 2 4 6 1 11 4 0 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 7 0 0 4 (Route.bc part119) (Route.bc (Route.ab part108))))
private theorem part121 : Route 4 4 6 1 10 11 0 :=
  (Route.bc (Route.split 4 6 2 2 0 1 6 4 0 0 11 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part120))))
private theorem part122 : Route 4 6 8 1 19 2 11 :=
  (Route.split 4 6 4 4 0 1 9 10 2 0 11 (Route.bc part117) (Route.bc part121))
private theorem part123 : Route 6 6 8 1 2 19 18 :=
  (Route.bc (Route.split 6 8 2 4 0 1 0 2 7 11 19 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part122))))
private theorem part124 : Route 6 6 16 5 3 34 14 :=
  (Route.split 6 6 8 8 4 1 1 2 15 19 14 part107 part123)
private theorem part125 : Route 6 12 16 10 9 29 27 :=
  (Route.bc (Route.split 6 16 6 6 5 5 6 3 13 14 29 (Route.bc part84) (Route.bc part124)))
private theorem part126 : Route 6 12 31 19 19 56 18 :=
  (Route.split 6 12 15 16 9 10 10 9 27 29 18 part70 part125)
private theorem part127 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 1 0 0 1 6 (Route.bc (Route.ab (Route.bc part32))) (Route.bc (Route.ab part32)))))
private theorem part128 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part127)))
private theorem part129 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part33)))
private theorem part130 : Route 3 3 6 0 1 5 6 :=
  (Route.split 3 3 3 3 0 0 1 0 2 3 6 part128 part129)
private theorem part131 : Route 3 6 6 0 2 5 12 :=
  (Route.bc (Route.split 3 6 3 3 0 0 1 1 6 6 5 (Route.bc part130) (Route.bc part130)))
private theorem part132 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part6) (Route.bc part6))
private theorem part133 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part52))))
private theorem part134 : Route 3 3 7 1 4 11 1 :=
  (Route.split 3 3 3 4 0 1 1 3 6 5 1 (Route.bc part128) part133)
private theorem part135 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part9) part29)
private theorem part136 : Route 3 6 7 1 6 11 4 :=
  (Route.bc (Route.split 3 7 3 3 1 0 4 2 1 3 11 (Route.bc part134) (Route.bc part135)))
private theorem part137 : Route 3 6 13 1 8 23 4 :=
  (Route.split 3 6 6 7 0 1 2 6 12 11 4 (Route.bc part131) part136)
private theorem part138 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part8 part73)
private theorem part139 : Route 2 3 13 1 15 2 2 :=
  (Route.split 2 3 6 7 1 0 6 9 1 1 2 part138 part48)
private theorem part140 : Route 3 4 13 2 4 14 4 :=
  (Route.bc (Route.split 3 13 2 2 1 1 2 2 2 2 14 (Route.bc (Route.ab part139)) (Route.bc (Route.ab part139))))
private theorem part141 : Route 3 6 13 3 6 13 6 :=
  (Route.bc (Route.split 3 13 2 4 1 2 2 4 2 4 13 (Route.bc (Route.ab part139)) (Route.bc part140)))
private theorem part142 : Route 6 6 13 4 5 36 10 :=
  (Route.ab (Route.bc (Route.split 6 13 3 3 1 3 23 13 4 6 5 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part141)))))
private theorem part143 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part7) part73)
private theorem part144 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part7) part8)
private theorem part145 : Route 2 5 6 1 12 5 0 :=
  (Route.split 2 5 3 3 1 0 6 6 2 3 0 (Route.bc part143) (Route.bc part144))
private theorem part146 : Route 2 6 9 1 21 1 5 :=
  (Route.split 2 6 4 5 0 1 9 12 1 0 5 (Route.bc part116) (Route.bc part145))
private theorem part147 : Route 4 6 9 2 20 2 10 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 1 1 5 5 20 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part146)))))
private theorem part148 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part49))))
private theorem part149 : Route 3 3 6 0 6 8 2 :=
  (Route.split 3 3 3 3 0 0 3 3 4 4 2 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part148)))
private theorem part150 : Route 3 3 6 0 8 8 1 :=
  (Route.split 3 3 3 3 0 0 3 5 5 3 1 (Route.bc (Route.ab part9)) (Route.bc (Route.ab (Route.bc part9))))
private theorem part151 : Route 3 6 6 0 16 2 8 :=
  (Route.split 3 6 3 3 0 0 8 8 1 1 8 (Route.bc part150) (Route.bc part150))
private theorem part152 : Route 3 6 9 0 22 4 8 :=
  (Route.split 3 6 3 6 0 0 6 16 2 2 8 (Route.bc part149) part151)
private theorem part153 : Route 3 6 6 0 2 6 11 :=
  (Route.split 3 6 3 3 0 0 1 1 3 3 11 (Route.bc part30) (Route.bc part30))
private theorem part154 : Route 3 6 9 0 3 9 11 :=
  (Route.split 3 6 3 6 0 0 1 2 3 6 11 (Route.bc part30) part153)
private theorem part155 : Route 2 3 9 1 12 0 2 :=
  (Route.split 2 3 4 5 0 1 6 6 0 0 2 part47 part143)
private theorem part156 : Route 3 4 9 2 0 11 4 :=
  (Route.bc (Route.split 3 9 2 2 1 1 0 0 2 2 11 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part155))))
private theorem part157 : Route 3 6 9 3 0 10 6 :=
  (Route.bc (Route.split 3 9 2 4 1 2 0 0 2 4 10 (Route.bc (Route.ab part155)) (Route.bc part156)))
private theorem part158 : Route 6 6 9 3 0 19 17 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 0 3 9 10 11 6 0 (Route.bc (Route.ab part154)) (Route.bc (Route.ab part157)))))
private theorem part159 : Route 6 9 9 3 4 19 25 :=
  (Route.bc (Route.split 6 9 3 6 0 3 4 0 8 17 19 (Route.bc (Route.ab part152)) (Route.bc part158)))
private theorem part160 : Route 6 9 13 5 6 35 17 :=
  (Route.split 6 9 4 9 2 3 2 4 10 25 17 (Route.bc (Route.ab part147)) (Route.bc part159))
private theorem part161 : Route 6 13 15 9 11 27 31 :=
  (Route.split 6 13 6 9 4 5 5 6 10 17 31 (Route.bc part142) (Route.bc part160))
private theorem part162 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8)))
private theorem part163 : Route 3 4 6 1 9 7 1 :=
  (Route.split 3 4 3 3 0 1 6 3 3 4 1 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part17)))
private theorem part164 : Route 2 2 6 1 3 5 0 :=
  (Route.split 2 2 2 4 0 1 1 2 2 3 0 (Route.bc part78) part102)
private theorem part165 : Route 2 4 6 1 9 5 0 :=
  (Route.bc (Route.split 2 6 2 2 1 0 3 6 0 0 5 (Route.bc part164) (Route.bc part115)))
private theorem part166 : Route 4 4 6 1 9 12 0 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 7 5 0 0 9 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part165)))))
private theorem part167 : Route 4 6 7 2 19 1 8 :=
  (Route.split 4 6 3 4 1 1 7 12 1 0 8 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part166)))
private theorem part168 : Route 6 7 8 4 2 16 17 :=
  (Route.split 6 7 4 4 2 2 1 1 8 8 17 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part167)))
private theorem part169 : Route 6 8 13 5 4 35 15 :=
  (Route.split 6 8 6 7 1 4 2 2 18 17 15 (Route.bc part123) (Route.bc part168))
private theorem part170 : Route 1 3 4 0 5 0 2 :=
  (Route.split 1 3 2 2 0 0 3 2 0 0 2 (Route.bc part58) (Route.bc part3))
private theorem part171 : Route 3 3 4 0 2 5 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 0 2 2 2 5 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part80))))
private theorem part172 : Route 3 4 7 1 3 9 4 :=
  (Route.split 3 4 3 4 0 1 2 1 4 5 4 (Route.bc part171) (Route.bc part53))
private theorem part173 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 2 4 1 0 1 (Route.bc part22) (Route.bc part31))
private theorem part174 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part47))))
private theorem part175 : Route 2 2 3 1 2 2 0 :=
  (Route.bc (Route.split 2 3 1 1 1 0 0 2 0 0 2 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part58))))
private theorem part176 : Route 2 3 4 1 5 0 2 :=
  (Route.split 2 3 2 2 1 0 2 3 0 0 2 (Route.bc part175) (Route.bc part7))
private theorem part177 : Route 3 4 4 1 0 5 5 :=
  (Route.split 3 4 2 2 1 0 0 0 2 3 5 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part47)))
private theorem part178 : Route 3 4 7 1 1 9 5 :=
  (Route.split 3 4 3 4 0 1 1 0 4 5 5 (Route.bc part174) part177)
private theorem part179 : Route 3 7 8 2 4 9 8 :=
  (Route.split 3 7 4 4 1 1 3 1 4 5 8 (Route.bc part172) (Route.bc part178))
private theorem part180 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part33 part52)
private theorem part181 : Route 3 5 7 1 3 11 4 :=
  (Route.bc (Route.split 3 7 2 3 1 0 1 2 1 3 11 (Route.bc (Route.ab part180)) (Route.bc part135)))
private theorem part182 : Route 3 7 8 1 5 7 11 :=
  (Route.split 3 7 3 5 0 1 2 3 3 4 11 (Route.bc part135) (Route.bc part181))
private theorem part183 : Route 6 7 8 3 3 16 19 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 2 1 9 7 8 11 3 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part182)))))
private theorem part184 : Route 6 8 13 6 6 34 13 :=
  (Route.split 6 8 6 7 3 3 3 3 15 19 13 (Route.bc part83) (Route.bc part183))
private theorem part185 : Route 6 13 16 11 10 28 29 :=
  (Route.split 6 13 8 8 5 6 4 6 15 13 29 (Route.bc part169) (Route.bc part184))
private theorem part186 : Route 6 13 31 20 21 55 20 :=
  (Route.split 6 13 15 16 9 11 11 10 27 28 20 part161 part185)
private theorem part187 : Route 6 25 31 39 40 36 38 :=
  (Route.bc (Route.split 6 31 12 13 19 20 19 21 18 20 36 (Route.bc part126) (Route.bc part186)))
private theorem part188 : Route 3 3 7 0 1 13 3 :=
  (Route.split 3 3 3 4 0 0 0 1 6 7 3 (Route.bc part129) part29)
private theorem part189 : Route 3 3 7 0 1 6 6 :=
  (Route.split 3 3 3 4 0 0 1 0 2 4 6 part128 part34)
private theorem part190 : Route 3 6 7 0 19 1 9 :=
  (Route.bc (Route.split 3 7 3 3 0 0 13 6 3 6 1 (Route.bc (Route.ab part188)) (Route.bc (Route.ab part189))))
private theorem part191 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part85) part8)
private theorem part192 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part6)) (Route.bc part15))
private theorem part193 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part85) part192)
private theorem part194 : Route 2 3 10 1 3 7 2 :=
  (Route.split 2 3 5 5 0 1 3 0 3 4 2 part191 part193)
private theorem part195 : Route 2 3 4 0 6 4 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part132)))))
private theorem part196 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part52)))
private theorem part197 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 1 4 0 1 2 5 0 1 5 (Route.bc (Route.ab part132)) part196)
private theorem part198 : Route 3 4 10 2 14 2 4 :=
  (Route.split 3 4 5 5 1 1 7 7 1 1 4 part197 part197)
private theorem part199 : Route 3 6 10 3 21 1 6 :=
  (Route.bc (Route.split 3 10 2 4 1 2 7 14 2 4 1 (Route.bc (Route.ab part194)) (Route.bc part198)))
private theorem part200 : Route 3 6 17 3 40 2 6 :=
  (Route.split 3 6 7 10 0 3 19 21 1 1 6 part190 part199)
private theorem part201 : Route 6 6 17 6 4 37 12 :=
  (Route.bc (Route.split 6 17 3 3 3 3 2 2 6 6 37 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part200))))
private theorem part202 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part47 part144)
private theorem part203 : Route 3 4 5 0 1 7 6 :=
  (Route.split 3 4 2 3 0 0 0 1 3 4 6 (Route.bc (Route.ab part47)) (Route.bc part174))
private theorem part204 : Route 3 4 9 1 2 11 5 :=
  (Route.split 3 4 4 5 1 0 1 1 4 7 5 part53 part203)
private theorem part205 : Route 3 6 9 1 3 11 8 :=
  (Route.bc (Route.split 3 9 2 4 0 1 1 2 3 5 11 (Route.bc (Route.ab part202)) (Route.bc part204)))
private theorem part206 : Route 2 3 6 0 10 0 3 :=
  (Route.split 2 3 3 3 0 0 5 5 0 0 3 part59 part59)
private theorem part207 : Route 3 4 6 1 1 9 4 :=
  (Route.bc (Route.split 3 6 2 2 1 0 1 0 1 3 9 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part206))))
private theorem part208 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part59)) part9)
private theorem part209 : Route 3 5 6 0 2 10 6 :=
  (Route.split 3 5 3 3 0 0 1 1 5 5 6 (Route.bc part208) (Route.bc part208))
private theorem part210 : Route 3 6 9 1 3 10 9 :=
  (Route.split 3 6 4 5 1 0 1 2 4 6 9 (Route.bc part207) (Route.bc part209))
private theorem part211 : Route 6 6 9 2 2 21 17 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 1 1 11 10 8 9 2 (Route.bc (Route.ab part205)) (Route.bc (Route.ab part210)))))
private theorem part212 : Route 6 6 17 3 4 40 16 :=
  (Route.split 6 6 8 9 1 2 2 2 19 21 16 part123 part211)
private theorem part213 : Route 6 12 17 9 8 34 28 :=
  (Route.bc (Route.split 6 17 6 6 6 3 4 4 12 16 34 (Route.bc part201) (Route.bc part212)))
private theorem part214 : Route 6 12 32 18 18 61 19 :=
  (Route.split 6 12 15 17 9 9 10 8 27 34 19 part70 part213)
private theorem part215 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part127)))
private theorem part216 : Route 3 4 6 0 10 9 1 :=
  (Route.split 3 4 3 3 0 0 7 3 3 6 1 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part215)))
private theorem part217 : Route 2 3 4 0 7 1 2 :=
  (Route.split 2 3 2 2 0 0 4 3 0 1 2 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part23)))
private theorem part218 : Route 3 4 4 0 2 4 7 :=
  (Route.split 3 4 2 2 0 0 1 1 2 2 7 (Route.bc (Route.ab part217)) (Route.bc (Route.ab part217)))
private theorem part219 : Route 4 4 6 1 9 11 1 :=
  (Route.split 4 4 3 3 1 0 5 4 4 7 1 (Route.bc (Route.ab (Route.bc part53))) (Route.bc (Route.ab part218)))
private theorem part220 : Route 4 6 7 1 20 2 9 :=
  (Route.split 4 6 3 4 0 1 9 11 1 1 9 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part219)))
private theorem part221 : Route 6 7 8 3 3 17 18 :=
  (Route.split 6 7 4 4 1 2 2 1 9 8 18 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part167)))
private theorem part222 : Route 6 8 13 4 5 36 16 :=
  (Route.split 6 8 6 7 1 3 2 3 18 18 16 (Route.bc part123) (Route.bc part221))
private theorem part223 : Route 6 13 16 9 9 31 31 :=
  (Route.split 6 13 8 8 4 5 5 4 16 15 31 (Route.bc part222) (Route.bc part169))
private theorem part224 : Route 6 13 32 20 19 59 20 :=
  (Route.split 6 13 16 16 11 9 10 9 28 31 20 part185 part223)
private theorem part225 : Route 6 25 32 38 37 41 39 :=
  (Route.bc (Route.split 6 32 12 13 18 20 18 19 19 20 41 (Route.bc part214) (Route.bc part224)))
private theorem part226 : Route 6 25 63 77 77 77 0 :=
  (Route.split 6 25 31 32 39 38 40 37 36 41 0 part187 part225)
private theorem part227 : Route 12 25 63 154 0 154 0 :=
  (Route.ab (Route.bc (Route.split 25 63 6 6 77 77 77 77 0 0 0 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part226)))))
private theorem part228 : Route 12 50 63 308 0 0 0 :=
  (Route.bc (Route.split 12 63 25 25 154 154 0 0 0 0 0 (Route.bc part227) (Route.bc part227)))
theorem route_12_50_63 : Route 12 50 63 308 0 0 0 := part228

end RectangularH3.SplitRoute26
